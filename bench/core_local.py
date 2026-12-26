"""The histories of the token and of Allocation, which call no other contract, for bench/core_packages.py.

A model with exact numbers says what each call returns, logs and leaves behind. Every image runs the
same calls on Cancun Anvil, and each must give the results of the model, also when it is made as a
STATICCALL. The references are in bench/core/token and bench/core/allocation. They lay out their
storage in several ways, and `-skip` leaves the storage alone for transfers of zero and to oneself.
"""
from dataclasses import dataclass, replace
from itertools import islice
from pathlib import Path

from run import MAX, chain, execute, toolchain
from scenario import Case, Model, ZERO, scenarios, signature, validation, word

FOLDER = Path(__file__).with_name("core")
SUPPLY = 10**24
CAPACITY = 10_000
READS = "totalSupply", "balanceOf", "allowance"


def entry(kind, text):
    name, types = text.rstrip(")").split("(")
    return dict(type=kind, name=name, inputs=[dict(type=t) for t in types.split(",") if t])


ABI = {"Token": [entry("function", x) for x in (
           "totalSupply()", "balanceOf(address)", "allowance(address,address)", "transfer(address,uint256)",
           "approve(address,uint256)", "transferFrom(address,address,uint256)")],
       "Allocation": [entry("function", x) for x in ("allocate(uint256,uint256)", "available()")]}


@dataclass
class Step:
    """One call with its expected result. `reads` are views and their results afterwards."""
    sender: str
    data: str
    value: int
    ok: bool
    output: str
    logs: list
    writes: bool
    reads: list
    counted: bool = True


def references(name):
    """Every distinct pair of images with its settings."""
    images = {}
    folder = FOLDER / name.lower()
    with chain.anvil() as rpc:
        tags = {signature(e): rpc.keccak(signature(e).encode())[2:10] for e in ABI[name]}
    for variant in sorted(folder.iterdir()):
        # The last setting is that of Lithe, which has fewer variants.
        lithe = (variant / f"{name}.lithe").exists()
        for setting, (init, runtime, found) in islice(toolchain.builds(name, variant), None if lithe else 16):
            assert found == tags, (variant, setting)
            images.setdefault((bytes.fromhex(init), bytes.fromhex(runtime)), []).append(f"{setting}/{variant.name}")
    return images


def static(rpc, tx, helper, step):
    """Make the same call as a STATICCALL. A write may be noticed before or after another reason to revert."""
    wrapper = {"from": helper, "to": tx["from"], "data": tx["data"], "gas": tx["gas"]}
    code = "0x365f5f375f5f365f73" + tx["to"][2:] + "620f4240fa5000"
    child, = rpc.call("debug_traceCall", wrapper, "latest", {"tracer": "callTracer", "stateOverrides": {tx["from"]: {"code": code}}})["calls"]
    assert (child["type"], child["from"], child["to"], child["input"]) == ("STATICCALL", tx["from"], tx["to"], tx["data"])
    write, revert = "StateChangeDuringStaticCall", "execution reverted"
    allowed = (write,) if step.ok and step.writes else (None,) if step.ok else (write, revert) if step.writes else (revert,)
    assert child.get("error") in allowed and not child.get("calls"), (step, child)
    assert child.get("output", "0x") == ("0x" if step.writes else step.output), (step, child)


class Image(bytes):
    """A runtime with holes that the constructor fills. `holes` has the first byte of each one and how many it has."""
    holes = ()


def image(runtime, hints):
    out = Image(runtime)
    out.holes = [(at, n) for p in hints["places"].values() for at, n, *_ in p.get("code", ())]
    return out


def matches(code, runtime):
    """Whether deployed code, as a number in text form, is this runtime outside of its holes."""
    code = bytearray.fromhex(code[2:])
    for at, size in getattr(runtime, "holes", ()):
        code[at:at+size] = bytes(size)
    return code == runtime


def deploy(rpc, sender, data, runtime):
    tx = {"from": sender, "data": data, "gas": hex(2_000_000)}
    ok, code = rpc.query(tx)
    assert ok and matches(code, runtime)
    receipt = execute(rpc, tx, (True, code))
    address = receipt["contractAddress"]
    assert rpc.call("eth_getCode", address, "latest") == code
    return address, int(receipt["gasUsed"], 16)


def play(rpc, address, helpers, steps):
    """Return the counted calls and their gas."""
    history, gas = [], []
    for step in steps:
        tx = {"from": step.sender, "to": address, "data": step.data, "value": hex(step.value), "gas": hex(2_000_000)}
        if not step.value:
            static(rpc, tx, next(x for x in helpers if x != step.sender), step)
        receipt = execute(rpc, tx, (step.ok, step.output), logs=step.logs)
        rpc.check([("eth_call", [{"to": address, "data": data}, "latest"], result) for data, result in step.reads], step.data)
        if step.counted:
            history.append((tx, step.ok, step.output, step.logs))
            gas.append(int(receipt["gasUsed"], 16))
    return history, gas


class Ledger(Model):
    """The model of an ERC-20 token without the zero address as an exception and without error data."""
    def step(self, case):
        method, caller, args = case.method, case.sender, case.args
        if method in READS or method == "invalid" or case.value:
            return super().step(case)
        if method == "approve":
            spender, n = args
            self.allowances[caller, spender] = n
            return True, "0x" + word(1), [self.event("Approval", caller, spender, n)]
        source, target, n = args if method == "transferFrom" else (caller, *args)
        limit = self.allowances[source, caller] if method == "transferFrom" else MAX
        if n > min(self.balances[source], limit):
            return False, "0x", []
        if limit != MAX:
            self.allowances[source, caller] -= n
        self.balances = {a: old + n * ((a == target) - (a == source)) for a, old in self.balances.items()}
        return True, "0x" + word(1), [self.event("Transfer", source, target, n)]


def token_calls(actors, zero):
    """Forty-seven calls that count. Without `zero` each transfer of nothing moves one unit instead."""
    a, b, _ = actors
    for case in scenarios(actors, SUPPLY):
        if case.label.startswith(("metadata.", "abi.", "call.")):
            continue
        # The transfer to address zero spends ten units of the allowance.
        yield Case(case.label, b, case.method, (a, b, 45)) if case.label == "transferFrom.consume" else case
    yield Case("transfer.toZero", a, "transfer", (ZERO, 20))
    yield Case("balance.atZero", a, "balanceOf", (ZERO,))
    yield Case("allowance.toZero", b, "allowance", (a, ZERO))


def token(rpc, init, runtime, *, zero):
    actors = a, b, c = rpc.call("eth_accounts")[:3]
    tags = {e["name"]: rpc.keccak(signature(e).encode())[2:10] for e in ABI["Token"]}
    topics = {name: rpc.keccak(f"{name}(address,address,uint256)".encode()) for name in ("Transfer", "Approval")}

    def steps(model, cases, counted=False):
        def reads():
            yield Case("", ZERO, "totalSupply").encode(tags), "0x" + word(model.supply)
            for who, n in model.balances.items():
                yield Case("", ZERO, "balanceOf", (who,)).encode(tags), "0x" + word(n)
            for pair, n in model.allowances.items():
                yield Case("", ZERO, "allowance", pair).encode(tags), "0x" + word(n)

        for case in cases:
            if not zero and case.method in ("transfer", "transferFrom") and case.args[-1] == 0:
                case = replace(case, args=(*case.args[:-1], 1))
            ok, output, logs = model.step(case)
            yield Step(case.sender, case.encode(tags), case.value, ok, output, logs, case.method not in (*READS, "invalid"),
                       list(reads()), counted)

    data = "0x" + init.hex()
    address, paid = deploy(rpc, a, data + word(SUPPLY), runtime)
    model = Ledger({"supply": SUPPLY}, actors, address, topics)
    history, gas = play(rpc, address, actors, steps(model, token_calls(actors, zero), True))
    # What follows is checked and not counted.
    others = [x for x in scenarios(actors, SUPPLY) if x.label.startswith("abi.")]
    play(rpc, address, actors, steps(model, others))
    for case in scenarios(actors, SUPPLY):
        if case.label.startswith("call."):
            assert rpc.query({"from": ZERO, "to": address, "data": case.encode(tags)}) == (True, "0x" + word(1)), case
    for arguments, value in (word(1)[:-2], 0), (word(1), 1):
        execute(rpc, {"from": a, "gas": hex(1_000_000), "data": data + arguments, "value": hex(value)}, (False, "0x"))
    for users, amount, tail in ([b, c, a], MAX, "01"), ([c, a, b], 0, word(17)):
        address, _ = deploy(rpc, users[0], data + word(amount) + tail, runtime)
        play(rpc, address, users, steps(Ledger({"supply": amount}, users, address, topics), validation(users, amount, ABI["Token"], tags)))
    return data + word(SUPPLY), history, [paid, *gas]


def allocation(rpc, init, runtime):
    users = rpc.call("eth_accounts")[:3]
    allocate, available = (rpc.keccak(signature(e).encode())[2:10] for e in ABI["Allocation"])
    free = CAPACITY
    steps = []

    def call(data, ok, output="0x", *, value=0, writes=False, spent=0):
        nonlocal free
        free -= spent
        steps.append(Step(users[len(steps) % 2], "0x" + data, value, ok, output, [], writes, [("0x" + available, "0x" + word(free))]))

    def book(amount, fee, tail=""):
        ok = amount + fee <= free
        call(allocate + word(amount) + word(fee) + tail, ok, writes=True, spent=(amount + fee) * ok)

    call(available, True, "0x" + word(free))
    book(1200, 30)
    book(700, 3)
    book(0, 0)
    book(0, 1, "ff00")
    book(MAX, 1)
    book(1, MAX)
    book(free, 1)
    book(free - 1, 1)
    book(1, 0)
    call(available + "dead", True, "0x" + word(free))
    for tag, count in (allocate, 2), (available, 0):
        data = tag + word(0) * count
        call(data[:-2], False)
        call(data, False, value=1)
        call(f"{int(tag, 16) ^ 1:08x}" + data[8:], False)
    call("", False)
    data = "0x" + init.hex()
    execute(rpc, {"from": users[0], "gas": hex(2_000_000), "data": data, "value": "0x1"}, (False, "0x"))
    address, paid = deploy(rpc, users[0], data, runtime)
    history, gas = play(rpc, address, users, steps)
    return data, history, [paid, *gas]
