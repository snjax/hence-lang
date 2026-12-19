"""Compare factories on Cancun. The CREATE input must equal the pinned Market initcode."""
import argparse
from hashlib import sha256
from pathlib import Path
from string import Template
import sys
from tempfile import TemporaryDirectory

from run import chain, check_gas_schedule, execute, hexfile, isolated, toolchain, word

sys.path.insert(0, str(toolchain.ROOT))
from backend.atomic_factory import build
from backend.generate import jumpdests
from scripts.inventory_boot import creation
from scripts.test_atomic_factory import child_address, raw

SOURCE = toolchain.HERE / "factory"
RESULTS = toolchain.HERE / "results/atomic_factory"
GET, CREATE, SETUP = map(bytes.fromhex, ("06f2bf62", "1648f38e", "66d38203"))
TOKEN = 0xabcd


def abi(items):
    methods = {}
    for item in items:
        if item["type"] == "constructor":
            assert item["inputs"] == [] and item["stateMutability"] == "nonpayable"
            continue
        assert item["type"] == "function" and item["name"] not in methods
        for key in ("inputs", "outputs"):
            assert [arg["type"] for arg in item[key]] == ["address"]
        methods[item["name"]] = item["stateMutability"]
    assert methods == {"getExchange": "view", "createExchange": "nonpayable"}


def images(child, *, profiles=None):
    yield "Hence/compact", build(child, compact=True)
    sol = Template((SOURCE / "AtomicFactory.sol.in").read_text())
    lithe = Template((SOURCE / "AtomicFactory.lithe.in").read_text())
    literals = f'''bytes memory child = hex"{child.hex()}";
        assembly ("memory-safe") {{
            exchange := create(0, add(child, 32), mload(child))
        }}'''
    suffix = f'''assembly ("memory-safe") {{
            let p := mload(0x40)
            let n := {len(child)}
            codecopy(p, sub(codesize(), n), n)
            exchange := create(0, p, n)
        }}'''
    with TemporaryDirectory() as tmp:
        path = Path(tmp)
        (path / "AtomicFactory.lithe").write_text(lithe.substitute(CHILD=child.hex()))
        for mode, body in (("literal", literals), ("suffix", suffix)):
            for reply in ("abi", "raw"):
                if profiles is not None and (mode, reply) not in profiles:
                    continue
                direct = " mstore(0, exchange) return(0, 32)" if reply == "raw" else ""
                (path / "AtomicFactory.sol").write_text(sol.substitute(CREATE=body, REPLY=direct))
                for label, (boot, code, ids) in toolchain.builds("AtomicFactory", path, check_abi=abi):
                    if label.startswith("lithe/") and (mode, reply) != ("literal", "abi"):
                        continue
                    assert ids == {"getExchange(address)": GET.hex(), "createExchange(address)": CREATE.hex()}
                    boot, code = bytes.fromhex(boot), bytes.fromhex(code)
                    if mode == "suffix":
                        code += child
                        # Share Hence's nonpayable creation header, including reuse
                        # of an empty revert arm when present in the runtime.
                        reject = next((pc for pc in reversed(jumpdests(code))
                                       if code.startswith(bytes.fromhex("5b5f5ffd"), pc)), None)
                        boot = creation({"slots": [], "initial": []}, {}, code, reject=reject)
                    yield f"{label}/{mode}/{reply}", (boot, code)


def address(n):
    return True, raw(word(n))


def gas(receipt):
    return int(receipt["gasUsed"], 16)


def measure(rpc, boot, code, init, runtime, *, control=None):
    sender, other = rpc.call("eth_accounts")[:2]
    base = {"from": sender, "gas": hex(1_200_000)}
    if control is None:
        with isolated(rpc):
            execute(rpc, dict(base, data=raw(boot), value="0x1"), (False, "0x"))
    deploy = execute(rpc, dict(base, data=raw(boot)), (True, raw(code)))
    factory = deploy["contractAddress"]
    assert rpc.call("eth_getCode", factory, "latest") == raw(code)
    base["to"] = factory

    def request(data, **kwargs):
        return dict(base, data=raw(data), **kwargs)

    def attempt(token, nonce, *, failure=None, budget=1_200_000, trailing=b""):
        child = child_address(rpc, factory, nonce)
        assert int(rpc.call("eth_getTransactionCount", factory, "latest"), 16) == nonce
        assert rpc.call("eth_getCode", child, "latest") == "0x"
        tx = request(CREATE + word(token) + trailing, gas=hex(budget))
        receipt = rpc.send(tx)
        tr = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        assert not receipt["logs"]
        created, *calls = tr["calls"]
        assert created["type"] == "CREATE"
        for frame in tr["calls"]:
            assert frame["from"] == factory and frame["to"] == child
            assert not frame.get("calls") and int(frame["value"], 16) == 0
        assert created["input"] == raw(init) and created.get("output", "0x") == raw(runtime)
        assert not created.get("error")
        if failure == "empty":
            assert not calls
        else:
            setup, = calls
            assert setup["type"] == "CALL" and setup["input"] == raw(SETUP + word(token))
            assert setup.get("error") == ("out of gas" if failure == "setup" else None)
            assert setup.get("output", "0x") == (raw(word(0)) if failure == "reply" else "0x")
        ok = failure is None
        assert receipt["status"] == hex(int(ok)), (failure, budget, tr.get("error"))
        assert tr.get("error") == (None if ok else "execution reverted")
        assert tr.get("output", "0x") == (raw(word(int(child, 16))) if ok else "0x")
        assert int(rpc.call("eth_getTransactionCount", factory, "latest"), 16) == nonce + ok
        assert rpc.call("eth_getCode", child, "latest") == (raw(runtime) if ok else "0x")
        if ok:
            for method, expected in (("factoryAddress()", int(factory, 16)), ("tokenAddress()", token)):
                data = rpc.keccak(method.encode())[:10]
                assert rpc.query(dict(base, to=child, data=data)) == address(expected)
        else:
            assert rpc.call("eth_getTransactionCount", child, "latest") == "0x0"
            for slot in (0, 3 << 159):
                assert int(rpc.call("eth_getStorageAt", child, hex(slot), "latest"), 16) == 0
        assert rpc.query(request(GET + word(token))) == address(int(child, 16) if ok else 0)
        if ok:
            return gas(receipt), (factory, child, gas(created), gas(setup))

    if control is not None:
        attempt(TOKEN, 1, failure=control)
        return
    rejected = False, "0x"
    for method in (GET, CREATE):
        full = method + word((1 << 160) - 1)
        for end in range(len(full)):
            assert rpc.query(request(full[:end])) == rejected
        for bit in (160, 255):
            execute(rpc, request(method + word((1 << bit) | TOKEN)), rejected)
        execute(rpc, request(method + word(TOKEN), value="0x1"), rejected)
    execute(rpc, request(b"\xff" * 4 + word(TOKEN)), rejected)
    execute(rpc, request(CREATE + word(0)), rejected)
    execute(rpc, request(GET + word(0)), address(0))

    empty = execute(rpc, request(GET + word(TOKEN)), address(0))
    with isolated(rpc):
        need, _ = attempt(TOKEN, 1)
    # Leave room for code deposit and force setup to exhaust its own budget.
    attempt(TOKEN, 1, failure="setup", budget=need - 30_000)
    cost, nested = attempt(TOKEN, 1)
    assert cost == need
    full = execute(rpc, request(GET + word(TOKEN)), address(int(nested[1], 16)))
    duplicate = execute(rpc, request(CREATE + word(TOKEN), **{"from": other}), rejected)
    second = (1 << 160) - 1
    _, (_, child, _, _) = attempt(second, 2, trailing=b"\x5f\x5f\xfd")
    assert rpc.query(request(GET + word(second) + b"\xff")) == address(int(child, 16))
    assert rpc.query(request(GET + word(TOKEN))) == address(int(nested[1], 16))
    return (gas(deploy), gas(empty), cost, gas(full), gas(duplicate)), nested


def benchmark():
    toolchain.activate()
    init = hexfile(toolchain.ROOT / "backend/market.creation.hex")
    runtime = hexfile(toolchain.ROOT / "backend/market.runtime.hex")
    assert sha256(init).hexdigest() == "bb10388d7656dae152aae909950189ff8930f56e4ff2b08b908ee4f205d6fd5c"
    assert sha256(runtime).hexdigest() == "684954686e3f4d67f0e9f019b914b11c36c2a586ba127fe91c9b3be4c44bd332"
    stub = bytes.fromhex("60205ff3")  # setup returns a word despite success
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        controls = {}
        for label, entry, reply in (("reply", creation({"slots": [], "initial": []}, {}, stub), stub),
                                     ("empty", b"\x00", b"")):
            seen = set()
            for setting, image in images(entry):
                if image not in seen:
                    with isolated(rpc):
                        measure(rpc, *image, entry, reply, control=label)
                    seen.add(image)
                controls.setdefault(setting, set()).add(label)
        trials = {}
        common = None
        rows = ["build\tinitBytes\truntimeBytes\tdeploy\tlookupEmpty\tcreate\tlookupFull\tduplicate"
                "\tinitSHA256\truntimeSHA256"]
        for setting, image in images(init):
            assert controls.pop(setting) == {"reply", "empty"}
            if image not in trials:
                with isolated(rpc):
                    values, nested = measure(rpc, *image, init, runtime)
                if common is None:
                    common = nested
                assert nested == common
                trials[image] = values
            fields = [setting, *map(len, image), *trials[image], *(sha256(x).hexdigest() for x in image)]
            rows.append("\t".join(map(str, fields)))
        assert not controls and common is not None
        assert len(rows) == 1 + 1 + 2 * 2 * 16 + 1  # header, Hence, Solidity profiles, Lithe
        print("factory, child, inner CREATE and setup gas", *common, file=sys.stderr)
        return "\n".join(rows) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_mutually_exclusive_group()
    actions.add_argument("--write", action="store_true")
    actions.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("This benchmark requires Python assertions")
    data = benchmark()
    target = RESULTS / "gas.tsv"
    if args.write:
        RESULTS.mkdir(parents=True, exist_ok=True)
        target.write_text(data)
    elif args.check:
        if data.encode() != target.read_bytes():
            raise SystemExit("factory comparison differs from gas.tsv")
    else:
        sys.stdout.write(data)
