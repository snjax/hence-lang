"""Compile the external control flow of a Fixed multi-asset deposit.

The linked kernels compute amplification, the opening invariant and the
change in reserves, fees, invariant and shares. As with other Fixed plans,
this is an untrusted proposal for replay over the final runtime bytes.
"""
from dataclasses import dataclass, replace

if __package__:
    from . import fixed, fixed_calls, fixed_updates
else:
    import fixed, fixed_calls, fixed_updates

INFERENCE = "FormalEVM.IR.Auto.InferDeposit"
DRIVER = fixed.ROOT / "scripts/FixedDeposit.lean"
OPTIONS = "set_option maxRecDepth 64000\nset_option maxHeartbeats 5000000"


def driver(module):
    return (f"import {module}\nimport {INFERENCE}\n" + fixed_updates.DRIVER.read_text()
            + "\n" + DRIVER.read_text() + "\n" + OPTIONS + "\n")


def load(module, methods, index, storage, helpers, amplification, *, kernels):
    ramp, invariant, mint = kernels
    fixed.validate_names(module, methods, storage, ramp, invariant, mint)
    if type(index) is not int or index < 0:
        raise ValueError("expected a static method index")
    expr = (f"writeDeposit (infer_deposit {methods} selecting [{index}] "
            f"using {storage} with_kernels {ramp}, {invariant}, {mint})")
    return _load(module, expr, helpers, amplification)


def load_plan(module, name, helpers, amplification):
    fixed.validate_names(module, name)
    return _load(module, f"writeDeposit {name}", helpers, amplification)


def _load(module, expr, helpers, amplification):
    data = fixed.query(module, expr, INFERENCE, "FormalEVM.EVM.Keccak",
                       drivers=(fixed_updates.DRIVER, DRIVER), options=OPTIONS)
    return Deposit.parse(data, helpers, amplification)


@dataclass(frozen=True)
class Scratch:
    amp: int
    supply: int
    rate: int
    opening: int
    updated: int
    shares: int
    old: int
    incoming: int
    fees: int
    log: int

    def check(self, n):
        words = [self.amp, self.supply, self.rate, self.opening, self.updated, self.shares]
        for base in (self.old, self.incoming, self.fees):
            words.extend(base + 32*i for i in range(n))
        words.extend(self.log + 32*i for i in range(2*n+2))
        if len(set(words)) != len(words) or any(w < 128 or w % 32 for w in words):
            raise ValueError("overlapping or unaligned deposit scratch")


def _slot(src):
    kind, k = src
    if kind != "slot":
        raise ValueError("expected a stored word")
    return k


def _asset(i, credit, helpers):
    k, plan = credit
    meter = plan["meter"]
    expected = replace(helpers.query, slot=i) if i in helpers.measured else None
    if (fixed_calls.Call.parse(plan["call"]) != replace(helpers.pull, slot=i)
            or (fixed_calls.Call.parse(meter) if meter is not None else None) != expected
            or plan["result"] != ("delta" if expected else "amount")):
        raise ValueError("collection must match the target, meter and credit policy")
    return k


def change_topic(post, base, n):
    """Check the shared mint/burn postcondition and its log window."""
    if (post["types"] != ["uint256"]*(n+1) or post.get("ack") or post["tests"]
            or post.get("before") or post["writes"] != [[base+i, ["temp", i+1]] for i in range(n)]):
        raise ValueError("unexpected change ABI or final reserve writes")
    event, = post["logs"]
    values = [["arg", i] for i in range(n)]
    values += [["temp", n+i+1] for i in range(n+1)] + [["temp", 2*n+3]]
    if event["args"] != [[True, ["caller", 0]], *[[False, x] for x in values]]:
        raise ValueError("expected indexed caller, raw amounts, fees, invariant and final supply")
    return event["tag"]


@dataclass(frozen=True)
class Deposit:
    name: str
    selector: int
    flag: int
    base: int
    admin: int
    fee: int
    multiplier: int
    divisor: int
    amounts: tuple[int, ...]
    read: str
    issue: str
    reason: str
    topic: int

    @classmethod
    def parse(cls, data, helpers, amplification):
        n = helpers.count
        if data["params"] != amplification["operands"]:
            raise ValueError("incompatible amplification helper")
        if n < 1 or len(data["reserves"]) != n:
            raise ValueError("expected one reserve per helper target")
        base = _slot(data["reserves"][0])
        if data["reserves"] != [["slot", base+i] for i in range(n)]:
            raise ValueError("expected contiguous reserves")
        issuer, tag = data["supply"]
        read = helpers.lookup(issuer, tag)
        amounts = tuple(_asset(i, row, helpers) for i, row in enumerate(data["credits"]))
        if sorted(amounts) != list(range(n)):
            raise ValueError("expected one distinct calldata amount per reserve")

        match data["rate"]:
            case [["slot", fee], ["lit", m], ["lit", d]] | [["lit", m], ["slot", fee], ["lit", d]]:
                if not (0 < m < 2**256 and 0 < d < 2**256):
                    raise ValueError("expected positive word factors")
            case _:
                raise ValueError("expected a stored fee and a constant rate ratio")
        admin = _slot(data["admin"])
        slots = [*range(n), *range(base, base+n), data["flag"], fee, admin, issuer]
        if len(set(slots)) != len(slots):
            raise ValueError("overlapping state layout")

        # Live words follow the kernel boundary: supply, balances, fees,
        # new invariant, shares. A checked addition creates the final supply.
        shares = ["temp", 2*n+2]
        guard, send, total = data["steps"]
        if (guard[0] != "limit" or guard[1][0] != ["le", ["arg", n], shares]
                or type(guard[1][1]) is not str):
            raise ValueError("expected a lower bound on issued shares")
        if send[0] != "send" or send[1][1] != shares:
            raise ValueError("expected a strict issue of the computed shares")
        call = fixed_calls.Call.parse(send[1][0])
        issue, = [label for label, op in helpers.writes if op == call and op.slot == issuer]
        if total != ["calc", ["add", ["temp", 0], shares]]:
            raise ValueError("expected updated supply")
        post = data["post"]
        return cls(post["name"], post["selector"], data["flag"], base, admin, fee, m, d,
                   amounts, read, issue, guard[1][1], change_topic(post, base, n))

    def emit(self, arm, emit, *, call, scratch, settlement, reject, invariant, mint,
             sites=("mintA", "mintSupply", "mintD", "minted"), targets=("amp", "collect", "slip", "changed")):
        """Enter with fresh memory. The mint callback consumes old and incoming
        reserves plus amp, supply, rate and opening D, commits the resulting
        reserves, saves D and fees, and leaves shares on the stack.
        """
        if settlement != (self.base, self.admin):
            raise ValueError("settlement kernel layout differs from reserve or admin slots")
        s, n = scratch, len(self.amounts)
        s.check(n)
        amp, supply, old_d, issued = sites
        ramp, collect, slip, changed = targets
        arm(self.name)
        emit(f"{self.flag} SLOAD {reject} {self.divisor} {self.fee} SLOAD {self.multiplier} MUL! DIV {s.rate} STORE")
        emit(f"{call(ramp, amp)} {s.amp} STORE {call(self.read, supply)} {s.supply} STORE")
        old = []
        for i in range(n):
            slot = s.old + 32*i
            emit(f"{self.base+i} SLOAD {slot} STORE")
            old.append(f"{slot} MLOAD")
        emit(f"{s.supply} MLOAD ISZERO @bootstrap JUMPI {invariant(old_d, old)} {s.opening} STORE")
        emit("bootstrap: DEST")
        for i, k in enumerate(self.amounts):
            amount = f"{4+32*k} LOAD"
            emit(f"{amount} @collect{i} JUMPI {s.supply} MLOAD ISZERO {reject} 0 @increase{i} JUMP")
            emit(f"collect{i}: DEST {call(collect, f'collected{i}', str(i), amount)}")
            emit(f"increase{i}: DEST {old[i]} ADD! {s.incoming+32*i} STORE")
        mint()
        emit(f"DUP1 {s.shares} STORE {4+32*n} LOAD SWAP1 LT @{slip} JUMPI")
        emit(f"{call(self.issue, issued, f'{s.shares} MLOAD')} {s.supply} MLOAD {s.shares} MLOAD ADD! "
             f"{s.log+32*(2*n+1)} STORE {self.topic} @{changed} JUMP")

    def emit_log(self, emit, *, scratch, done, label="changed"):
        """Shared tail entered with topic on stack and final supply already in memory."""
        s, n = scratch, len(self.amounts)
        s.check(n)
        emit(f"{label}: DEST")
        for i in range(n):
            emit(f"{4+32*i} LOAD {s.log+32*i} STORE")
        for i in range(n):
            emit(f"{s.fees+32*i} MLOAD {s.log+32*(n+i)} STORE")
        emit(f"{s.updated} MLOAD {s.log+64*n} STORE CALLER SWAP1 {64*(n+1)} {s.log} LOG2 {done}")
