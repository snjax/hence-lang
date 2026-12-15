"""Compile proportional multi-asset payouts inferred from Fixed actions.

Only fuse a reserve debit into its earlier guard if the guard already
rejects every underflow, the final state uses that very subtraction, and
no later calculation or external target aliases the written slot. The
caller supplies the transient gate. Sequence replay validates final bytes.
"""
from dataclasses import dataclass, replace

if __package__:
    from . import fixed, fixed_calls, fixed_updates
else:
    import fixed, fixed_calls, fixed_updates

INFERENCE = "FormalEVM.IR.Auto.InferPayout"
DRIVER = fixed.ROOT / "scripts/FixedPayout.lean"
OPTIONS = "set_option maxRecDepth 64000\nset_option maxHeartbeats 3400000"


def driver(module):
    return (f"import {module}\nimport {INFERENCE}\n" + fixed_updates.DRIVER.read_text()
            + "\n" + DRIVER.read_text() + "\n" + OPTIONS + "\n")


def load(module, methods, index, storage, helpers):
    fixed.validate_names(module, methods, storage)
    if type(index) is not int or index < 0:
        raise ValueError("expected a static method index")
    expr = (f"FormalEVM.IR.Auto.Payout.exportPlan (infer_payout {methods} "
            f"selecting [{index}] using {storage})")
    return _load(module, expr, helpers)


def load_plan(module, name, helpers):
    fixed.validate_names(module, name)
    return _load(module, f"FormalEVM.IR.Auto.Payout.exportPlan {name}", helpers)


def _load(module, expr, helpers):
    data = fixed.query(module, expr, INFERENCE, "FormalEVM.EVM.Keccak",
                       drivers=(fixed_updates.DRIVER, DRIVER),
                       options=OPTIONS)
    return Payout.parse(data, helpers)


@dataclass(frozen=True)
class Asset:
    target: int
    reserve: int
    minimum: int
    shares_first: bool


@dataclass(frozen=True)
class Payout:
    name: str
    selector: int
    shares: int
    assets: tuple[Asset, ...]
    reason: str
    read: str
    retire: str
    topic: int
    words: int

    @classmethod
    def parse(cls, data, helpers):
        steps, post = data
        n = len(post["types"]) - 1
        if (n < 1 or post["types"] != ["uint256"] * (n+1) or post.get("ack") or
                post["tests"] or post.get("before") or len(steps) != 6*n + 3):
            raise ValueError("expected shares, minima and a complete payout sequence")
        if steps[0][0] != "read":
            raise ValueError("expected a supply read")
        issuer, tag = steps[0][1]
        read = helpers.lookup(issuer, tag)
        shares, reason = None, None
        assets, writes, amounts = [], [], []
        for i in range(n):
            mul, div, limit, guard, payment = steps[1+5*i:6+5*i]
            match mul:
                case ["calc", ["mul", ["slot", slot], ["arg", arg]]]:
                    flip = False
                case ["calc", ["mul", ["arg", arg], ["slot", slot]]]:
                    flip = True
                case _:
                    raise ValueError("expected checked multiplication of reserve and shares")
            if shares is None:
                shares = arg
            if arg != shares or div != ["calc", ["div", ["temp", 2*i+1], ["temp", 0]]]:
                raise ValueError("expected the same shares and supply for each payout")
            amount = ["temp", 2*i+2]
            match limit:
                case ["limit", [["le", ["arg", minimum], result], str(message)]] if result == amount:
                    if reason is None:
                        reason = message
                case _:
                    raise ValueError("expected a lower bound on each payout")
            if reason != message or guard != ["limit", [["le", amount, ["slot", slot]], None]]:
                raise ValueError("expected a common reason and an exact reserve check")
            if payment[0] != "send" or payment[1][1] != amount:
                raise ValueError("expected payment of the computed amount")
            call = fixed_calls.Call.parse(payment[1][0])
            if call.slot >= helpers.count or call != replace(helpers.pay, slot=call.slot):
                raise ValueError("unbound payment helper")
            if steps[1+5*n+i] != ["calc", ["sub", ["slot", slot], amount]]:
                raise ValueError("expected the checked reserve debit")
            assets.append(Asset(call.slot, slot, minimum, flip))
            writes.append([slot, ["temp", 2*n+i+1]])
            amounts.append([False, amount])

        if sorted([shares] + [a.minimum for a in assets]) != list(range(n+1)):
            raise ValueError("expected one distinct input per minimum and one for shares")
        slots = [issuer] + [a.target for a in assets] + [a.reserve for a in assets]
        if len(set(slots)) != len(slots) or sorted(writes) != post["writes"]:
            raise ValueError("overlapping slots or mismatched final reserves")
        retire, total = steps[-2:]
        if (retire[0] != "send" or retire[1][1] != ["arg", shares] or
                total != ["calc", ["sub", ["temp", 0], ["arg", shares]]]):
            raise ValueError("expected retirement and final debit of the same shares")
        call = fixed_calls.Call.parse(retire[1][0])
        names = [name for name, op in helpers.writes if op == call and op.slot == issuer]
        if len(names) != 1:
            raise ValueError("unbound share retirement")
        event, = post["logs"]
        words = len(event["args"]) - 1
        padding = words - n - 1
        expected = ([[True, ["caller", 0]]] + amounts + [[False, ["lit", 0]]] * padding
                    + [[False, ["temp", 3*n+1]]])
        if padding < 0 or event["args"] != expected:
            raise ValueError("expected indexed caller, payouts, zero padding and final supply")
        return cls(post["name"], post["selector"], shares, tuple(assets), reason,
                   read, names[0], event["tag"], words)

    def emit(self, arm, emit, *, call, pay, supply, offset, done, site):
        """Enter with fresh memory; helpers use [0,128), padding stays zero."""
        if supply % 32 or offset % 32 or not 128 <= supply < offset:
            raise ValueError("non-overlapping aligned supply and log windows required")
        arm(self.name)
        emit(f"{call(self.read, site+'Supply')} {supply} STORE")
        shares = f"{4+32*self.shares} LOAD"
        for i, asset in enumerate(self.assets):
            ptr = offset + 32*i
            reserve = f"{asset.reserve} SLOAD"
            operands = (shares, reserve) if asset.shares_first else (reserve, shares)
            emit(f"{supply} MLOAD {' '.join(operands)} MUL! DIV! DUP1 {ptr} STORE")
            emit(f"{4+32*asset.minimum} LOAD SWAP1 LT @{site}Slip JUMPI "
                 f"{ptr} MLOAD {reserve} SUB! {asset.reserve} SSTORE")
            emit(call(pay, f"{site}Pay{i}", str(asset.target), f"{ptr} MLOAD"))
        end = offset + 32*(self.words-1)
        emit(f"{call(self.retire, site+'Redeemed', shares)} {shares} {supply} MLOAD SUB! {end} STORE")
        emit(f"CALLER {self.topic} {32*self.words} {offset} LOG2 {done}")
