"""Lower withdrawals by amount around an independently linked change kernel.

The receiver of the kernel result consumes its shares on the stack, sees
updated reserves in storage and the other results in scratch. The host holds
the gate, binds the helpers and checks the final bytes by Sequence replay.
"""
from dataclasses import dataclass, replace

if __package__:
    from . import fixed, fixed_calls, fixed_deposit, fixed_payout, fixed_queries, fixed_updates
else:
    import fixed, fixed_calls, fixed_deposit, fixed_payout, fixed_queries, fixed_updates

INFERENCE = "FormalEVM.IR.Auto.InferImbalance"
DRIVER = fixed.ROOT / "scripts/FixedImbalance.lean"


def driver(module):
    return f"import {INFERENCE}\n" + fixed_payout.driver(module) + "\n" + DRIVER.read_text() + "\n"


def _load(module, expr, helpers, amplification):
    data = fixed.query(module, f"FormalEVM.IR.Auto.Imbalance.exportPlan ({expr})",
                       INFERENCE, fixed_payout.INFERENCE, "FormalEVM.EVM.Keccak",
                       drivers=(fixed_updates.DRIVER, fixed_payout.DRIVER, DRIVER),
                       options=fixed_payout.OPTIONS)
    return Imbalance.parse(data, helpers, amplification)


def load(module, methods, index, storage, helpers, amplification, *, kernels):
    ramp, burn = kernels
    fixed.validate_names(module, methods, storage, ramp, burn)
    if type(index) is not int or index < 0:
        raise ValueError("expected a static method index")
    expr = f"infer_imbalance {methods} selecting [{index}] using {storage} with_kernels {ramp}, {burn}"
    return _load(module, expr, helpers, amplification)


def load_plan(module, name, helpers, amplification):
    fixed.validate_names(module, name)
    return _load(module, name, helpers, amplification)


def _operand(value, kind, n):
    k, i = fixed_queries.operand(value, n, 0)
    if k != kind:
        raise ValueError(f"expected {kind} as withdrawal operand")
    return i


def _payment(step, amount):
    if step[0] != "send" or step[1][1] != amount:
        raise ValueError("unexpected payment amount")
    return fixed_calls.Call.parse(step[1][0])


@dataclass(frozen=True)
class Imbalance:
    name: str
    selector: int
    flag: int
    reserves: tuple[int, ...]
    amounts: tuple[int, ...]
    fee: int
    admin: int
    read: str
    retire: str
    reason: str
    topic: int

    @classmethod
    def parse(cls, data, helpers, amplification):
        n = helpers.count
        if data["params"] != amplification["operands"]:
            raise ValueError("incompatible amplification helper")
        issuer, tag = data["read"]
        read = helpers.lookup(issuer, tag)
        flag = fixed_queries._nat(data["flag"])
        fee, admin = (_operand(x, "slot", n) for x in data["costs"])
        reserves = tuple(_operand(x, "slot", n) for x in data["reserves"])
        amounts = tuple(_operand(x, "arg", n) for x in data["amounts"])
        if n < 1 or len(reserves) != n or reserves != tuple(range(reserves[0], reserves[0]+n)):
            raise ValueError("expected one contiguous reserve per asset")
        if sorted(amounts) != list(range(n)):
            raise ValueError("expected distinct calldata amounts")
        slots = [*range(n), *reserves, issuer, fee, admin, flag]
        if len(set(slots)) != len(slots):
            raise ValueError("overlapping state layout")

        # Kernel outputs follow the supply in the symbolic word list.
        shares = ["temp", 2*n+2]
        guard, send, *payments, total = data["steps"]
        if (guard[0] != "limit" or guard[1][0] != ["le", shares, ["arg", n]]
                or type(guard[1][1]) is not str):
            raise ValueError("expected an upper bound on redeemed shares")
        call = _payment(send, shares)
        retire, = [label for label, op in helpers.writes if call == op and op.slot == issuer]
        for i, (step, k) in enumerate(zip(payments, amounts, strict=True)):
            if _payment(step, ["arg", k]) != replace(helpers.pay, slot=i):
                raise ValueError("incompatible conditional asset payment")
        if total != ["calc", ["sub", ["temp", 0], shares]]:
            raise ValueError("expected the final checked supply debit")
        post = data["post"]
        topic = fixed_deposit.change_topic(post, reserves[0], n)
        return cls(post["name"], fixed_queries._nat(post["selector"], 2**32), flag, reserves,
                   amounts, fee, admin, read, retire, guard[1][1], fixed_queries._nat(topic))

    def emit(self, arm, emit, *, call, scratch, settlement, reject, burn,
             sites=("burnSupply", "burnA", "burned", "burnPay"), targets=("amp", "pay", "slip")):
        """Fall through with the event topic into Deposit.emit_log, using
        the same scratch and asset count. Helpers may overwrite [0,128).
        """
        if settlement != (self.reserves[0], self.admin):
            raise ValueError("incompatible settlement layout")
        s, n = scratch, len(self.amounts)
        s.check(n)
        supply, amp, redeemed, send = sites
        ramp, pay, slip = targets

        def arg(i):
            return fixed_updates.source_word(("arg", i))

        arm(self.name)
        emit(f"{self.flag} SLOAD {reject} {call(self.read, supply)} {s.supply} STORE "
             f"{call(ramp, amp)} {s.amp} STORE")
        emit(burn(scratch=s, reserves=self.reserves, amounts=self.amounts, fee=self.fee, admin=self.admin))
        emit(f"DUP1 {s.shares} STORE {arg(n)} SWAP1 GT @{slip} JUMPI")
        emit(call(self.retire, redeemed, f"{s.shares} MLOAD"))
        for i, k in enumerate(self.amounts):
            site = f"{send}{i}"
            emit(f"{arg(k)} ISZERO @{site} JUMPI {call(pay, site, str(i), arg(k))}")
        emit(f"{s.shares} MLOAD {s.supply} MLOAD SUB! {s.log+32*(2*n+1)} STORE {self.topic}")
