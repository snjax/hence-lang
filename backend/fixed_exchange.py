"""Fold a family of checked Fixed settlements into a single indexed EVM arm.

Recover a common template across every admitted pair. Pricing subroutines
are linked separately and must be checked against the same final image.
"""
from collections import deque
from dataclasses import dataclass, replace
from itertools import permutations

if __package__:
    from . import checked, fixed, fixed_calls, fixed_updates
else:
    import checked, fixed, fixed_calls, fixed_updates

INFERENCE = "Hence.IR.Auto.InferExchange"
DRIVER = fixed.ROOT / "scripts/FixedExchange.lean"
OPTIONS = "set_option maxRecDepth 64000\nset_option maxHeartbeats 8000000"


def driver(module):
    return (f"import {module}\nimport {INFERENCE}\n" + fixed_updates.DRIVER.read_text()
            + "\n" + DRIVER.read_text() + "\n" + OPTIONS + "\n")


def load(module, methods, index, storage, helpers, amplification, *, kernels):
    ramp, norm, gross = kernels
    fixed.validate_names(module, methods, storage, ramp, norm, gross)
    if type(index) is not int or index < 0:
        raise ValueError("expected a static method index")
    expr = (f"Hence.IR.Auto.Exchange.exportPlan (infer_exchange {methods} "
            f"selecting [{index}] using {storage} with_kernels {ramp}, {norm}, {gross})")
    return _load(module, expr, helpers, amplification)


def load_plan(module, name, helpers, amplification):
    fixed.validate_names(module, name)
    return _load(module, f"Hence.IR.Auto.Exchange.exportPlan {name}", helpers, amplification)


def _query(module, expr):
    return fixed.query(module, expr, INFERENCE, "Hence.EVM.Keccak",
                       drivers=(fixed_updates.DRIVER, DRIVER), options=OPTIONS)


def _load(module, expr, helpers, amplification):
    return Exchange.parse(_query(module, expr), helpers, amplification)


def load_plans(module, name, helpers, amplification):
    fixed.validate_names(module, name)
    rows = _query(module, f"Hence.IR.Auto.Exchange.exportPlans {name}")
    if not rows:
        raise ValueError("expected at least one indexed exchange")
    return tuple(Exchange.parse(row, helpers, amplification) for row in rows)


def _slot(src):
    kind, k = src
    if kind != "slot":
        raise ValueError("expected a stored word")
    return k


def _positive(src):
    kind, n = src
    if kind != "lit" or not 0 < n < 2**256:
        raise ValueError("expected a positive literal for a constant factor or divisor")
    return n


class _Arithmetic:
    """Consume checked operations in binding order, recording their exact uses."""

    def __init__(self, steps):
        self.steps = deque(steps)
        # The collection and gross pricing results are already live.
        self.received = ["temp", 0]
        self.gross = ["temp", 1]
        self.free = 2

    def take(self, name):
        kind, value = self.steps.popleft() if self.steps else (None, None)
        if kind != name:
            raise ValueError(f"expected {name} in settlement")
        return value

    def calc(self, op, a, b=None):
        kind, lhs, rhs = self.take("calc")
        if op == "add" and b is None and rhs == a:
            lhs, rhs = rhs, lhs
        if (kind, lhs) != (op, a) or b is not None and b != rhs:
            raise ValueError(f"unexpected operands of {op}")
        self.free += 1
        return ["temp", self.free-1], rhs

    def ratio(self, number, *, rounding=False):
        product, factor = self.calc("mul", number)
        bias = 0
        if rounding and self.steps and self.steps[0][0] == "calc" and self.steps[0][1][0] == "add":
            product, shift = self.calc("add", product)
            bias = _positive(shift)
        value, divisor = self.calc("div", product)
        d = _positive(divisor)
        if bias >= d:
            raise ValueError("fee rounding constant must be below the denominator")
        return value, factor, d, bias


@dataclass(frozen=True)
class Exchange:
    name: str
    selector: int
    flag: int
    count: int
    base: int
    amount: int
    minimum: int
    comparison: fixed_updates.Minimum
    fee: int
    admin: int
    denominator: int
    bias: int
    precision: int
    scale: int
    reason: str
    topic: int

    @classmethod
    def parse(cls, data, helpers, amplification):
        if data["params"] != amplification["operands"]:
            raise ValueError("incompatible amplification helper")
        reserves = data["reserves"]
        n, base = len(reserves), _slot(reserves[0])
        if n != helpers.count or n < 2 or reserves != [["slot", base+k] for k in range(n)]:
            raise ValueError("expected contiguous reserves for the indexed helpers")
        if data["amount"] not in (2, 3):
            raise ValueError("expected a calldata amount")
        pairs = list(permutations(range(n), 2))
        if [tuple(c["pair"]) for c in data["cases"]] != pairs:
            raise ValueError("expected all distinct index pairs")
        rates = {}
        plans = set()
        for c in data["cases"]:
            i, j = c["pair"]
            credit, post = c["credit"], c["post"]
            meter = credit["meter"]
            expected = replace(helpers.query, slot=i) if i in helpers.measured else None
            if (fixed_calls.Call.parse(credit["call"]) != replace(helpers.pull, slot=i)
                    or (fixed_calls.Call.parse(meter) if meter else None) != expected
                    or credit["result"] != ("delta" if expected else "amount")):
                raise ValueError("incompatible collection helper")

            ops = _Arithmetic(c["steps"])
            fee, factor, denominator, bias = ops.ratio(ops.gross, rounding=True)
            net, _ = ops.calc("sub", ops.gross, fee)
            paid, precision, rate, _ = ops.ratio(net)
            retained, admin, unit, shift = ops.ratio(fee, rounding=True)
            charge, p, r, _ = ops.ratio(retained)
            if ((unit, shift) != (denominator, bias) or p != precision or r != rate
                    or rates.setdefault(j, rate) != rate):
                raise ValueError("inconsistent fee or payout units")
            (op, lower, payout), reason = ops.take("limit")
            minimum = 5 - data["amount"]
            comparison = fixed_updates.Minimum(op)
            if lower != ["arg", minimum] or payout != paid or type(reason) is not str:
                raise ValueError("expected a minimum on final payout with a constant reason")
            incoming, _ = ops.calc("add", reserves[i], ops.received)
            net_balance, _ = ops.calc("sub", reserves[j], paid)
            outgoing, _ = ops.calc("sub", net_balance, charge)
            payment, actual = ops.take("send")
            if (fixed_calls.Call.parse(payment) != replace(helpers.pay, slot=j)
                    or actual != paid or list(ops.steps)):
                raise ValueError("expected payment to the output asset")
            writes = sorted([[base+i, incoming], [base+j, outgoing]])
            if (post["types"] != ["int128"]*2 + ["uint256"]*2 or post.get("ack")
                    or post["tests"] or post.get("before") or post["writes"] != writes):
                raise ValueError("unexpected ABI or reserve changes")
            log, = post["logs"]
            words = [["lit", i], ["arg", data["amount"]], ["lit", j], paid]
            if log["args"] != [[True, ["caller", 0]], *[[False, w] for w in words]]:
                raise ValueError("expected the pair, input and actual payout in the event")
            plans.add(cls(post["name"], post["selector"], data["flag"], n, base,
                          data["amount"], minimum, comparison, _slot(factor), _slot(admin),
                          denominator, bias, _positive(precision), 0, reason, log["tag"]))
        if len(plans) != 1:
            raise ValueError("different settlements across pairs")
        plan, = plans
        # The emitted selector for rate is (j == 0 ? 1 : scale) * precision.
        scale, remainder = divmod(rates[1], plan.precision)
        if remainder or rates[0] != plan.precision or any(rates[j] != rates[1] for j in range(1, n)):
            raise ValueError("unsupported indexed rate pattern")
        slots = [*range(n), *range(base, base+n), plan.flag, plan.fee, plan.admin]
        if len(set(slots)) != len(slots):
            raise ValueError("overlapping asset, reserve, fee or guard slots")
        return replace(plan, scale=scale)

    def emit(self, arm, emit, *, call, amp, gross, fees, offset, reject, done,
             sites, targets=("amp", "collect", "gross", "pay")):
        """Call helpers with scratch [0,128), use five other words until payment."""
        windows = {amp, gross, fees, offset, offset+32}
        if len(windows) != 5 or any(k < 128 or k % 32 for k in windows):
            raise ValueError("expected distinct aligned scratch windows")
        a, pull, price, send, slip = sites
        read, collect, quote, pay = targets
        i, j, dx, minimum = [f"{4+32*k} LOAD" for k in (0, 1, self.amount, self.minimum)]
        reserves = [f"{self.base+k} SLOAD" for k in range(self.count)]
        received, paid = f"{offset} MLOAD", f"{offset+32} MLOAD"
        rate = f"{j} ISZERO ISZERO {self.scale-1} MUL 1 ADD {self.precision} MUL"
        arm(self.name)
        emit(f"{self.flag} SLOAD {reject} {self.count} {i} LT ISZERO {reject} "
             f"{self.count} {j} LT ISZERO {reject} {i} {j} EQ {reject}")
        emit(f"{call(read, a)} {amp} STORE {call(collect, pull, i, dx)} {offset} STORE")
        emit(f"{call(quote, price, *reserves, f'{amp} MLOAD', i, j, received)} {gross} STORE")
        product = checked.rounded_product(self.bias)
        emit(f"{self.denominator} {gross} MLOAD {self.fee} SLOAD {product} DIV {fees} STORE")
        emit(f"{rate} {fees} MLOAD {gross} MLOAD SUB! {self.precision} MUL! DIV {offset+32} STORE")
        emit(f"{rate} {self.denominator} {fees} MLOAD {self.admin} SLOAD {product} DIV "
             f"{self.precision} MUL! DIV {self.comparison.jump(minimum, paid, slip)}")
        emit(f"{received} {i} {self.base} ADD SLOAD ADD! {i} {self.base} ADD SSTORE")
        emit(f"{paid} {j} {self.base} ADD SLOAD SUB! SUB! {j} {self.base} ADD SSTORE")
        emit(call(pay, send, j, paid))
        emit(f"{i} 0 STORE {dx} 32 STORE {j} 64 STORE {paid} 96 STORE")
        emit(f"CALLER {self.topic} 128 0 LOG2 {done}")
