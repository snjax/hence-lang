"""Join guarded product computations around a shared settlement kernel.

The two paths of the bootstrap decision and the order of the measured
operands are part of the input. Only the stack and memory convention, the
output record shape and the permitted schedules are fixed by this pass.
"""
from dataclasses import dataclass

if __package__:
    from . import fixed, fixed_product as fp, fixed_queries as pure
else:
    import fixed, fixed_product as fp, fixed_queries as pure


def load(module, *, normalize, price, settle, mint, burn):
    fixed.validate_names(module, normalize, price, settle, mint, burn)
    kernels = f"kernels [{normalize},{settle}]"
    expr = (f"(infer_product {normalize} kernels [{price}],"
            f" infer_products {mint} {kernels}, infer_products {burn} {kernels})")
    raw, (up, down) = pure.evaluate(module, expr, fp.INFERENCE)
    return Liquidity.parse(raw, up, down, normalize=normalize, price=price, settle=settle)


def _args(start, count):
    return tuple(("arg", start+i) for i in range(count))


def _temps(start, count):
    return tuple(("temp", start+i) for i in range(count))


def _mem(at):
    return f"{at} MLOAD"


def _words(at, n):
    return tuple(_mem(at+32*i) for i in range(n))


def _chain(steps, start, top, last, load, reject):
    """Keep the result live across a linear checked calculation and its guards."""
    text = []
    for index in range(start, len(steps)):
        op = steps[index]
        if isinstance(op, fp.Test):
            if op != fp.Test("eq", (top, ("lit", 0)), False, False):
                raise ValueError("expected a nonzero check on the current result")
            text.append(f"DUP1 ISZERO {reject}")
            continue
        if not isinstance(op, tuple) or op[0] not in ("sub", "div", "add", "mul"):
            raise ValueError("unexpected operation after settlement")
        tag, x, y = op
        if (x == top) == (y == top):
            raise ValueError("nonlinear stack use in share computation")
        other = y if x == top else x
        if other[0] == "temp" and other[1] >= start-1:
            raise ValueError("unavailable past share result")
        swap = " SWAP1" if tag in ("sub", "div") and top == x else ""
        checked = "" if tag == "div" and y[0] == "lit" and y[1] else "!"
        text.append(f"{load(other)}{swap} {tag.upper()}{checked}")
        top = ("temp", index)
    if last != top:
        raise ValueError("share output does not match the computed result")
    return " ".join(text)


@dataclass(frozen=True)
class Liquidity:
    norm: fp.Product
    fresh: fp.Product
    issued: fp.Product
    redeemed: fp.Product

    @classmethod
    def parse(cls, raw, up, down, *, normalize, price, settle):
        n, width = raw["sizes"]
        if width != 1 or not n or len(raw["results"]) != 1:
            raise ValueError("expected reserves and one scale parameter")
        norm = fp.Product.parse(raw, {(price, None): ("getD", n+1)})
        kernels = {(normalize, None): ("normalize", n+1)}
        bundles = {settle: ("settle", 2*n+5, 2*n+1)}
        if len(up) != 2 or len(down) != 1:
            raise ValueError("expected a bootstrap choice and one redemption path")
        fresh, issued, redeemed = (fp.Product.parse(raw, kernels, bundles) for raw in [*up, *down])
        for p, scalars in [(fresh, 5), (issued, 5), (redeemed, 4)]:
            if p.sizes != (n, n) + (1,)*scalars or len(p.results) != 2*n+2:
                raise ValueError("unexpected shape of liquidity change")
        return cls(norm, fresh, issued, redeemed)

    def invariant(self, site, words, amp):
        schedule = self.norm.bind((words, (amp,)))
        code = schedule.result(0, site=site)
        schedule.finish()
        return code

    def _after(self, plan, start, args, load, site, reject):
        n = self.norm.sizes[0]
        count = 2*n+1
        if (plan.steps[start] != fp.Bundle("settle", args, count) or
                plan.results[:-1] != _temps(start, 2*n)+(args[-1],)):
            raise ValueError("shared kernel operands or returned tuple disagree")
        after = start+count
        chain = _chain(plan.steps, after, ("temp", after-1), plan.results[-1], load, reject)
        return f"@{site} @settle JUMP {site}: DEST {chain}"

    def mint(self, *, scratch, reserves, admin, reject="@reject JUMPI",
             sites=("mintUpdated", "existing", "netMint", "mint")):
        s, n = scratch, self.norm.sizes[0]
        s.check(n)
        if len(reserves) != n or len(set((*reserves,admin))) != n+1:
            raise ValueError("invalid settlement layout")
        old, new = _args(0, n), _args(n, n)
        amp, rate, fee, supply, initial = _args(2*n, 5)
        final = ("temp", 0)
        price = pure.Call("normalize", new+(amp,))
        a, b = self.fresh, self.issued
        if (len(a.steps) != 3 or len(b.steps) < 4 or a.steps[:2] != b.steps[:2] or a.steps[0] != price or
                a.steps[2] != fp.Test("eq", (supply, ("lit", 0)), True, True) or
                b.steps[2] != fp.Test("eq", (supply, ("lit", 0)), False, True)):
            raise ValueError("inconsistent bootstrap paths")
        if a.results != new+(("lit", 0),)*n+(final, final):
            raise ValueError("expected fresh reserves, zero fees and initial shares")
        check = a.steps[1]
        if check not in (fp.Test(op, (initial, final), True, False) for op in ("lt", "le")):
            raise ValueError("expected a bound on the new invariant")
        cmp = "LT ISZERO" if check.op == "lt" else "GT"
        updated, funded, net, join = sites
        incoming = _words(s.incoming, n)
        calc = self.invariant(updated, incoming, _mem(s.amp))
        # Only scratch words invariant across settlement may be read in the tail.
        available = {initial: _mem(s.opening), final: _mem(s.updated), supply: _mem(s.supply)}
        args = old+new+(amp,rate,fee,initial,final)
        tail = self._after(b, 3, args, _resolve(available), net, reject)
        writes = " ".join(f"{x} {slot} SSTORE" for x, slot in zip(incoming, reserves))
        return (f"{calc} DUP1 {s.updated} STORE {_mem(s.opening)} {cmp} {reject} "
                f"{_mem(s.supply)} @{funded} JUMPI {writes} {_mem(s.updated)} @{join} JUMP "
                f"{funded}: DEST {tail} {join}: DEST")

    def burn(self, *, scratch, reserves, amounts, fee, admin, reject="@reject JUMPI",
             sites=("burnD", "burnUpdated", "netBurn")):
        s, n = scratch, self.norm.sizes[0]
        s.check(n)
        if (len(reserves) != n or len(set((*reserves,fee,admin))) != n+2 or
                sorted(amounts) != list(range(n))):
            raise ValueError("invalid redemption layout")
        old, inputs = _args(0, n), _args(n, n)
        amp, _, charge, supply = _args(2*n, 4)
        plan = self.redeemed
        if not plan.steps or plan.steps[0] != fp.Test("eq", (supply, ("lit", 0)), False, False):
            raise ValueError("expected a nonzero supply")
        bundles = [i for i, v in enumerate(plan.steps) if isinstance(v, fp.Bundle)]
        if len(bundles) != 1 or bundles[0] < n+4:
            raise ValueError("missing settlement boundary")
        start, = bundles
        initial, final = _temps(start-2, 2)
        bundle = plan.steps[start]
        rate = bundle.args[2*n+1]
        adjusted = bundle.args[n:2*n]
        if (plan.steps[start-2:start] != (pure.Call("normalize", old+(amp,)),
                                         pure.Call("normalize", adjusted+(amp,))) or
                any(v[0] != "temp" or plan.steps[v[1]] != ("sub", old[i], inputs[i])
                    for i,v in enumerate(adjusted))):
            raise ValueError("unexpected reserve arithmetic before redemption")
        words = _words(s.old, n)
        schedule = plan.bind((words, tuple(pure._arg(i) for i in amounts), (_mem(s.amp),),
                              (f"{fee} SLOAD",), (f"{admin} SLOAD",), (_mem(s.supply),)))
        # The ratio is hoisted ahead of the state copies only when independent of them.
        schedule.retired.update(old)
        ratio = schedule.spill(rate, s.rate)
        schedule.retired.clear()
        updates = [schedule.spill(x, s.incoming+32*i) for i,x in enumerate(adjusted)]
        if schedule.scheduled != set(range(1,start-2)):
            raise ValueError("unscheduled operation before redemption")
        d0, d1, net = sites
        args = old+adjusted+(amp,rate,charge,initial,final)
        available = {initial: _mem(s.opening), final: _mem(s.updated), supply: _mem(s.supply)}
        tail = self._after(plan, start, args, _resolve(available), net, reject)
        return " ".join([f"{_mem(s.supply)} ISZERO {reject}", ratio,
                         *(f"{slot} SLOAD {s.old+32*i} STORE" for i,slot in enumerate(reserves)),
                         *updates, self.invariant(d0, words, _mem(s.amp)), f"{s.opening} STORE",
                         self.invariant(d1, _words(s.incoming,n), _mem(s.amp)), f"{s.updated} STORE", tail])


def _resolve(available):
    def word(ref):
        if ref[0] == "lit":
            return str(ref[1])
        if ref not in available:
            raise ValueError("unavailable operand after settlement")
        return available[ref]
    return word
