"""Untrusted interval and quotient hints. Every suggested bound is proved at its use."""
from auto_ast import expr, rules

MAX = 2**256 - 1


def wide_coefficient(n):
    """Keep single-byte literals on the existing reduction path."""
    return int(n) > 255


def limits(contract, method):
    """An overoptimistic hint (e.g. from a guard that is still to come)
    must be discarded in Lean. No hypothesis is added to the contract."""
    env = {}
    preds = [expr(i["holds"]["predicate"]) for i in contract["invariants"] if "holds" in i]
    preds.extend(method.get("path_conditions", ()))
    preds.extend(x for op, _, x in rules(method["body"]) if op == "require")

    def tighten(x, n):
        if n < 0 or env.get(x, MAX) <= n:
            return
        env[x] = n
        if x[0] == "add":
            tighten(x[1], n)
            tighten(x[2], n)

    for _ in range(len(preds)+1):
        before = env.copy()
        for p in preds:
            if p[0] in ("le", "lt", "eq"):
                tighten(p[1], upper(p[2], env) - (p[0] == "lt"))
                if p[0] == "eq":
                    tighten(p[2], upper(p[1], env))
        if env == before:
            break
    return env


def upper(t, env):
    op, x, *ys = t
    bound = env.get(t, MAX)
    if op == "lit":
        return x
    if not ys:
        return bound
    a, b = upper(x, env), upper(ys[0], env)
    if op == "mul":
        return min(a*b, bound)
    if op == "add":
        return min(a+b, bound)
    if op == "div" and ys[0][0] == "lit" and b:
        return min(a // b, bound)
    if op in ("sub", "div"):
        return min(a, bound)
    return bound


class Hints:
    """Track the provenance of actual stack operands, without using the code generator."""
    def __init__(self, contract, method, slots, argument):
        self.env = limits(contract, method)
        self.terms = {f"(s.current {i})": ("scalar", k) for k, i in slots.items()}
        for n in range(len(method["inputs"])):
            self.terms[argument(n)] = ("arg", n)
        self.products = {}
        self.quotients = {}
        self.seen = set()

    def lookup(self, x):
        if x.isdigit():
            return "lit", int(x)
        return self.terms.get(x, ("unknown", x))

    def add(self, pc, op, x, y, out):
        t, u = self.lookup(x), self.lookup(y)
        self.terms[out] = ("", "add", "mul", "sub", "div")[op], t, u
        if out in self.seen:
            return
        self.seen.add(out)
        if op == 2:
            self.products[out] = x, y
            if not (x.isdigit() or y.isdigit()):
                a, b = upper(t, self.env), upper(u, self.env)
                if a*b <= MAX:
                    yield (f"try have mul{pc} : {out} ≤ {a} * {b} := "
                           f"Nat.mul_le_mul (by omega) (by omega)")
        if op == 3 and "/" in y:
            yield f"have less{pc} := Nat.sub_le {x} {y}"
        if op == 4:
            self.quotients[pc] = x, y
            yield f"have nonneg{pc} := Nat.zero_le {out}"
            yield f"have div{pc} := Nat.div_le_self {x} {y}"
            if not y.isdigit():
                yield f"try have nz{pc} : {y} ≠ 0 := by omega"
            if x in self.products and not self.linear_division():
                p, q = self.products[x]
                yield (f"try have ratio{pc} : {out} < {q} := "
                       "Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))")
                yield (f"try have flipped{pc} : {out} < {p} := by "
                       f"rw [Nat.mul_comm {p} {q}]; exact Nat.div_lt_of_lt_mul "
                       "(Nat.mul_lt_mul_of_pos_right (by omega) (by omega))")

    def linear_division(self):
        """Omega handles floors by positive literal divisors directly."""
        return (bool(self.quotients)
                and any(t.isdigit() and wide_coefficient(t)
                        for pair in self.products.values() for t in pair)
                and all(y.isdigit() and int(y) > 0 for _, y in self.quotients.values())
                and all(x.isdigit() or y.isdigit() for x, y in self.products.values()))

    def polynomial(self, slots):
        """Recover constraints lost by treating all products as independent.

        Expand products of sums and Nat subtractions, then order the factors.
        Generalize quotients and reads before normalization so that coefficients
        end up on the outside of each monomial, where omega recognizes them.
        """
        fields = {f"field{slot}": f"s.current {slot}" for slot in slots}
        yield from polynomial(self.quotients, fields, ["inv"])


def polynomial(quotients, atoms, premises):
    """Prove a Nat polynomial bound with a floor lemma for each quotient."""
    for pc, (x, y) in quotients.items():
        yield f"have floor{pc} := Nat.div_mul_le_self {x} {y}"
    at = " ".join([*premises, *(f"floor{pc}" for pc in quotients), "⊢"])
    for pc, (x, y) in reversed(quotients.items()):
        yield f"generalize ({x}/{y}) = quotient{pc} at {at}"
    for label, atom in atoms.items():
        yield f"generalize ({atom}) = {label} at {at}"
    yield ("simp only [Nat.mul_sub, Nat.sub_mul, Nat.add_mul, Nat.mul_add, "
           f"← Nat.mul_assoc, Nat.mul_comm, Nat.mul_right_comm] at {at}")
    yield "omega"
