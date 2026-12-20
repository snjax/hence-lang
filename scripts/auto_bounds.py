"""Untrusted interval and quotient hints. Every suggested bound is proved at its use."""
import auto_pack
from auto_ast import expr, rules

MAX = 2**256 - 1

# Before generalization a read is a compound Lean expression. Associate
# products to the right so ordered rewriting exposes n * (read * read)
# as a linear multiple of the same monomial on both sides.
PRODUCTS = ("Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, "
            "Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc")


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
    if op == "mod" and b:
        return min(a, b-1, bound)
    if op == "div" and ys[0][0] == "lit" and b:
        return min(a // b, bound)
    if op == "sub" and ys[0][0] == "lit":
        return min(max(0, a-b), bound)
    if op in ("sub", "div"):
        return min(a, bound)
    return bound


class Hints:
    """Track the provenance of actual stack operands, without using the code generator."""
    def __init__(self, contract, method, slots, argument):
        self.env = limits(contract, method)
        self.packed = False
        items = list(rules(method["body"]))
        self.bound_pair = any(op == "require" and t[0] == "le" and t[2][0] != "lit"
                              for op, _, t in items)
        # For a guarded result t <= cap * d, the inferred ceiling of t / d
        # also fits cap. Match against the divisor from the actual DIV.
        self.caps = {}
        for op, _, t in items:
            if op == "require" and t[0] == "le" and t[2][0] == "mul":
                a, b = t[2][1:]
                for c, d in ((a, b), (b, a)):
                    if c[0] == "lit":
                        self.caps[d] = c[1]
        self.local = any(op == "check" and t[0] == "div" for op, _, t in items)
        self.inferred = self.local or any(op == "unknown" for op, _, _ in items)
        self.constrained = any(op == "constrain" for op, _, _ in items)
        self.terms = {f"(s.current {i})": ("scalar", k) for k, i in slots.items()}
        for n in range(len(method["inputs"])):
            self.terms[argument(n)] = ("arg", n)
        self.products = {}
        self.quotients = {}
        self.rounded_terms = {}
        self.div_args = {}
        self.stored = {}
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
        if op == 1:
            yield from self.scaled(pc, x, y)
        if op == 2:
            self.products[out] = x, y
            for q, k in ((x, y), (y, x)):
                if q not in self.div_args:
                    continue
                value, d = self.div_args[q]
                if not d.isdigit():
                    side, bound = (("left", "div_mul_le_self") if q == x else ("right", "mul_div_le"))
                    yield (f"try have part{pc} : {out} ≤ {value} := Nat.le_trans "
                           f"(Nat.mul_le_mul_{side} {q} (show {k} ≤ {d} by omega)) "
                           f"(Nat.{bound} {value} {d})")
            if not (x.isdigit() or y.isdigit()):
                if self.inferred:
                    yield f"try have pos{pc} : 0 < {out} := Nat.mul_pos (by omega) (by omega)"
                a, b = upper(t, self.env), upper(u, self.env)
                if a*b <= MAX:
                    yield (f"try have mul{pc} : {out} ≤ {a} * {b} := "
                           f"Nat.mul_le_mul (by omega) (by omega)")
        if op == 3 and "/" in y:
            yield f"have less{pc} := Nat.sub_le {x} {y}"
        if op == 4:
            self.quotients[pc] = x, y
            self.div_args[out] = x, y
            yield f"have nonneg{pc} := Nat.zero_le {out}"
            yield f"have div{pc} := Nat.div_le_self {x} {y}"
            if not y.isdigit():
                yield f"try have nz{pc} : {y} ≠ 0 := by omega"
                if self.inferred:
                    if u in self.caps:
                        cap = self.caps[u]
                        yield (f"try have cap{pc} : {out} < {cap} + 1 := by "
                               f"apply Nat.div_lt_of_lt_mul; rw [Nat.mul_add {y} {cap} 1, Nat.mul_one, Nat.mul_comm {y} {cap}]; omega")
                    yield from self.rounded(pc, x, y, out)
            if self.local:
                # Keep both orientations. The source guards may use q*d
                # while the bytecode produces d*q, or vice versa.
                yield f"have floorLeft{pc} := Nat.div_mul_le_self {x} {y}"
                yield f"have floorRight{pc} := floorLeft{pc}"
                yield f"rw [Nat.mul_comm {out} {y}] at floorRight{pc}"
                yield f"try have top{pc} := Nat.lt_mul_div_succ {x} (b := {y}) (by omega)"
                yield (f"try (have upper{pc} := top{pc}; "
                       f"rw [Nat.mul_add {y} {out} 1, Nat.mul_one] at upper{pc})")
                yield (f"try (have reverse{pc} := upper{pc}; "
                       f"rw [Nat.mul_comm {y} {out}] at reverse{pc})")
                yield (f"try (have successor{pc} := top{pc}; "
                       f"rw [Nat.mul_comm {y} ({out} + 1)] at successor{pc})")
            if x in self.products and not self.linear_division():
                p, q = self.products[x]
                yield (f"try have ratio{pc} : {out} < {q} := "
                       "Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))")
                yield (f"try have flipped{pc} : {out} < {p} := by "
                       f"rw [Nat.mul_comm {p} {q}]; exact Nat.div_lt_of_lt_mul "
                       "(Nat.mul_lt_mul_of_pos_right (by omega) (by omega))")

    def comparison(self, pc, left, right):
        """Expose the leading product bound even on a branch that aborts
        before either residue is computed. Only use actually divided values."""
        for z, k in ((left, right), (right, left)):
            if z in self.div_args and self.div_args[z][0] == str(MAX):
                divisor = self.div_args[z][1]
                for q, y in ((divisor, k), (k, divisor)):
                    if q not in self.div_args:
                        continue
                    x, d = self.div_args[q]
                    if d == "0":
                        continue
                    yield f"have major{pc} := Nat.mul_le_mul_right {y} (Nat.div_mul_le_self {x} {d})"
                    yield f"rw [Nat.mul_right_comm {q} {d} {y}] at major{pc}"
                    yield f"try have mid{pc} := (Nat.le_div_iff_mul_le (show 0 < {d} by omega)).2 major{pc}"
                    yield f"have midComm{pc} := Nat.mul_comm {q} {y}"
                    yield f"have originalComm{pc} := congrArg (fun n => n/{d}) (Nat.mul_comm {x} {y})"
                    return
        if left.startswith("(modulus-1-") or right.startswith("(modulus-1-"):
            yield from self.scaled(pc, left, right)

    def scaled(self, pc, left, right):
        """Expose the linear relation between a scaled quotient, its
        scaled residue and their original numerator. Only facts derived
        from the executed operands are handed to the arithmetic tactic."""
        for part in (left, right):
            if part not in self.products:
                continue
            a, b = self.products[part]
            for q, k in ((a, b), (b, a)):
                if q not in self.div_args:
                    continue
                x, d = self.div_args[q]
                r = f"({x}%{d})"
                if r not in self.terms:
                    continue
                if d.isdigit() and k.isdigit():
                    # Isolate one integral floor before linear elimination
                    # combines several independent pairs of remainders.
                    yield f"have join{pc} : ({x}*{k})/{d} = ({r}*{k})/{d} + {q}*{k} := by omega"
                    yield f"have fullDivComm{pc} := congrArg (fun n => n/{d}) (Nat.mul_comm {x} {k})"
                    yield f"have remDivComm{pc} := congrArg (fun n => n/{d}) (Nat.mul_comm {r} {k})"
                    return
                yield f"have pieces{pc} := congrArg (fun n => n * {k}) (Nat.mod_add_div {x} {d})"
                yield f"simp only [Nat.add_mul, Nat.mul_assoc] at pieces{pc}"
                yield f"try have scaled{pc} := Nat.mul_le_mul_left {x} (show {k} ≤ {d} by omega)"
                yield f"have fullComm{pc} := Nat.mul_comm {x} {k}"
                yield f"have partComm{pc} := Nat.mul_comm {q} {k}"
                yield f"have remComm{pc} := Nat.mul_comm {r} {k}"
                if not d.isdigit():
                    yield (f"have join{pc} : ({x}*{k})/{d} = ({r}*{k})/{d} + {q}*{k} := by "
                           f"rw [← pieces{pc}, Nat.add_mul_div_left _ _ (by omega)]")
                    yield (f"try have limit{pc} : ({x}*{k})/{d} ≤ {x} := Nat.div_le_of_le_mul "
                           f"(by rw [fullComm{pc}]; exact Nat.mul_le_mul_right _ (by omega))")
                    yield f"have remDivComm{pc} := congrArg (fun n => n/{d}) remComm{pc}"
                    yield f"have fullDivComm{pc} := congrArg (fun n => n/{d}) fullComm{pc}"
                return

    def decoded(self, image):
        """DIV can disappear from a write when its output is derived. Rebuild
        the two operands from actual SSTOREs and the independent layout, so
        the ordinary floor/ceiling proof works even without an executed DIV."""
        self.packed = bool(image.packing)
        def value(t):
            if t[0] == "lit":
                return str(t[1])
            if t[0] == "scalar":
                return auto_pack.decoded(image, t[1], self.stored)
            if t[0] == "add":
                return f"({value(t[1])}+{value(t[2])})"
            raise ValueError("unsupported dynamic quotient operand")

        for i, t in enumerate(image.derived.values()):
            if t[0] == "div" and t[2][0] != "lit":
                self.quotients[f"Decoded{i}"] = value(t[1]), value(t[2])

    def linear_division(self):
        """Omega handles floors by positive literal divisors directly."""
        return (bool(self.quotients)
                and any(t.isdigit() and wide_coefficient(t)
                        for pair in self.products.values() for t in pair)
                and all(y.isdigit() and int(y) > 0 for _, y in self.quotients.values())
                and all(x.isdigit() or y.isdigit() for x, y in self.products.values()))

    def rounded(self, pc, numerator, denominator, out):
        """When a known product is rescaled, try bounding the quotient by the
        factor not present in the divisor. Lean checks the strict inequality
        before the bound may be used for a word or postcondition."""
        def terms(t):
            yield t
            if len(t) == 3:
                yield from terms(t[1])
                yield from terms(t[2])

        top, bottom = set(terms(self.lookup(numerator))), set(terms(self.lookup(denominator)))
        for i, (term, (a, b)) in enumerate(self.products.items()):
            if self.lookup(term) not in top:
                continue
            if self.lookup(a) in bottom:
                bound = b
            elif self.lookup(b) in bottom:
                bound = a
            else:
                continue
            yield (f"try have rounded{pc}_{i} : {out} < {bound} + 1 := by "
                   "apply Nat.div_lt_of_lt_mul; "
                   f"simp only [{PRODUCTS}]; omega")

    def polynomial(self, slots):
        """Recover constraints lost by treating all products as independent.

        Expand products of sums and Nat subtractions, then order the factors.
        Generalize quotients and reads before normalization so that coefficients
        end up on the outside of each monomial, where omega recognizes them.
        """
        fields = {f"field{slot}": f"s.current {slot}" for slot in slots}
        product_divisor = any(d in self.products for _, d in self.quotients.values())
        yield from polynomial(self.quotients, fields, ["inv"], both=self.inferred,
                              product_divisor=product_divisor)


def polynomial(quotients, atoms, premises, *, both=False, product_divisor=False):
    """Prove a Nat polynomial bound with a floor lemma for each quotient."""
    for pc, (x, y) in quotients.items():
        yield f"have floor{pc} := Nat.div_mul_le_self {x} {y}"
        if both and not y.isdigit():
            yield f"have ceil{pc} := Nat.lt_mul_div_succ {x} (b := {y})"
            # Products may only be known positive in the original coordinates.
            # Use that fact before generalization severs the connection.
            if product_divisor:
                yield f"try specialize ceil{pc} (by omega)"
    at = " ".join([*premises, *(f"floor{pc}" for pc in quotients),
                   *(f"ceil{pc}" for pc, (_, y) in quotients.items() if both and not y.isdigit()), "⊢"])
    for pc, (x, y) in reversed(quotients.items()):
        yield f"generalize ({x}/{y}) = quotient{pc} at {at}"
    for label, atom in atoms.items():
        yield f"generalize ({atom}) = {label} at {at}"
    if product_divisor:
        # The divisor can repeat three or more factors across both bounds.
        # Keep the right-associated order to avoid a rewrite cycle.
        yield f"simp only [Nat.mul_sub, Nat.sub_mul, {PRODUCTS}] at {at}"
    else:
        # For weighted sums, keep numeric coefficients on the outside
        # of the generalized monomials so omega can compare fee weights.
        yield ("simp only [Nat.mul_sub, Nat.sub_mul, Nat.add_mul, Nat.mul_add, "
               f"← Nat.mul_assoc, Nat.mul_comm, Nat.mul_right_comm] at {at}")
    yield "omega"
