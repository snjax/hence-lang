"""Construct a replayable Stable instance from supplied bytes, links and verified token code."""
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re

import stable_views

ROOT = Path(__file__).resolve().parents[1]
PREFIX = "Hence.Stable."
MODEL = "Hence.DSL.Examples.Stable"
MODULE = "StableLink"
PAIRS = ("AB", "BA", "BC", "AC", "CA", "CB")


# Numeric control-flow labels in non-frame expressions, pinned to the base image.
# Other literals (event gas, ABI widths, arithmetic bounds) stay unchanged.
CODE_OFFSETS = frozenset({
    341,404,435,460,529,530,531,535,547,548,644,693,707,795,846,854,866,874,
    885,1002,1036,1044,1056,1064,1075,1080,1083,1129,1169,1202,1318,1342,
    1344,1362,1365,1433,1470,1495,1519,1574,1583,1591,1603,1624,1637,1659,
})


@dataclass(frozen=True)
class Pricing:
    fee: int = 2500
    admin: int = 2
    rate: int = 6000

    def __post_init__(self):
        if (any(type(x) is not int for x in (self.fee, self.admin, self.rate)) or
                not (2 <= self.fee < 65536 and 2 <= self.admin < 256 and
                     512 <= self.rate <= 24856 and self.rate % 2 == 0)):
            raise ValueError("unsupported Stable arithmetic layout")

    @property
    def parameters(self):
        return dict(feeDivisor=self.fee, adminDivisor=self.admin,
                    curveRate=self.rate, curveSlope=self.rate - 1)


@dataclass(frozen=True)
class Binding:
    pool: int
    a: int
    b: int
    c: int
    pricing: Pricing = Pricing()
    getters: tuple[stable_views.Getter, ...] = ()

    def __post_init__(self):
        prev = -1
        for i, row in enumerate(self.getters):
            if (not isinstance(row, stable_views.Getter) or type(row.index) is not int or
                    not prev < row.index <= 10 + i or not re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_]*", row.name)
                    or (row.field, row.output) not in {("provider", "address"), ("shares", "uint256")}
                    or type(row.selector) is not int or not 0 <= row.selector < 2**32):
                raise ValueError("invalid scalar getter")
            prev = row.index
        addresses = (self.pool, *self.coins)
        if len(set(addresses)) != 4 or any(type(n) is not int or not 10 < n < 2**160 for n in addresses):
            raise ValueError("Expected four distinct ordinary addresses")

    @property
    def coins(self):
        return self.a, self.b, self.c

    @property
    def arguments(self):
        return {} if self.pricing == Pricing() else self.pricing.parameters

    @property
    def source(self):
        alias = " as StableCore" if self.getters else ""
        declaration = (f"link Stable{alias} nonzero outsideCancunPrecompiles {{ pool := {self.pool}, "
                       f"coinA := {self.a}, coinB := {self.b}, coinC := {self.c} }}" +
                       "".join(f" with {key} := {value}" for key, value in self.arguments.items()))

        if not self.getters:
            return declaration
        methods = "base.methods"
        for row in self.getters:
            ty = ".address" if row.output == "address" else ".uint"
            methods = (f"({methods}.insertIdx {row.index}\n"
                       f'    ⟨⟨"{row.name}",[],{ty},.view⟩,[],.scalar "{row.field}"⟩)')
        return declaration + f"""

abbrev Stable.links := StableCore.links
def Stable.withViews (base : Contract) : Contract :=
  {{base with methods := {methods}}}

def Stable : Contract := Stable.withViews StableCore
set_option maxHeartbeats 5000000 in
theorem Stable.checked : Stable.valid = true := by decide +kernel"""

    def growth(self):
        a, b, c = [(n.bit_length() - 1) // 8 for n in self.coins]
        extra = ((308, stable_views.growth(self.getters)),) if self.getters else ()
        return extra + ((400, a), (431, b), (456, c), (464, a), (468, b), (472, c),
                (548, 19+a+b+c), (632, a), (654, a))

    def pc(self, n):
        saved = 4 * sum(n >= stop for stop in range(178, 309, 26))
        return n - saved + sum(count for at, count in self.growth() if n >= at)


def prices(init, runtime):
    words = (len(runtime) + 31) // 32
    boot = 31 + 6 * words + words**2 // 512
    base = 53000 + 2*((len(init) + 31)//32) + sum(4 if b == 0 else 16 for b in init)
    return boot, base, base + boot + 200 * len(runtime)


def literal(bs):
    return "[" + ",".join(map(str, bs)) + "]"


def code_source(binding, init, runtime):
    if (binding.pc(1667) != len(runtime) or len(init) != len(runtime)+18 or
            not init.endswith(runtime)):
        raise ValueError("Stable image does not match linked size or constructor")
    pc, dests = 0, []
    while pc < len(runtime):
        op = runtime[pc]
        if op == 0x5b:
            dests.append(pc)
        pc += 1 + max(0, op - 0x5f) * (0x60 <= op <= 0x7f)
    return f"""import Hence.EVM.Machine

namespace Hence.Stable

def code : EVM.Bytes := {literal(runtime)}
def init : EVM.Bytes := {literal(init[:18])} ++ code
def reject : Nat := 54

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem destinations : EVM.jumpdests code = {literal(reversed(dests))} := by decide +kernel

end Hence.Stable
"""


def _path(link, runtime, pair, start):
    """Witness each concrete path through the shared PUSH/SWAP tail."""
    stack = []
    pc = link.pc(start)
    end = link.pc(548)
    gas = 0
    lines = []
    for _ in range(32):
        if pc == end:
            break
        if not 0 <= pc < end:
            raise ValueError(f"invalid {pair} path")
        op = runtime[pc]
        step = "rfl"
        pc += 1
        if op == 0x5b:
            charged = 1
        elif 0x60 <= op <= 0x7f:
            charged, size = 3, op-0x5f
            n = int.from_bytes(runtime[pc:pc+size], "big")
            stack.insert(0, n)
            if size > 2:
                step = f"(by rw [← show read {size} (code.drop {pc}) = {n} by decide +kernel]; rfl)"
            pc += size
        elif 0x90 <= op <= 0x92:
            charged, pos = 3, op-0x8f
            if pos >= len(stack):
                raise ValueError(f"empty {pair} stack")
            stack[0], stack[pos] = stack[pos], stack[0]
        elif op == 0x56 and stack:
            charged, pc = 8, stack.pop(0)
            step = "(Storage.jump rfl (by rw [destinations]; decide))"
        else:
            raise ValueError(f"Unexpected instruction on {pair} path")
        gas += charged
        lines.append(f"  refine Storage.first (g := {charged}) (b := ⟨{pc},{literal(stack)},[]⟩) (t := s)")
        lines.append(f"    {step} (by simp) ?_")
    order = pair + next(k for k in "ABC" if k not in pair)
    expected = [link.coins["ABC".index(k)] for k in order]
    if pc != end or stack != expected or gas not in range(35, 56, 4):
        raise ValueError(f"Unexpected asset permutation {pair} {order} {stack} {expected} {pc} {end} {gas}")
    return gas, f"""theorem {pair.lower()} (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain code i e ⟨{link.pc(start)},[],[]⟩ s {gas}
      ⟨{end},{literal(expected)},[]⟩ s := by
""" + "\n".join(lines) + "\n  exact Storage.Path.refl _ _\n\n"


def permutation(link, runtime, pair, start):
    return _path(link, runtime, pair, start)[1]


def route_costs(link, runtime):
    """Recover actual path costs from the supplied bytes, without forecasts."""
    costs = {pair: _path(link, runtime, pair, 167+26*i)[0] for i, pair in enumerate(sorted(PAIRS))}
    if sorted(costs.values()) != list(range(35, 56, 4)):
        raise ValueError("inconsistent Stable asset paths")
    return costs


def price_paths(part, link, runtime, *, scan=True):
    """Inspect PUSH operands in the delivered code after final relocation."""
    from segments import boundaries, read_code, render
    spec = ROOT / "scripts" / ("stable_" + part.removesuffix("Paths").lower() + ".json")
    data = json.loads(spec.read_text())
    reference = read_code(spec.parent / data.pop("runtime"))
    instructions = set(boundaries(reference))
    # Check the opcode shape before expanding stack expressions on supplied
    # bytes. A malformed DUP/MUL chain can otherwise grow exponentially.
    for fragment in data["fragments"]:
        start, end = fragment[1:3]
        for pc in range(start, end):
            if pc in instructions and (link.pc(pc) >= len(runtime) or runtime[link.pc(pc)] != reference[pc]):
                raise ValueError(f"unsupported {part} opcode at {link.pc(pc)}")
        fragment[1:3] = link.pc(start), link.pc(end)
    if scan and part == "PayPaths":
        data["imports"].append("Hence.Stable.ScratchStore")
        data["scratch_store"] = True
    return render(code=runtime, scan_region=scan, **data)


def specialize_model(module, text, link):
    """Instantiate only the mathematical specification and its DSL theorems."""
    part = module.split(".")[-1]
    if module == MODEL:
        return re.sub("^link Stable .*", link.source, text, flags=re.M)
    if part == "StableLedger" and link.getters:
        text = text.replace("Contract.invariant, Stable,", "Contract.invariant, Stable, Stable.withViews, StableCore,")
    if part == "StableMath":
        # Never relocate prices as addresses or instruction offsets.
        p = link.pricing
        for name, value in dict(Rate=p.rate, Slope=p.rate-1, HalfRate=p.rate//2,
                                FeeDivisor=p.fee, AdminDivisor=p.admin).items():
            prefix = f'scoped notation "stable{name}" => '
            text, count = re.subn("^" + prefix + r"\(\d+ : Nat\)$", prefix + f"({value} : Nat)", text, flags=re.M)
            if count != 1:
                raise ValueError(f"missing pricing notation {name}")
        return text
    sites = {30: link.a, 40: link.b, 50: link.c, 257: link.pool}
    return re.sub(r"--[^\n]*|/-[\s\S]*?-/|(\b(?:30|40|50|257)\b)",
                  lambda m: str(sites[int(m[1])]) if m[1] else m[0], text)


def specialize(module, text, link, init, runtime, *, scan=True):
    part = module.split(".")[-1]
    if part == "Code":
        return code_source(link, init, runtime)
    if module.startswith(MODEL):
        return specialize_model(module, text, link)
    if link.getters and module.startswith(PREFIX):
        result = stable_views.specialize(part, text, link, runtime)
        if result is not None:
            relocate, text = result
            if not relocate:
                return text
    if part in ("CalcPaths", "PayPaths", "PredicatePaths", "HintPaths"):
        return price_paths(part, link, runtime, scan=scan)
    if part == "Table":
        return text
    if part == "SeedPaths":
        text = text[:text.index("theorem ab ")]
    boot, base, paid = prices(init, runtime)
    fees = {354: boot, 339: boot-15, 79838: base, 413592: paid}
    sites = {30: link.a, 40: link.b, 50: link.c, 257: link.pool}

    def number(m):
        if not m[1]:
            return m[0]
        n = int(m[0])
        before = text[max(m.start()-30, 0):m.start()]
        if part in ("Deployment", "Creation") and n in fees:
            return str(fees[n])
        if part not in ("Methods", "Paths", "PredicatePaths") and n in sites:
            return str(sites[n])
        if module.startswith(PREFIX) and part not in ("Creation", "Deployment") and 178 <= n <= 1667:
            if ((part == "Methods" and before.endswith(",")) or
                    before.endswith(("⟨", "Frame.mk ", "code[", "code.drop ", "pc := ", "then ", "else ")) or
                    n in CODE_OFFSETS):
                return str(link.pc(n))
        return m[0]

    text = re.sub(r"--[^\n]*|/-[\s\S]*?-/|(\b\d+\b)", number, text)
    if part == "SeedPaths":
        for i, pair in enumerate(("AB", "AC", "BA", "BC", "CA", "CB")):
            text += permutation(link, runtime, pair, 167+26*i)
        text += "end Hence.Stable.Seed\n"
    if part == "RouteEntry":
        costs = route_costs(link, runtime)
        extra = "def permutationFee : Route → Nat\n" + "".join(
            f"  | .{pair.lower()} => {costs[pair]}\n" for pair in PAIRS)
        text = text.replace(" 20", " (permutationFee d)")
        text = text.replace("theorem swapPath", extra + "\ntheorem swapPath")
    if part in ("SetupPaths", "SeedCommitPaths", "SeedPackets"):
        for at, delta in link.growth():
            if at in (308, 548) or delta < 2:
                continue
            pc = link.pc(at)
            pattern = rf"(refine (?:Storage)?\.first .*?⟨{pc},\[(\d+),[^\n]*\n    )rfl "
            def fast(m):
                return (m[1] + f"(by rw [← show read {delta+1} (code.drop {pc-delta-1}) = "
                        + m[2] + " by decide +kernel]; rfl) ")
            text = re.sub(pattern, fast, text)
    return text


def roots(origin):
    names = ["Stable." + suffix for suffix in (
        "delivered", "deliveryHistory", "deployment", "certified", "Creation.checkedWith",
        "Cycle.Volume.bounded", "Cycle.interval", "history")]
    if origin is not None:
        names.extend(("Stable.createdAt", "Stable.sequential"))
    names.extend(("Token.certified", "Token.Creation.ready", "StableB.certified",
                  "Request.StableB.delivered", "StableB.issued", "StableB.Creation.ready"))
    names.append("DSL.Examples.Stable.Priced.extrema")
    return ["Hence." + name for name in names]


def delivery(link, init, runtime, images, origin):
    _, base, total = prices(init, runtime)
    arguments = "".join(f" ({key} := {value})" for key, value in link.arguments.items())
    prefix, suffix = ("DSL.Examples.Stable.withViews (", ")") if link.getters else ("", "")
    params = dict(VIEWS=prefix, PARAMS=arguments + suffix, A=link.a, B=link.b, C=link.c,
                  POOL=link.pool, BASE=base, TOTAL=total, INIT=literal(init), RUNTIME=literal(runtime))
    for key, data in images.items():
        params[key.replace(".creation", "_init").replace(".runtime", "_runtime").upper()] = literal(data)
    source = (ROOT / "scripts/StableLink.lean.in").read_text()
    if origin is not None:
        params.update(SENDER=origin.sender, NONCE=origin.nonce)
        source += (ROOT / "scripts/StableCreate.lean.in").read_text()
    source += "".join(f"#print axioms {r}\n" for r in roots(origin))
    return re.sub(r"@([A-Z_]+)@", lambda m: str(params[m[1]]), source)


def project(folder, link, init, runtime, origin=None, images=None, *, scan=True):
    files = set()

    def emit(module):
        if not module.startswith((PREFIX, MODEL)):
            return module
        out = module.replace("Hence.", MODULE + ".")
        if out in files:
            return out
        files.add(out)
        src = (ROOT / (module.replace(".", "/") + ".lean")).read_text()
        src = specialize(module, src, link, init, runtime, scan=scan)
        src = re.sub(r"^import (Hence[\w.]+)", lambda m: "import " + emit(m[1]), src, flags=re.M)
        dst = folder / (out.replace(".", "/") + ".lean")
        dst.parent.mkdir(exist_ok=True, parents=True)
        if not dst.is_file() or dst.read_text() != src:
            dst.write_text(src)
        return out

    emit(PREFIX + "CycleVolume")
    emit(MODEL + "Extrema")
    import fixed_supply as fixed
    token_src = (ROOT / "examples/tokens/StableB.hence").read_bytes().decode("utf-8")
    package, token_files, _ = fixed.library(folder, token_src)
    files.update(token_files)
    if images is None:
        images = {}
        for field in ("creation", "runtime"):
            for token, path in (("token", ROOT / "backend" / f"token.{field}.hex"),
                                ("six", folder / f"{field}.hex")):
                images[f"{token}.{field}"] = bytes.fromhex(path.read_text().strip()[2:])
    (folder / "StableLink.lean").write_text(delivery(link, init, runtime, images, origin))
    (folder / "lakefile.toml").write_text(
        f'name = "stablelinked"\ndefaultTargets = ["{MODULE}"]\n\n[[lean_lib]]\nname = "{MODULE}"\n'
        f'\n[[lean_lib]]\nname = "{package}"\n'
        f'\n[[require]]\nname = "hence"\npath = {json.dumps(os.path.relpath(ROOT, folder))}\n')
    (folder / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())
    return files | {MODULE}

