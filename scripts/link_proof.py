"""Instantiate a pool proof with supplied *bytes* and a closed link declaration.

Independent of the Python assembler. All relocations are proof hints: Lean
must validate the new instructions, routing, gas, on-chain state and history.
"""
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / ".work"
PACKAGE = "PoolLink"
LP = "FormalEVM.Liquidity."
V1 = "FormalEVM.V1."
NUMBER = r"(0x[0-9a-fA-F]{1,40}|[1-9][0-9]{0,48})"
DECLARATION = re.compile(
    r"\s*link\s+(Liquidity|V1)\s+nonzero\s+outsideCancunPrecompiles\s*\{\s*"
    rf"pool\s*:=\s*{NUMBER}\s*,\s*assetA\s*:=\s*{NUMBER}\s*,\s*"
    rf"assetB\s*:=\s*{NUMBER}\s*\}}\s*", re.ASCII)


@dataclass(frozen=True)
class Link:
    pool: int
    a: int
    b: int
    profile: str = "Liquidity"

    @property
    def v1(self):
        return self.profile == "V1"

    @property
    def prefix(self):
        return self.profile.lower()

    @property
    def images(self):
        return (self.prefix + ".creation", self.prefix + ".runtime", "token.creation", "token.runtime")

    @classmethod
    def parse(cls, source):
        m = DECLARATION.fullmatch(source)
        if not m:
            raise ValueError("expected a closed Liquidity or V1 link, see examples/pools/Linked.fem")
        addresses = tuple(int(x, 0) for x in m.groups()[1:])
        if len(set(addresses)) != 3 or not all(10 < n < 2**160 for n in addresses):
            raise ValueError("expected three distinct addresses outside Cancun precompiles")
        return cls(*addresses, m[1])

    @property
    def shared(self):
        return min(self.a, self.b) >= 2**152

    @property
    def mask(self):
        # Ask Lean to prove the selected orientation at both uses. The chosen
        # word and operation must match the supplied runtime bytes.
        bits = self.a & ~self.b & 255
        return bits & -bits if self.a > 255 else 0

    def pc(self, original):
        return original + sum(n for start, n in self.relocations() if start <= original)

    def extra_destinations(self):
        if not self.shared:
            return {}
        if self.v1:
            return {"constA": 234, "constB": 278, "retA": self.pc(332)-1}
        return {"constA": 220, "constB": 264, "retA": self.pc(812)-1, "retB": self.pc(852)-1}

    def relocations(self):
        # Each trade header is aligned to an even PC for the compact router.
        # Swap headers end on an even byte. Buy headers have one pad byte.
        a, b, xor = ((n.bit_length() - 1) // 8 for n in (self.a, self.b, self.a ^ self.b))
        test = 0 if self.mask else a
        widths = (a + a % 2, b + b % 2, a - a % 2, b - b % 2)
        seed = (a, b)
        if self.shared:
            # Each swap loads a return PC and jumps to the continuation of
            # the corresponding buy. constA fits one byte, constB two bytes.
            widths = (0, 2, 20, 20)
            seed = (5, b if self.v1 else 6)
        headers = (186, 208, 231, 255) if self.v1 else (176, 198, 222, 246)
        prices = ((475, test), (670, xor), (740, test))
        return tuple(zip(headers, widths)) + (
            ((332, seed[0]), (372, seed[1])) + prices if self.v1 else
            prices + ((812, seed[0]), (852, seed[1]), (1077, a), (1112, b)))


def mask_branch(text, link, part):
    """JUMPI consumes a word. No flag normalization or extra gas is needed."""
    title = "unpack" if part == "QuotePaths" else "changeReserves"
    i = text.index("theorem " + title + " ")
    j = text.index("\ntheorem ", i)
    block = text[i:j]
    word = f"({link.mask} &&& asset)"
    block = block.replace(f",[{link.a},asset,", f",[{link.mask},asset,")
    block = block.replace(f"flag ({link.a} = asset)", word)
    block = re.sub(rf"if {link.a} = asset then (\d+) else (\d+)",
                   lambda m: f"if {word} = 0 then {m[2]} else {m[1]}", block)
    block = block.replace("Storage.branchFlag", "Storage.branchWord")
    return text[:i] + block + text[j:]


def seed_steps(link, side):
    """Check the two concrete jumps and their stack/memory effect for any input."""
    a = side == "A"
    word = link.a if a else link.b
    labels = link.extra_destinations()
    const = labels["const" + side]
    ret = labels["ret" + side]
    end = ret + 1
    second = ret - (3 if a else 4)
    after = const + 22
    stack = "0,28,100,0,32"
    lines = []

    def step(cost, pc, prefix, check="rfl"):
        suffix = "" if link.v1 else " (t := s)"
        name = ".first" if link.v1 else "Storage.first"
        lines.append(f"  refine {name} (g := {cost}) (b := ⟨{pc},[{prefix},{stack}],m⟩){suffix}\n"
                     f"    {check} (by simp) ?_")

    def jump(pc, dst, prefix):
        if link.v1:
            check = (f"(by simp only [EVM.step, show (code[{pc}]?.getD 0).toNat = 0x56 by rfl,"
                     f" ite_eq_left (show {dst} ∈ jumpdests code by rw [destinations]; decide)])")
        else:
            check = "(Storage.jump rfl (by rw [destinations]; decide))"
        step(8, dst, prefix, check)

    step(3, second, ret)
    step(3, ret-1, f"{const},{ret}")
    jump(ret-1, const, ret)
    step(1, const+1, ret)
    step(3, after, f"{word},{ret}",
         f"(by rw [← show read 20 (code.drop {const+2}) = {word} by decide +kernel]; rfl)")
    step(3, after+1, f"{ret},{word}")
    jump(after+1, ret, word)
    step(1, end, word)
    if link.v1:
        signature = "(i : Input) (m : Bytes) :\n    EVM.Path code i"
        start_state, end_state, finish = "", "", "  exact .refl _"
    else:
        signature = "(i : Input) (e : Storage.Env) (s : Storage.State) (m : Bytes) :\n    Storage.Plain code i e"
        start_state, end_state, finish = " s", " s", "  exact Storage.Path.refl _ _"
    return (f"private theorem load{side} {signature} ⟨{second-3},[{stack}],m⟩{start_state} 30\n"
            f"      ⟨{end},[{word},{stack}],m⟩{end_state} := by\n" +
            "\n".join(lines + [finish]) + "\n\n")


def shared_paths(text, link, part):
    if part == "QuoteEntry":
        return (text.replace("16 + buy.toNat", "if buy then 21 else 31")
                .replace("independentPath code 4 ", "independentPath code (if buy then 6 else 8) "))
    if part in ("Order", "Setup"):
        text = text.replace(".seed => 40", ".seed => 67")
        if link.v1:
            return text
        return text.replace(".seed => 22+2+40", ".seed => 22+2+67").replace(".seed => 36", ".seed => 63")
    if part == "Live":
        # A shared load takes 30 gas in place of 3. Budget the exact
        # extra work once in V1 and twice in Liquidity.
        extra = 27 if link.v1 else 54
        text = text.replace("def reserve : Nat := 75000", f"def reserve : Nat := {75000+extra}")
        if link.v1:
            return text.replace("o.priceA ≤ 40", "o.priceA ≤ 67")
        return text.replace("o.priceA ≤ 68", "o.priceA ≤ 91").replace("o.priceB ≤ 39", "o.priceB ≤ 63")
    if part != "Prepare":
        return text
    for side, name, gas in (("A", "bodySeed", 40), ("B", "otherSeed", 36)):
        if side == "B" and link.v1:
            continue
        i = text.index("theorem " + name + " ")
        j = text.index("\n\n", i)
        block = text[i:j]
        block = block[:block.rindex("  refine ")]
        block = block.replace(f" {gas}\n", f" {gas+27}\n", 1)
        args = "i _" if link.v1 else "i e s _"
        text = text[:i] + seed_steps(link, side) + block + f"  exact load{side} {args}" + text[j:]
    return text


def gas(init, runtime):
    words = (len(runtime) + 31) // 32
    boot = 31 + 6 * words + words**2 // 512
    base = 53000 + 2 * ((len(init) + 31) // 32) + sum(16 if b else 4 for b in init)
    return boot, base, base + boot + 200 * len(runtime)


def common(part, src):
    """Select shared trade definitions, omitting the obsolete V1 runtime paths."""
    def segment(start, stop):
        begin = src.index(start)
        return src[begin:src.index(stop, begin)]

    def finish(piece):
        return piece.rstrip() + "\n\nend " + re.search(r"^namespace (.+)$", src, re.M)[1] + "\n"

    def block(name):
        return segment("def " + name + " ", "\n\n") + "\n\n"

    if part in ("QuoteMath", "Reject"):
        return src
    if part == "Quote":
        return finish(segment("import FormalEVM.V1.QuoteMath", "def reserves") +
                      "\n\n".join(re.findall(r"^def [\s\S]*?(?=\n\n)", src, re.M)))
    if part == "QuoteWorld":
        return finish(src[:src.index("variable {p")])
    if part == "QuoteDSL":
        return finish(src[:src.index("theorem accepted_iff")])
    if part == "QuoteEntry":
        return finish("""import FormalEVM.V1.QuoteWorld
import FormalEVM.V1.QuoteDSL
import FormalEVM.Proof.Independent

namespace FormalEVM.V1
open EVM
def arg (i : Input) (off : Nat) := read 32 (i.data.drop off)
end FormalEVM.V1

""" + segment("namespace FormalEVM.V1.Quote", "def trade ") + block("selectCost") + block("Allowed"))
    if part == "Request":
        return ("import FormalEVM.V1.QuoteEntry\n\n" + segment("namespace FormalEVM.V1", "def message")
                + segment("def amount", "def orderFor") + src[src.index("private theorem lengths"):])
    if part == "Publish":
        return finish("import FormalEVM.V1.Request\n\n" + segment("namespace FormalEVM.V1", "namespace Job"))
    if part == "Creation":
        return finish("import FormalEVM.Token.Deployment\nimport FormalEVM.World.ExecutionOps\n\n"
                      + segment("namespace FormalEVM.V1.Creation", "def deployGas")
                      + segment("structure Request", "def model"))
    if part == "CommitMath":
        return finish(segment("import FormalEVM.V1.Quote", "variable {x") +
                      segment("def tradeMem", "theorem chooseReturn"))
    if part == "Commit":
        return finish(src[:src.index("theorem seedBinding")].replace("import FormalEVM.V1.Dispatch\n", "")
                      + segment("def appendLog", "variable (")
                      + "variable (e : Storage.Env) (s : Storage.State)\nopen Storage (Meter)\n\n"
                      + segment("def traded", "variable {x"))
    if part == "CommitWorld":
        return finish(src[:src.index("variable {p")].replace("import FormalEVM.V1.Restore\n", "")
                      + segment("def tradeReceipt", "variable {x"))
    if part == "CommitLive":
        return finish(src[:src.index("theorem seedBound")] +
                      segment("theorem tradeBound", "private theorem receiptSuccess"))
    raise ValueError(f"unexpected V1 dependency {part}")


def specialize(module, src, link, init, runtime):
    part = module.split(".")[-1]
    if module.startswith(V1) and not link.v1:
        src = common(part, src)
    if link.v1 and part == "Scope":
        # V1 already proves checkedLifetime. Reuse the executable preflight
        # that packages its budget, target and key checks for developers.
        scope = (ROOT / "FormalEVM/Liquidity/HistoryWorld/Scope.lean").read_text()
        checks = (scope[scope.index("/-- Calls to the tokens"):]
                  .replace("preflightOf {P : PoolStep} (cert : Preserves P)", "preflight_sound")
                  .replace("Step P k", "Step k").replace("checkedLifetimeOf cert", "checkedLifetime")
                  .replace("end FormalEVM.Liquidity.Creation", "end FormalEVM.V1.Creation"))
        src = src[:src.index("end FormalEVM.V1.Creation")] + checks
    boot, base, cost = gas(init, runtime)
    prices = ({176: boot, 161: boot - 15, 65538: base, 219114: cost} if link.v1 else
              {298: boot, 283: boot - 15, 75618: base, 356316: cost})

    def substitute(m):
        if not m["number"]:  # comments
            return m[0].replace("address 256", f"address {link.pool}")
        n = int(m[0])
        before = src[max(0, m.start()-50):m.start()]
        if part in ("Deployment", "Creation") and n in prices:
            return str(prices[n])
        if n == 256 and part != "Paths":
            if re.search(r"[\^<%]\s*$", before) or src[m.end():].startswith("^"):
                return m[0]
            return str(link.pool)
        if n == 30 and part != "Methods":
            return str(link.a)
        if n == 40 and not re.search(r"(?:\.seed => (?:22\+2\+)?|⟩ s |sender⟩ |o\.priceA ≤ )$", before):
            return str(link.b)
        if n == 54 and part in ("Order", "Kept", "Prepare"):
            return str(link.a ^ link.b)
        if (link.v1 or module.startswith(LP) or part in ("Commit", "Quote")) and 170 <= n <= 1402:
            # Frame PCs, byte offsets, router headers, and explicit jump
            # destinations. In particular the fee numerator 997 and
            # denominator 1000 also occur as PCs in the LP update paths.
            if (part == "Methods" or
                    before.endswith(("⟨", "code.drop ", "code[", "Frame.mk ", "then ", "else ", "=> ", "Position ", "decide : ¬")) or
                    (before.endswith("[") and n in (405,481,514,547,558,598,746,767,940,1067,1217,1320))):
                return str(link.pc(n))
        return m[0]

    text = re.sub(r"--[^\n]*|/-[\s\S]*?-/|(?P<number>\b\d+\b)", substitute, src)
    if link.shared:
        text = shared_paths(text, link, part)
    if link.mask and part in ("CommitPaths", "QuotePaths"):
        text = mask_branch(text, link, part)
    if part in ("Prepare", "CommitPaths", "QuotePaths"):
        # Kernel computation of a concrete immediate is much cheaper than
        # asking the elaborator to unify a long read with a decimal literal.
        for end, extra in link.relocations()[4:]:
            if link.shared and (end == 332 if link.v1 else end in (812, 852)):
                continue
            pc = link.pc(end)
            pattern = rf"(refine (?:Storage)?\.first .*?⟨{pc},\[(\d+),[^\n]*\n    )rfl "
            def fast(m):
                return (m[1] + f"(by rw [← show read {extra+1} (code.drop {pc-extra-1}) = "
                        + m[2] + " by decide +kernel]; rfl) ")
            text = re.sub(pattern, fast, text)
    return text


def literal(code):
    return "[" + ",".join(map(str, code)) + "]"


def code_source(link, init, runtime):
    if len(runtime) != link.pc(767 if link.v1 else 1402) or len(init) != 18 + len(runtime) or not init.endswith(runtime):
        raise ValueError("unexpected pool image lengths or init suffix")
    src = (ROOT / "FormalEVM" / link.profile / "Code.lean").read_text()
    dest = re.search(r"jumpdests code = (\[[0-9, ]+\])", src)[1]
    labels = [link.pc(n) for n in json.loads(dest)] + list(link.extra_destinations().values())
    src = src.replace(dest, str(sorted(labels, reverse=True)))
    return (f"import FormalEVM.EVM.Machine\n\nnamespace FormalEVM.{link.profile}\n\n"
            f"def code : EVM.Bytes := {literal(runtime)}\n"
            f"def init : EVM.Bytes := {literal(init[:18])} ++ code\n\n"
            + src[src.index("def reject"):])


def roots(link, origin):
    names = ["deployment", "certified", "Creation.created_iff", "Creation.ready", "Creation.bootstrap",
             "Creation.preflight_sound"]
    if link.v1:
        names.extend(["single", "history", "Creation.lifetime", "Creation.checkedLifetime"])
    else:
        names.extend(["Creation.independent", "HistoryWorld.certifiedHistory", "HistoryWorld.surplus",
                      "Creation.reconcile", "Creation.growth", "Creation.donations", "Creation.rate",
                      "Creation.attribution"])
    names.extend(["applicable_iff", "delivered"])
    result = [f"FormalEVM.{link.profile}.{name}" for name in names] + [
        "FormalEVM.Token." + name for name in ("Creation.deployment", "certified", "External.certificate")]
    if origin is not None:
        result.extend([f"FormalEVM.{link.profile}.{name}" for name in ("createdAt", "sequential")])
    return result


def delivery(link, init, runtime, token_init, token_runtime, origin, *, net_permille=None):
    _, base, total = gas(init, runtime)
    bindings = {
        "PARAMS": "" if net_permille is None else f" (netPermille := {net_permille})",
        "MODULE": "V1.Scope" if link.v1 else "Liquidity.HistoryWorld.Attribution",
        "PROFILE": link.profile, "HISTORY": "" if link.v1 else " HistoryWorld",
        "POOL_STEP": "" if link.v1 else "Pool ", "ASSET": "token" if link.v1 else "asset",
        "POOL": link.pool, "A": link.a, "B": link.b, "BASE": base, "TOTAL": total,
        "INIT": literal(init), "RUNTIME": literal(runtime), "TOKEN_INIT": literal(token_init),
        "TOKEN_RUNTIME": literal(token_runtime),
    }
    template = (ROOT / "scripts/PoolLink.lean.in").read_text() + "\n"
    if origin is not None:
        template = "import FormalEVM.EVM.CreateAddress\n" + template
        template += (ROOT / "scripts/PoolCreate.lean.in").read_text() + "\n"
        bindings.update(SENDER=origin.sender, NONCE=origin.nonce)
    src = re.sub(r"@([A-Z_]+)@", lambda m: str(bindings[m[1]]), template)
    return src + "".join(f"#print axioms {root}\n" for root in roots(link, origin))


def quote_paths(src, link, runtime):
    """Derive both swap proofs from the supplied instructions at their linked PCs.

    Work after relocation. Even numerators that happen to equal a destination,
    amount, address or gas charge are never interpreted as an offset.
    """
    import segments
    for name, start, end, stack in segments.QUOTE:
        if name in ("priceIn", "priceOut"):
            begin = src.index("theorem " + name + " ")
            stop = src.index("\ntheorem ", begin)
            proof = segments.segment(name, link.pc(start), link.pc(end), stack, code=runtime)
            src = src[:begin] + proof + src[stop:]
    return src


def project(folder, source, init, runtime, token_init, token_runtime, origin=None, *, net_permille=None):
    link = Link.parse(source)
    binding = source.strip()
    if net_permille is not None:
        if type(net_permille) is not int or not 343 <= net_permille < 1000:
            raise ValueError("expected netPermille between 343 and 999")
        binding += f" with netPermille := {net_permille}"
    built = set()

    def emit(module):
        if not module.startswith((LP, V1, "FormalEVM.DSL.Examples.Liquidity", "FormalEVM.DSL.Examples.V1")):
            return module
        if module in (V1 + "Events", V1 + "Packet") or (not link.v1 and module == V1 + "Memory"):
            return module
        out = module.replace("FormalEVM.", PACKAGE + ".")
        if out in built:
            return out
        built.add(out)
        src = (ROOT / (module.replace(".", "/") + ".lean")).read_text()
        if module == f"FormalEVM.{link.profile}.Code":
            src = code_source(link, init, runtime)
        elif module in (f"FormalEVM.DSL.Examples.{link.profile}", "FormalEVM.DSL.Examples.V1"):
            # Liquidity reuses the V1 swap semantics. Both contracts use
            # precisely the same addresses and the same price coefficient.
            name = module.rsplit(".", 1)[1]
            declaration = binding.replace(link.profile, name, 1)
            src = re.sub(rf"^link {name} .*", declaration, src, flags=re.M)
        else:
            src = specialize(module, src, link, init, runtime)
            if net_permille is not None:
                if module == "FormalEVM.DSL.Examples.V1Math":
                    declaration = 'scoped notation "v1NetPermille" => (997 : Nat)'
                    if src.splitlines().count(declaration) != 1:
                        raise ValueError("missing V1 pricing parameter")
                    src = src.replace(declaration, f'scoped notation "v1NetPermille" => ({net_permille} : Nat)')
                elif module == f"FormalEVM.{link.profile}.QuotePaths":
                    src = quote_paths(src, link, runtime)
        src = re.sub(r"^import (FormalEVM[\w.]+)", lambda m: "import " + emit(m[1]), src, flags=re.M)
        dst = folder / (out.replace(".", "/") + ".lean")
        dst.parent.mkdir(exist_ok=True, parents=True)
        dst.write_text(src)
        return out

    emit(V1 + "Scope" if link.v1 else LP + "HistoryWorld.Attribution")
    top = delivery(link, init, runtime, token_init, token_runtime, origin, net_permille=net_permille)
    (folder / "PoolLink.lean").write_text(top)
    (folder / "lakefile.toml").write_text(
        f'name = "linked"\ndefaultTargets = ["{PACKAGE}"]\n\n[[lean_lib]]\nname = "{PACKAGE}"\n'
        f'\n[[require]]\nname = "formal-evm"\npath = {json.dumps(os.path.relpath(ROOT, folder))}\n')
    (folder / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())
    return built | {PACKAGE}


def read_image(file):
    data = file.read_bytes()
    if not re.fullmatch(rb"0x(?:[a-f0-9]{2}){1,49152}\n", data):
        raise ValueError(f"expected canonical hex in {file}")
    return bytes.fromhex(data[2:].decode("ascii"))


def run(folder, *args):
    env = dict(os.environ)
    env.setdefault("LEAN_NUM_THREADS", "4")
    if "leanchecker" in args:
        env["LEAN_NUM_THREADS"] = "2"
    proc = subprocess.run(["lake", *args], cwd=folder, text=True, capture_output=True, env=env)
    if proc.returncode:
        raise SystemExit(proc.stdout + proc.stderr)
    return proc.stdout


@dataclass(frozen=True)
class Origin:
    sender: int
    nonce: int

    def link(self, profile="Liquidity"):
        if not (10 < self.sender < 2**160 and 0 <= self.nonce <= 2**64 - 4):
            raise ValueError("expected an ordinary sender and room for three consecutive CREATEs")
        run(ROOT, "build", "FormalEVM.EVM.CreateAddress")
        addresses = run(ROOT, "env", "lean", "--run", "scripts/ComputeCreate.lean",
                        str(self.sender), str(self.nonce))
        a, b, pool = map(int, addresses.splitlines())
        if self.sender in (a, b, pool):
            raise ValueError("a created address equals its sender")
        return (f"link {profile} nonzero outsideCancunPrecompiles {{\n  pool   := 0x{pool:040x},\n"
                f"  assetA := 0x{a:040x},\n  assetB := 0x{b:040x}\n}}\n")


def arguments(parser):
    parser.add_argument("source", nargs="?", type=Path, help="a closed link declaration")
    parser.add_argument("--profile", choices=("Liquidity", "V1"), help="default Liquidity or infer from source")
    parser.add_argument("--output", type=Path, default=WORK / PACKAGE)
    parser.add_argument("--sender", type=lambda s: int(s, 0), help="derive CREATE addresses A, B, pool")
    parser.add_argument("--nonce", type=lambda s: int(s, 0), help="first nonce, default 0")
    return parser.parse_args()


def request(args):
    source = args.source.read_bytes().decode("ascii") if args.source else None
    link = Link.parse(source) if source else None
    if args.source and not source:
        raise ValueError("empty link")
    if link and args.profile and link.profile != args.profile:
        raise ValueError("requested profile and source disagree")
    if args.sender is None:
        if source is None or args.nonce is not None:
            raise ValueError("provide a link declaration or --sender [--nonce N]")
        return source, None
    origin = Origin(args.sender, args.nonce or 0)
    created = origin.link(link.profile if link else args.profile or "Liquidity")
    if link and link != Link.parse(created):
        raise ValueError("declared addresses differ from the three requested CREATE addresses")
    return source or created, origin


def proof(folder, source, images, origin=None, *, net_permille=None):
    """Reconstruct proof sources from the requested link and candidate bytes."""
    link = Link.parse(source)
    if [len(images[k]) for k in link.images[2:]] != [806, 709]:
        raise ValueError("expected a 709-byte fixed supply token with 806-byte init")
    modules = project(folder, source, *(images[k] for k in link.images), origin=origin, net_permille=net_permille)
    (folder / "link.fem").write_bytes(source.encode("ascii"))
    for name in link.images:
        (folder / (name + ".hex")).write_text("0x" + images[name].hex() + "\n")
    return link, modules


def audit(folder, source, images, link, modules, origin=None, *, extra_roots=()):
    print(f"Building {len(modules)} specialized {link.profile} modules", flush=True)
    run(folder, "build")
    out = run(folder, "env", "lean", "--trust=0", PACKAGE + ".lean")
    axioms = dict(re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", out, re.M))
    axioms.update({root: "" for root in re.findall(r"^'([^']+)' does not depend on any axioms$", out, re.M)})
    if set(axioms) != set(roots(link, origin)) | set(extra_roots):
        raise ValueError("incomplete theorem audit\n" + out)
    for root, ax in axioms.items():
        if ax and set(ax.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"unapproved axioms at {root}: {ax}")
    print(f"Audited {len(axioms)} theorem roots, replaying {PACKAGE}", flush=True)
    replay = run(folder, "env", "leanchecker", "-v", PACKAGE)
    seen = re.findall(r"^replaying (\S+)$", replay, re.M)
    if sorted(seen) != sorted(modules):
        raise ValueError("incomplete kernel replay")
    for contract, prefix in ((link.prefix, "POOLABI"), ("token", "TOKENABI")):
        [abi] = re.findall(rf"^{prefix} (.*)$", out, re.M)
        (folder / (contract + ".abi.json")).write_text(json.dumps(json.loads(abi), indent=2) + "\n")
    _, _, deploy = gas(images[link.images[0]], images[link.images[1]])
    manifest = {
        "addresses": {key: f"0x{n:040x}" for key, n in
                      (("pool", link.pool), ("assetA", link.a), ("assetB", link.b))},
        "pool_deploy_gas_empty_access_list": deploy,
        "modules": sorted(modules), "toolchain": (folder / "lean-toolchain").read_text().strip(),
        "axioms": {k: ax.split(", ") if ax else [] for k, ax in axioms.items()},
        "sha256": {"link.fem": hashlib.sha256(source.encode("ascii")).hexdigest(),
                   **{k: hashlib.sha256(images[k]).hexdigest() for k in link.images}},
    }
    if origin is not None:
        manifest["create"] = {"sender": f"0x{origin.sender:040x}", "nonce": origin.nonce,
                              "order": ["assetA", "assetB", "pool"]}
    (folder / "manifest.json").write_text(json.dumps(manifest, sort_keys=True, indent=2) + "\n")
    print(f"Verified {len(modules)} modules, deployment {deploy} gas", flush=True)
