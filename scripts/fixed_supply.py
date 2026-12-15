"""Generate and recheck a fixed-supply ERC20 instance, including exact init and runtime bytes."""
import argparse
from dataclasses import dataclass, replace
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

if __package__:
    from . import lake_build
else:
    import lake_build

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / ".work"
SUPPLY = 10**24


@dataclass(frozen=True)
class Parameters:
    contract: str
    name: str
    symbol: str
    decimals: int
    supply: int


@lru_cache(maxsize=16)
def parse(source):
    # Short declarations are also used by the fast, standalone image checks.
    # Both forms need a kernel witness for their exact bytes in the package.
    if len(source.encode("utf-8")) > 4096 or not source.isascii():
        raise ValueError("Expected an ASCII token contract of at most 4096 bytes")
    if re.match(r"\s*contract\s+[A-Z][A-Za-z0-9_]*\s+implements\s+TokenABI\s*\{", source):
        lake_build.build("FormalEVM.DSL.TokenSource", stdout=subprocess.DEVNULL)
        proc = lake_build.run(ROOT, "env", "lean", "--trust=0", "--run", "scripts/TokenProfile.lean",
                              input=source.encode("ascii"), capture_output=True)
        if proc.returncode:
            raise ValueError((proc.stderr + proc.stdout).decode("utf-8", "replace").strip())
        p = Parameters(**json.loads(proc.stdout))
        # Keep the proof namespace under the caller's original header.
        if not re.match(r"\s*contract\s+" + re.escape(p.contract) + r"\s+implements", source):
            raise ValueError("Mismatched token name")
        return allowed(p)
    match = re.fullmatch(r'''\s*contract\s+([A-Z][a-zA-Z0-9_]*)\s+is\s+FixedToken\s*\{
        \s*name\s*=\s*"([A-Za-z0-9 ._-]{1,12})"
        \s*symbol\s*=\s*"([A-Za-z0-9]{1,3})"
        \s*decimals\s*=\s*([0-9]{1,3})
        \s*supply\s*=\s*([0-9]{1,25})(?:\s*\^\s*([0-9]{1,2}))?
        \s*\}\s*''', source, re.X)
    if not match:
        raise ValueError("Expected FixedToken declaration as in examples/tokens/StableB.fem")
    key, name, symbol, places, base, exponent = match.groups()
    supply = int(base) ** int(exponent or "1")
    if not 0 < supply < 2**80 or int(places) >= 256:
        raise ValueError("Fixed layout needs 0 < supply < 2^80 and decimals < 256")
    return allowed(Parameters(key, name, symbol, int(places), supply))


def allowed(p):
    if (not re.fullmatch(r"[A-Z][A-Za-z0-9_]*", p.contract)
            or not re.fullmatch(r"[A-Za-z0-9 ._-]{1,12}", p.name)
            or not re.fullmatch(r"[A-Za-z0-9]{1,3}", p.symbol)
            or type(p.decimals) is not int or not 0 <= p.decimals < 256
            or type(p.supply) is not int or not 0 < p.supply < 2**80):
        raise ValueError("Unsupported token parameters")
    if p.contract in {"Token", "TokenABI", "EVM", "DSL", "World", "Stable", "V1", "Vault"}:
        raise ValueError(f"{p.contract} is reserved by the proof library")
    return p


def replace_push(image, pc, width, previous, value):
    """Fixed-width immediates make all jumps and path derivations reusable."""
    start = pc + 1
    if image[pc] != 0x5f + width or int.from_bytes(image[start:start+width], "big") != previous:
        raise ValueError(f"unexpected template at PC {pc}")
    image[start:start+width] = value.to_bytes(width, "big")


def compile_images(p):
    if str(ROOT / "backend") not in sys.path:
        sys.path.insert(0, str(ROOT / "backend"))
    from generate import constructor, runtime
    original, meta = runtime()
    code = bytearray(original)
    at = meta["labels"]
    replace_push(code, at["decimals.body"], 1, 18, p.decimals)
    replace_push(code, at["totalSupply.body"], 10, SUPPLY, p.supply)
    for method, old, text in (("symbol", "FMT", p.symbol), ("name", "Formal Token", p.name)):
        def packed(s):
            return int.from_bytes(bytes([len(s)]) + s.encode("ascii"), "big")
        pc, width = at[method + ".body"] + 4, len(old) + 1
        replace_push(code, pc, width, packed(old), packed(text))
        replace_push(code, pc + width + 1, 1, 32 + len(old), 32 + len(text))
    init = bytearray(constructor(bytes(code))[0])
    replace_push(init, 9, 10, SUPPLY, p.supply)
    return bytes(init), bytes(code)


def declaration(source, p):
    return f"""import FormalEVM.DSL.TokenSource

namespace FormalEVM.DSL.Examples

set_option maxRecDepth 64000
set_option maxHeartbeats 24000000

def {p.contract}.sourceBytes : List Nat := {list(source.encode("utf-8"))}
def {p.contract} := TokenSource.model
  ⟨"{p.contract}", {json.dumps(p.name)}, {json.dumps(p.symbol)}, {p.decimals}, {p.supply}⟩
theorem {p.contract}.translated :
    TokenSource.Translation {p.contract}.sourceBytes {p.contract} := ⟨by decide +kernel⟩
theorem {p.contract}.checked : {p.contract}.implementsABI TokenABI = true := by decide +kernel

end FormalEVM.DSL.Examples
"""


def image(p, init, code):
    return f"""import FormalEVM.EVM.Bytes

namespace FormalEVM.{p.contract}

def code : EVM.Bytes := {list(code)}
def init : EVM.Bytes := {list(init[:-len(code)])} ++ code

end FormalEVM.{p.contract}
"""


def prices(s, init):
    base = 53000 + 2 * ((len(init) + 31) // 32) + sum(4 if b == 0 else 16 for b in init)
    return re.sub(r'\b(?:65792|65812|65846|229613|231713)\b', lambda m: str(base + int(m[0]) - 65792), s)


DSL = "FormalEVM.DSL.Examples."
VM = "FormalEVM.Token."


def specialized(module):
    return module.startswith(VM) or module.startswith(DSL) and module != DSL + "Interfaces"


def library(folder, source, stable=False, *, alias=None, candidate=None):
    request = parse(source)
    p = replace(request, contract=alias) if alias else request
    if stable and (p.decimals != 6 or p.supply != SUPPLY):
        raise ValueError("The Stable pool specialization requires decimals=6 and supply=10^24")
    init, code = compile_images(p) if candidate is None else candidate
    package = "Fixed" + p.contract
    built = set()

    def emit(module):
        if not specialized(module):
            return module
        part = "Spec" if module.startswith(DSL) else "VM"
        output = package + "." + part + "." + module.split(".")[-1]
        if output in built:
            return output
        built.add(output)
        original = (ROOT / (module.replace(".", "/") + ".lean")).read_text()
        if module == DSL + "Token":
            text = declaration(source, p)
            if alias:
                text = text.replace(f'⟨"{alias}", ', f'⟨"{request.contract}", ')
        elif module == VM + "Image":
            text = image(p, init, code)
        else:
            def adapt(line):
                if line.startswith("import "):
                    return "import " + emit(line.split()[1])
                line = re.sub(r'\bToken\b', p.contract, line)
                line = line.replace("10^24", str(p.supply))
                line = line.replace('.decimals => 18', f'.decimals => {p.decimals}')
                line = line.replace('.decimals => .inr 18', f'.decimals => .inr {p.decimals}')
                line = line.replace('"FMT"', json.dumps(p.symbol))
                return line.replace(f'"Formal {p.contract}"', json.dumps(p.name))
            text = "\n".join(map(adapt, original.split("\n")))
            if module == VM + "Deployment":
                text = prices(text, init)
        path = folder / (output.replace(".", "/") + ".lean")
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_text(text)
        return output

    if alias:
        emit(VM + "Certified")
        emit(VM + "Deployment")
    else:
        entry = emit(VM + "ExternalBool")
    key = f"FormalEVM.{p.contract}"
    roots = [key + "." + suffix for suffix in (
        "certified", "Creation.deployment", "Creation.ready", "lifetime",
        "External.certificate", "External.Summary.boolean",
    )]
    bridge = (ROOT / "scripts/FixedProfile.lean.in").read_text()
    if alias:
        bridge = bridge.replace("import FixedStableB.VM.ExternalBool\nimport FormalEVM.Token.Issue",
                                "import FixedStableB.VM.Certified\nimport FixedStableB.VM.Deployment")
    if p.supply == SUPPLY and not alias:
        roots.extend([key + ".profile", key + ".issued"])
    else:
        # The Stable/V1 state-history adapters require the existing issuance.
        bridge = bridge.split("/-- Only writes")[0] + "end FormalEVM.StableB\n"
    (folder / package / "Bridge.lean").write_text(bridge.replace("StableB", p.contract))
    entry = package + ".Bridge"
    built.add(entry)
    roots.append(key + ".conforms")
    if alias:
        return package
    if stable:
        pool = (ROOT / "scripts/FixedPool.lean.in").read_text().replace("StableB", p.contract)
        (folder / package / "Pool.lean").write_text(pool)
        entry = package + ".Pool"
        built.add(entry)
        roots.extend(["FormalEVM.Stable.Creation." + r + p.contract for r in ("units", "checked")])
    # Re-elaborate the independent request and bind it to the two images
    # emitted on disk, using a generator-independent statement for both.
    for kind, raw in (("creation", init), ("runtime", code)):
        (folder / (kind + ".hex")).write_text("0x" + raw.hex() + "\n")
    top = f"import {entry}\nimport FormalEVM.DSL.Json\n\n" + delivery(folder, source, p.contract)
    roots.append(f"FormalEVM.Request.{p.contract}.delivered")
    top += "".join(f"#print axioms {r}\n" for r in roots)
    (folder / (package + ".lean")).write_text(top)
    (folder / "lakefile.toml").write_text(f'name = "fixed-{p.contract}"\ndefaultTargets = ["{package}"]\n\n[[lean_lib]]\nname = "{package}"\n')
    with (folder / "lakefile.toml").open("a") as stream:
        stream.write(f'\n[[require]]\nname = "formal-evm"\npath = {json.dumps(os.path.relpath(ROOT, folder))}\n')
    (folder / "lean-toolchain").write_text((ROOT / "lean-toolchain").read_text())
    return package, built | {package}, roots


def hexcode(folder, kind):
    return bytes.fromhex((folder / (kind + ".hex")).read_text().strip().removeprefix("0x"))


def delivery(folder, source, name):
    # Regenerate the statement from public inputs. No Lean source is interpolated.
    import verify_fixed
    return (verify_fixed.expected(source, name, imports=False)
            + verify_fixed.binding(name, hexcode(folder, "creation"), hexcode(folder, "runtime"),
                                   audit=False))


def run(folder, *args):
    env = {**os.environ, "LEAN_NUM_THREADS": "2"} if "leanchecker" in args else None
    proc = lake_build.run(folder, *args, dependency=ROOT, text=True, capture_output=True, env=env)
    if proc.returncode:
        raise SystemExit(proc.stdout + proc.stderr)
    return proc.stdout


def checked(folder, source, stable=False):
    p = parse(source)
    package, modules, roots = library(folder, source, stable)
    print(f"Building {package}, {len(modules)} generated Lean modules", flush=True)
    run(folder, "build")
    out = run(folder, "env", "lean", "--trust=0", package + ".lean")
    dependencies = dict(re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", out, re.M))
    dependencies.update({r: "" for r in re.findall(
        r"^'([^']+)' does not depend on any axioms$", out, re.M)})
    if dependencies.keys() != set(roots):
        raise ValueError("Missing axiom audit\n" + out)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for root, axioms in dependencies.items():
        if axioms and set(axioms.split(", ")) - allowed:
            raise ValueError(f"Unexpected axioms at {root}: {axioms}")
    print(f"Audited {len(roots)} theorem roots, replaying {package}", flush=True)
    replay = run(folder, "env", "leanchecker", "-v", package)
    seen = re.findall(r"^replaying (\S+)$", replay, re.M)
    if sorted(seen) != sorted(modules):
        raise ValueError(f"Wrong replay coverage: {seen}")
    [abi_text] = re.findall(r"^ABI (.*)$", out, re.M)
    abi = json.loads(abi_text)
    (folder / "abi.json").write_text(json.dumps(abi, indent=2) + "\n")
    manifest = {
        "parameters": {**vars(p), "supply": str(p.supply)},
        "modules": sorted(modules), "toolchain": (folder / "lean-toolchain").read_text().strip(),
        "axioms": {key: deps.split(", ") if deps else [] for key, deps in dependencies.items()},
        "sha256": {"source": hashlib.sha256(source.encode()).hexdigest(),
                   **{k: hashlib.sha256(hexcode(folder, k)).hexdigest() for k in ("creation", "runtime")}},
    }
    (folder / "manifest.json").write_text(json.dumps(manifest, sort_keys=True, indent=2) + "\n")
    return package


def files(folder):
    return {f.relative_to(folder): f.read_bytes() for f in folder.rglob("*")
            if f.is_file() and ".lake" not in f.relative_to(folder).parts
            and f.name != "lake-manifest.json"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--output", type=Path, help="package directory (default .work/Fixed<name>)")
    parser.add_argument("--stable", action="store_true", help="prove the Stable 18/6/6 deployment and all histories")
    parser.add_argument("--check", action="store_true", help="rebuild and compare to existing package")
    args = parser.parse_args()
    source = args.source.read_bytes().decode("utf-8")
    target = (args.output or WORK / ("Fixed" + parse(source).contract)).absolute()
    target.parent.mkdir(parents=True, exist_ok=True)
    if args.check and not target.is_dir():
        raise SystemExit(f"No package at {target}")
    with TemporaryDirectory(dir=target.parent) as tmp:
        folder = Path(tmp)
        package = checked(folder, source, args.stable)
        if target.exists():
            left, right = files(target), files(folder)
            if left != right:
                changed = [str(f) for f in left.keys() | right.keys() if left.get(f) != right.get(f)]
                raise SystemExit(f"Package mismatch in {sorted(changed)}. Use a fresh --output directory.")
        else:
            shutil.copytree(folder, target, ignore=shutil.ignore_patterns(".lake", "lake-manifest.json"))
    print(f"Verified {package} at {target}")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error)) from error
