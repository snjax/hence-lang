"""Build or verify a deployment bundle for the two certified Quota schedules."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

import upgrade

ROOT = Path(__file__).resolve().parents[1]
MODULE = "FormalEVM.Upgrade.Template"
ROLES = ("first", "second", "proxy")
PROOFS = ("addresses", "certificate", "imageMatch", "deployment", "functions", "phases", "storage")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def checked(*args):
    proc = subprocess.run(args, cwd=ROOT, text=True, capture_output=True)
    if proc.returncode:
        raise ValueError(proc.stdout + proc.stderr)
    return proc.stdout


def address(text):
    if not re.fullmatch(r"0x[0-9a-fA-F]{1,40}|[0-9]{1,49}", text):
        raise argparse.ArgumentTypeError("Expected an address as decimal digits or 0x-prefixed hex")
    n = int(text, 16 if text.startswith("0x") else 10)
    if not 10 < n < 2**160:
        raise argparse.ArgumentTypeError("Expected a nonzero, non-precompile address below 2^160")
    return n


def arguments(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["build", "verify"])
    parser.add_argument("--policy", required=True, choices=["spending", "reporting"],
                        help="spending selects V1→V2, reporting selects V1→V2→V3")
    for name in ("creator", "proxy", "first", "second"):
        parser.add_argument(f"--{name}", type=address, required=True)
    parser.add_argument("--out", type=Path, required=True, help="bundle directory")
    args = parser.parse_args(argv)
    if len({args.creator, args.proxy, args.first, args.second}) != 4:
        parser.error("Creator, proxy and both implementation addresses must be distinct")
    return args


def fields(values):
    return values.split(",") if values else []


def emit(args):
    """Obtain computational projections of the Lean template without trusting the emitter."""
    checked("lake", "build", MODULE)
    upgrade.check()
    result = checked("lake", "env", "lean", "--trust=0", "--run", "scripts/EmitQuota.lean", args.policy,
                     *map(str, [args.creator, args.proxy, args.first, args.second]))
    images, functions, phases, storage = [], [], [], []
    for line in result.splitlines():
        match line.split("\t"):
            case ["image", addr, init, runtime, gas]:
                images.append((int(addr), bytes.fromhex(init), bytes.fromhex(runtime), int(gas)))
            case ["function", name, inputs, outputs, mode, selector]:
                inputs, outputs = fields(inputs), fields(outputs)
                if not all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", word)
                           for word in [name, mode, *inputs, *outputs]):
                    raise ValueError("Unexpected ABI identifier")
                functions.append((name, inputs, outputs, mode, int(selector)))
            case ["phase", *values]:
                phases.append(list(map(int, values)))
            case ["storage", *values] if not storage:
                storage = list(map(int, values))
            case _:
                raise ValueError("Unexpected Lean emitter output")
    if [im[0] for im in images] != [args.first, args.second, args.proxy] or len(storage) != 7:
        raise ValueError("Incomplete or inconsistent deployment")
    second = "quota3" if args.policy == "reporting" else "quota2"
    for (_, init, runtime, _), profile in zip(images[:2], ("quota", second), strict=True):
        for kind, data in [("init", init), ("runtime", runtime)]:
            if bytes.fromhex((upgrade.HERE / f"{profile}.{kind}.hex").read_text()) != data:
                raise ValueError(f"{profile} {kind} differs from the assembler")
    proxy = checked(sys.executable, upgrade.HERE / "build.py", "--link",
                    str(args.first), str(args.second))
    if bytes.fromhex(proxy) != images[2][1]:
        raise ValueError("Linked proxy differs from the assembler")
    return images, functions, phases, storage


def certificate(args, images, functions, phases, storage):
    """Only validated fields and integers from the template enter the generated Lean file."""
    addresses = [args.creator, args.proxy, args.first, args.second]
    blobs = ",\n  ".join(f"⟨{addr}, {list(init)}, {list(runtime)}, {gas}⟩"
                         for addr, init, runtime, gas in images)
    signatures = ",\n  ".join(
        f'⟨"{name}", {json.dumps(ins)}, {json.dumps(outs)}, "{mode}", {sig}⟩'
        for name, ins, outs, mode, sig in functions)
    slots = [str(n) for n in storage[:5]] + [f"some {n}" if n else "none" for n in storage[5:]]
    roots = "\n".join(f"#print axioms QuotaPackage.{name}" for name in PROOFS)
    return f"""import {MODULE}

open {MODULE}
namespace QuotaPackage
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def plan : Plan := ⟨.{args.policy}, {args.creator}, {args.proxy}, ⟨{args.first}, {args.second}⟩⟩

theorem addresses :
    [plan.creator.val, plan.proxy.val, plan.impl.first.val, plan.impl.second.val] =
    {addresses} := by decide +kernel

theorem certificate : Certificate plan := certified (by decide +kernel)

def images : List Artifact := [
  {blobs}]

theorem imageMatch : plan.images = images := by decide +kernel

theorem deployment (l) : install plan.creator l images = plan.launch l := by
  rw [← imageMatch]
  exact certificate.deployment l

theorem functions : plan.schedule.entries.map describe = [
  {signatures}] := by decide +kernel

theorem phases : plan.schedule.phases.map (fun rs => rs.map (·.id)) =
    {phases} := by decide +kernel

theorem storage : plan.schedule.storage = ⟨{", ".join(slots)}⟩ := by decide +kernel

end QuotaPackage

{roots}
"""


def audit(report):
    for name in PROOFS:
        pattern = (rf"^'QuotaPackage\.{name}' "
                   r"(?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$")
        found = re.findall(pattern, report, re.MULTILINE)
        if len(found) != 1 or set(found[0].split(", ")) - ALLOWED - {""}:
            raise ValueError(f"Missing or untrusted axioms for QuotaPackage.{name}")


def check_proof(source):
    with TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        path = Path(tmp) / "Certificate.lean"
        path.write_bytes(source.encode())
        audit(checked("lake", "env", "lean", "--trust=0", path))


def encode(obj):
    return (json.dumps(obj, sort_keys=True, indent=2) + "\n").encode()


def render(args, data):
    images, functions, phases, storage = data
    source = certificate(args, *data)
    check_proof(source)
    files = {"Certificate.lean": source.encode()}
    manifest = {
        "template": MODULE,
        "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "creator": f"0x{args.creator:040x}",
        "policy": args.policy,
        "deployments": [],
        "phases": [],
        "selectors": {},
    }
    for role, (addr, init, runtime, gas) in zip(ROLES, images, strict=True):
        files[f"{role}.init.hex"] = (init.hex() + "\n").encode()
        files[f"{role}.runtime.hex"] = (runtime.hex() + "\n").encode()
        manifest["deployments"].append(dict(role=role, destination=f"0x{addr:040x}", gas=gas))
    abi = {}
    for name, ins, outs, mode, selector in functions:
        abi[selector] = dict(type="function", name=name, stateMutability=mode,
                             inputs=[dict(name="", type=t) for t in ins],
                             outputs=[dict(name="", type=t) for t in outs])
        manifest["selectors"][f"{name}({','.join(ins)})"] = f"0x{selector:08x}"
    files["abi.json"] = encode(list(abi.values()))
    for version, ids in enumerate(phases, 1):
        path = f"v{version}.abi.json"
        files[path] = encode([abi[s] for s in ids])
        manifest["phases"].append(dict(version=version, abi=path))
    route, admin, grant, debit, stride, marker, scale = storage
    files["storage.json"] = encode({
        "routeSlot": route, "adminSlot": admin,
        "grantBase": grant, "debitBase": debit, "accountStride": stride,
        "v3AdminMarker": str(marker) if marker else None,
        "v3SpentScale": scale or None,
    })
    manifest["sha256"] = {k: sha256(v).hexdigest() for k, v in files.items()}
    files["manifest.json"] = encode(manifest)
    return files


def verify(directory, files):
    """Compare bytes to a fresh build. Never evaluate code from the proposed bundle."""
    if directory.is_symlink() or not directory.is_dir():
        raise ValueError("Expected a bundle directory")
    if {p.name for p in directory.iterdir()} != files.keys():
        raise ValueError("Unexpected or missing artifacts")
    for name, data in files.items():
        path = directory / name
        if (path.is_symlink() or not path.is_file() or path.stat().st_size != len(data)
                or path.read_bytes() != data):
            raise ValueError(f"Artifact mismatch in {name}")


def write_new(directory, files):
    directory.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=directory.parent) as tmp:
        staging = Path(tmp) / "bundle"
        staging.mkdir()
        for name, data in files.items():
            (staging / name).write_bytes(data)
        verify(staging, files)
        if directory.exists() or directory.is_symlink():
            raise ValueError("Refusing to overwrite an existing path")
        staging.rename(directory)


def main():
    args = arguments()
    if args.action == "build" and (args.out.exists() or args.out.is_symlink()):
        raise ValueError("Refusing to overwrite an existing path")
    files = render(args, emit(args))
    if args.action == "build":
        write_new(args.out, files)
    else:
        verify(args.out, files)
    print(f"{args.action} OK, {args.policy}, {len(files)} files, "
          f"manifest SHA256 {sha256(files['manifest.json']).hexdigest()}")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        raise SystemExit(str(exc))
