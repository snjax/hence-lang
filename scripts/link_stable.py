"""Prove a six-route Stable deployment with three fixed ERC20 instances."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
from tempfile import TemporaryDirectory

import pool_workspace as ws
from link_proof import Origin, read_image, run
from stable_proof import Binding, ROOT, prices, project, roots
from verify_link import compare, files

ORDER = ("coinA", "coinB", "coinC", "pool")
IMAGES = tuple(f"{name}.{kind}" for name in ("stable", "token", "six") for kind in ("creation", "runtime"))
GENERATED = {Path(f"{name}.abi.json") for name in ("stable", "token", "six")} | {Path("manifest.json")}


def locate(origin):
    if not (10 < origin.sender < 2**160 and 0 <= origin.nonce <= 2**64 - 5):
        raise ValueError("expected an ordinary sender with four available nonces")
    run(ROOT, "build", "Hence.EVM.CreateAddress")
    values = run(ROOT, "env", "lean", "--run", "scripts/ComputeCreate.lean",
                 str(origin.sender), str(origin.nonce), "4")
    a, b, c, pool = map(int, values.splitlines())
    if origin.sender in (a, b, c, pool):
        raise ValueError("sender collision")
    return Binding(pool, a, b, c)


def assemble(link, *, weights=None):
    import sys
    if str(ROOT / "backend") not in sys.path:
        sys.path.insert(0, str(ROOT / "backend"))
    import fixed_supply as fixed
    from stable import artifacts
    stable = artifacts(assets=link.coins, pool=link.pool, getters=link.getters, weights=weights, **vars(link.pricing))
    six = fixed.compile_images(fixed.parse((ROOT / "examples/tokens/StableB.hence").read_bytes().decode("utf-8")))
    images = {}
    for i, kind in enumerate(("creation", "runtime")):
        images["stable." + kind] = bytes.fromhex(stable["stable." + kind + ".hex"].strip()[2:])
        images["token." + kind] = read_image(ROOT / "backend" / f"token.{kind}.hex")
        images["six." + kind] = bytes(six[i])
    return images


def write(folder, link, images, origin, *, supplied=None):
    if set(images) != set(IMAGES):
        raise ValueError("missing or unexpected image")
    for prefix in ("token", "six"):
        if tuple(len(images[f"{prefix}.{k}"]) for k in ("creation", "runtime")) != (806, 709):
            raise ValueError("unexpected token size")
    # Reconstruct pre-scan packages with the former generator. Both formats
    # require an exact match of every local file before any Lean invocation.
    calc = Path("StableLink/Stable/CalcPaths.lean")
    scan = supplied is None or b"import Hence.IR.Scan\n" in supplied.get(calc, b"")
    modules = project(folder, link, images["stable.creation"], images["stable.runtime"],
                      origin, images, scan=scan)
    for kind in ("creation", "runtime"):
        provided = folder / (kind + ".hex")
        if read_image(provided) != images["six." + kind]:
            raise ValueError("six-decimal token differs from the fixed specification")
        provided.unlink()
    (folder / "link.hence").write_text(link.source + "\n")
    for name, data in images.items():
        (folder / (name + ".hex")).write_text("0x" + data.hex() + "\n")
    return modules


def record(folder, link, images, origin, modules, out, replay, *, extra_roots=()):
    dependencies = dict(re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", out, re.M))
    dependencies.update({root: "" for root in re.findall(r"^'([^']+)' does not depend on any axioms$", out, re.M)})
    if set(dependencies) != set(roots(origin)) | set(extra_roots):
        raise ValueError("incomplete root audit")
    for name, axioms in dependencies.items():
        if axioms and set(axioms.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"unexpected axiom at {name}")
    seen = re.findall(r"^replaying (\S+)$", replay, re.M)
    if sorted(seen) != sorted(modules):
        raise ValueError(f"incomplete replay {len(seen)} of {len(modules)}")
    for name, marker in (("stable","POOLABI"), ("token","TOKENABI"), ("six","SIXABI")):
        [abi] = re.findall(rf"^{marker} (.*)$", out, re.M)
        (folder / (name + ".abi.json")).write_text(json.dumps(json.loads(abi), indent=2) + "\n")
    total = prices(images["stable.creation"], images["stable.runtime"])[2]
    info = dict(
        addresses={key: f"0x{value:040x}" for key, value in zip(ORDER, (*link.coins, link.pool))},
        pool_deploy_gas_empty_access_list=total,
        modules=sorted(modules), toolchain=(folder / "lean-toolchain").read_text().strip(),
        axioms={name: ax.split(", ") if ax else [] for name, ax in dependencies.items()},
        sha256={key: hashlib.sha256(value).hexdigest()
                for key, value in dict(images, **{"link.hence": (link.source + "\n").encode()}).items()})
    if origin is not None:
        info["create"] = dict(sender=f"0x{origin.sender:040x}", nonce=origin.nonce, order=ORDER)
    (folder / "manifest.json").write_text(json.dumps(info, indent=2, sort_keys=True) + "\n")
    print(f"Verified {len(modules)} modules and {len(dependencies)} roots, deployment {total} gas")


def inspect_delivery(folder, theorem_names):
    """Query the same private modules that leanchecker replays, including on a cache hit."""
    queries = [
        "import StableLink",
        "namespace Hence.Stable",
        '#eval IO.println ("POOLABI " ++ (DSL.abiJson DSL.Examples.Stable.abi).compress)',
        '#eval IO.println ("TOKENABI " ++ (DSL.abiJson DSL.Examples.Token.abi).compress)',
        '#eval IO.println ("SIXABI " ++ (DSL.abiJson Request.StableB.abi).compress)',
        "end Hence.Stable",
    ]
    for name in theorem_names:
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", name):
            raise ValueError("invalid local audit target")
        queries.append(f"#print axioms {name}")
    with TemporaryDirectory() as tmp:
        probe = Path(tmp).resolve() / "StableAudit.lean"
        probe.write_text("\n".join(queries) + "\n")
        return run(folder, "env", "lean", "--trust=0", str(probe))


def audit(folder, link, images, origin, modules, *, extra_roots=()):
    print(f"Building {len(modules)} linked Stable modules", flush=True)
    run(folder, "--rehash", "--no-cache", "build")
    out = inspect_delivery(folder, [*roots(origin), *extra_roots])
    print("Replaying StableLink and FixedStableB", flush=True)
    replay = run(folder, "env", "leanchecker", "-v", "StableLink", "FixedStableB")
    record(folder, link, images, origin, modules, out, replay, extra_roots=extra_roots)


def process(origin, target, check):
    ws.separate_package(target)
    link = locate(origin)
    if check and not target.is_dir():
        raise ValueError("missing input package")
    supplied = files(target) if target.exists() else None
    if check and supplied.get(Path("link.hence")) != (link.source + "\n").encode():
        raise ValueError("unexpected address plan")
    images = {name: read_image(target / (name + ".hex")) for name in IMAGES} if check else assemble(link)
    target.parent.mkdir(exist_ok=True, parents=True)
    with TemporaryDirectory(dir=target.parent) as scratch:
        folder = Path(scratch)
        modules = write(folder, link, images, origin, supplied=supplied)
        if supplied is not None:
            compare({k:v for k,v in supplied.items() if k not in GENERATED}, files(folder))
        with ws.stable_build(folder, target, modules):
            audit(folder, link, images, origin, modules)
            if supplied is not None:
                compare(supplied, files(folder))
            else:
                shutil.copytree(folder, target, ignore=shutil.ignore_patterns(".lake", "lake-manifest.json"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sender", required=True, type=lambda s: int(s, 0))
    parser.add_argument("--nonce", type=int, default=0)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--out", type=Path)
    group.add_argument("--check", type=Path)
    args = parser.parse_args()
    try:
        process(Origin(args.sender, args.nonce), args.check or args.out, bool(args.check))
    except (ValueError, OSError) as e:
        raise SystemExit(str(e)) from e


if __name__ == "__main__":
    main()
