"""Replay one economic claim against two different packages through the installed CLI.

After npm run bundle, run python3 -B untrusted/property_pairs.py for the three
pairs in design/legacy-evidence.md, step 4. To reuse a package from the Stable edit matrix, run
python3 -B untrusted/property_pairs.py --only stable --baseline .work/beta-full/baseline/baseline/package
Each profile also accepts --alternate PATH. The verifier replays both private
copies against the same read-only model certificate. It checks an edited model
separately and rejects the original package against the edited specification.
Use --archive and --out to select a tarball and a fresh evidence directory.
"""
import argparse
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import mkdtemp
import time


ROOT = Path(__file__).resolve().parents[1]


@dataclass(frozen=True)
class Case:
    source: str
    claim: tuple
    alternative: tuple
    edit: tuple
    model_marker: str
    linked_markers: tuple
    wrong_source: str
    mixed_image: str
    wrong_runtime: str
    common: tuple = ("--engine", "alpha")
    trust: tuple = ()
    prefix: str = ""


CASES = {
    "supply": Case(
        "examples/fixed/Token.hence", ("--conserves-supply",), ("--guarded",),
        ("if limit(owner, spender) != 2^256 - 1 {\n      limit(owner, spender) -= amount\n    }",
         "limit(owner, spender) -= amount"),
        "Hence.SourceClaim.issuedSupply",
        ("Verified existing supply property proof with strict replay",
         "Verified package using native replay. No extra trusted facts.",
         "StoredSupply verified", "LP.Separate and PairHistory.Covers"),
        "differs from local compilation", "creation.hex differs", "runtime.hex differs",
        trust=("--trust", "native")),
    "vault": Case(
        "examples/auto/ShareLedger.hence", ("--nondecreasing-ratio", "assets", "issued"),
        ("--router", "linear"), ("assets = 17", "assets = 19"),
        "assets/issued cannot decrease",
        ("Verified existing property proof with strict replay",
         "over finite runs and each World receipt with fixed storage and code addresses"),
        "source mismatch", "proof differs from required statement", "proof differs from required statement",
        common=("--engine", "auto")),
    "stable": Case(
        "examples/pools/projects/FullStable.hence", ("--no-round-trip",),
        ("--call-weight", "swapCB=7"), ("fee * 2500", "fee * 2000"),
        "Hence.SourceClaim.noRoundTrip",
        ("Verified existing property proof with strict replay", "Hence.SourceClaim.deployed",
         "aggregate bound on every interval of Exchange receipts under Stable.applicable"),
        "package does not match the exact project source",
        "Stable image does not match linked size or constructor",
        "Stable image does not match linked size or constructor", prefix="stable."),
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def run(cwd, name, *command, markers=(), reject=None):
    log = cwd / (name + ".log")
    print(f"{cwd.name}/{name}", flush=True)
    start = time.monotonic()
    with log.open("x") as out:
        proc = subprocess.run(command, cwd=cwd, stdout=out, stderr=subprocess.STDOUT)
    text = log.read_text()
    expected = markers if reject is None else (reject,)
    require(proc.returncode == (0 if reject is None else 1) and all(m in text for m in expected),
            f"unexpected exit {proc.returncode} or output, expected {expected} in {log}\n{text[-900:]}")
    print(f"  {time.monotonic() - start:.1f}s" + (f", rejected: {reject}" if reject else ""), flush=True)


def image(folder, prefix):
    data = {"abiSha256": sha((folder / (prefix + "abi.json")).read_bytes())}
    for key in ("creation", "runtime"):
        raw = bytes.fromhex((folder / (prefix + key + ".hex")).read_text().strip().removeprefix("0x"))
        require(raw, f"empty {key} in {folder}")
        data[key] = {"bytes": len(raw), "sha256": sha(raw)}
    if prefix == "stable.":
        for name in ("token", "six"):
            data[name] = image(folder, name + ".")
    return data


def pair(packages, prefix):
    images = [image(path, prefix) for path in packages]
    a, b = images
    require(a["abiSha256"] == b["abiSha256"], "different ABIs")
    for key in ("creation", "runtime"):
        require(a[key] != b[key], f"identical {key} bytes")
    if prefix == "stable.":
        for name in ("token", "six"):
            require(a[name] == b[name], f"different linked {name} images")
    return images


def copy_package(src, dest):
    require(src.is_dir() and not src.is_symlink(), f"expected a package directory: {src}")
    require(not any(p.is_symlink() for p in src.rglob("*")), f"symlink in {src}")
    require(not dest.resolve().is_relative_to(src.resolve()), f"nested output in {src}")
    shutil.copytree(src, dest)


def stamp(path):
    require(path.is_file() and not path.is_symlink(), f"missing regular model proof: {path}")
    sidecar = path.with_name(path.name + ".trust.json")
    require(not (sidecar.exists() or sidecar.is_symlink()), f"unexpected trust report for {path}")
    return sha(path.read_bytes()), path.stat().st_mtime_ns


def check_model(path, raw):
    # Catch accidental export of a deployment certificate instead of the DSL claim.
    text = path.read_text()
    imports = re.findall(r"^import (.+)$", text, re.MULTILINE)
    require(imports and all(mod.startswith("Hence.DSL.") for mod in imports), "unexpected model imports")
    literals = re.findall(r"^def (?:raw|source) : List Nat := (\[[0-9, ]*\])$", text, re.MULTILINE)
    require(any(json.loads(lit) == list(raw) for lit in literals), "missing literal source in model")


def check_case(out, cli, name, case, supplied):
    cwd = out / name
    cwd.mkdir()
    source = out / case.source
    raw = (ROOT / case.source).read_bytes()
    require(source.read_bytes() == raw, f"archive has different {case.source}")
    old, new = case.edit
    require(raw.count(old.encode()) == 1, f"stale mutation in {case.source}")
    changed = cwd / "Changed.hence"
    changed.write_bytes(raw.replace(old.encode(), new.encode()))

    def prove(label, src, proof, package=None, *, reject=None):
        args = ["prove", src, "--engine", "alpha", *case.claim, "--out", proof]
        if package is not None:
            args.extend(("--check", "--package", package, *case.trust))
        run(cwd, label, cli, *args, reject=reject,
            markers=(case.model_marker,) if package is None else case.linked_markers)

    model, other = cwd / "Model.lean", cwd / "Changed.lean"
    prove("model", source, model)
    saved = stamp(model)
    check_model(model, raw)
    prove("changed", changed, other)
    check_model(other, changed.read_bytes())
    edited = stamp(other)
    require(edited[0] != saved[0], "same model proof after a semantic edit")
    run(cwd, "stale-model", cli, "prove", changed, "--engine", "alpha", *case.claim, "--out", model, "--check",
        reject="proof differs from the requested")
    require(stamp(model) == saved, "stale model replay rewrote the proof")

    packages = (cwd / "baseline", cwd / "alternate")
    # Stable retains one audited build. Replay each package before the next
    # layout invalidates its Lean modules. Never reuse a verification result.
    images = []
    for path, supplied_path, extra in zip(packages, supplied, ((), case.alternative)):
        if supplied_path is None:
            run(cwd, "build-" + path.name, cli, "build", source, path, *case.common, *case.trust, *extra)
        else:
            copy_package(supplied_path, path)
        images.append(image(path, case.prefix))
        prove("link-" + path.name, source, model, path)
        require(stamp(model) == saved, "model proof changed on replay")
    require(pair(packages, case.prefix) == images, "images changed during replay")
    # The property also holds for the edited model. Its valid proof must not lift
    # through a package built for the original semantics.
    prove("wrong-source", changed, other, packages[0], reject=case.wrong_source)
    require(stamp(other) == edited, "wrong-source replay rewrote the proof")
    # Exercise creation and runtime independently, retaining the original
    # manifest, model and package proof in both copies.
    mixed = cwd / "mixed"
    copy_package(packages[0], mixed)
    creation = case.prefix + "creation.hex"
    shutil.copyfile(packages[1] / creation, mixed / creation)
    prove("mixed-image", source, model, mixed, reject=case.mixed_image)
    bad = cwd / "corrupt"
    copy_package(packages[0], bad)
    runtime = bad / (case.prefix + "runtime.hex")
    text = runtime.read_text()
    pos = len(text.rstrip()) - 1
    runtime.write_text(text[:pos] + format(int(text[pos], 16) ^ 1, "x") + text[pos + 1:])
    prove("wrong-runtime", source, model, bad, reject=case.wrong_runtime)
    require(pair(packages, case.prefix) == images, "images changed during negative checks")
    require(source.read_bytes() == raw and stamp(model) == saved, "source or model changed during replay")
    require(changed.read_bytes() == raw.replace(old.encode(), new.encode()), "edited source changed during replay")
    return dict(source=case.source, sourceSha256=sha(raw), modelSha256=saved[0], claim=case.claim,
                editedSourceSha256=sha(changed.read_bytes()), editedModelSha256=edited[0],
                replay="check",
                packageTrust=case.trust[-1] if case.trust else "strict",
                linkedChecks=case.linked_markers, baseline=images[0], alternate=images[1],
                rejected=dict(staleModel="proof differs from the requested", wrongSource=case.wrong_source,
                              mixedImage=case.mixed_image, wrongRuntime=case.wrong_runtime))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    version = json.loads((ROOT / "package.json").read_text())["version"]
    parser.add_argument("--archive", type=Path, default=ROOT / f"dist/hence-lang-cli-{version}.tgz")
    parser.add_argument("--out", type=Path, help="fresh evidence directory, default .work/property-pairs-*")
    parser.add_argument("--only", choices=CASES)
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--alternate", type=Path)
    args = parser.parse_args()
    supplied = args.baseline, args.alternate
    if any(supplied) and not args.only:
        parser.error("--baseline and --alternate require --only")
    archive = args.archive.resolve(strict=True)
    archive_sha = sha(archive.read_bytes())
    if args.out:
        out = args.out.resolve()
        out.mkdir(parents=True)
    else:
        (ROOT / ".work").mkdir(exist_ok=True)
        out = Path(mkdtemp(prefix="property-pairs-", dir=ROOT / ".work"))
    print(out, flush=True)
    os.environ.setdefault("XDG_CACHE_HOME", str(ROOT / ".work/npm-cli/cache"))
    for key in ("LEAN_NUM_THREADS", "LEAN_WORKERS", "HENCE_REPLAY_THREADS"):
        os.environ.setdefault(key, "2")
    prefix = out / "global"
    run(out, "install", "npm", "install", "--prefix", prefix, "--cache", out / "npm-cache",
        "--global", "--offline", "--ignore-scripts", archive)
    cli = prefix / "bin/hence"
    run(out, "examples", cli, "examples")
    results = {name: check_case(out, cli, name, case, supplied)
               for name, case in CASES.items() if not args.only or name == args.only}
    require(sha(archive.read_bytes()) == archive_sha, "archive changed during replay")
    report = out / "report.json"
    report.write_text(json.dumps(dict(archiveSha256=archive_sha, cases=results), indent=2) + "\n")
    print(report.read_text())
    print(report)


if __name__ == "__main__":
    main()
