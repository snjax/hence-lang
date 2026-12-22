"""Replay inline and STATICCALL placements against approved libraries."""
import argparse
from contextlib import contextmanager
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from test_hence import ROOT, run

SENDER = "0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266"
FIRST = "0x5fbdb2315678afecb367f032d93f642f64180aa3"
PRICE = "contract Price { external pure quote(x: UInt, y: UInt) = x / y }\n"
POOL = ROOT / "examples/libraries/PoolMath.hence"


@contextmanager
def change(path, value):
    original = path.read_bytes()
    path.write_bytes(value)
    try:
        yield
    finally:
        path.write_bytes(original)


def flags(work):
    base = ("--engine", "placement", "--method", "ratio", "--at", FIRST)
    for opts, message in [
        (base + ("--sender", SENDER), "exactly one"),
        (base + ("--nonce", "0"), "--nonce requires --sender"),
        (base + ("--trust", "native"), "--trust is incompatible"),
        (base + ("--peer", POOL), "--peer is incompatible"),
        (base + ("--gas",), "--gas requires"),
        (base + ("--qualify",), "--qualify requires"),
        (base + ("--paths", POOL), "--paths require"),
        (base + ("--expected-calls", "0"), "--expected-calls is incompatible"),
        (base[:-1] + ("0x" + "01".zfill(40),), "non-precompile"),
        (("--engine", "library", "--at", FIRST), "--at is incompatible"),
        (("--engine", "library", "--peer-package", "X"), "--peer-package is incompatible"),
        (("--engine", "library", "--trust", "native"), "--trust is incompatible"),
        (("--engine", "auto", "--method", "ratio", "--qualify"), "require --engine placement"),
        (("--engine", "fixed", "--sender", SENDER, "--gas"), "require --engine placement"),
        (("--engine", "static", "--nonce", "0"), "require --engine placement"),
    ]:
        run(work, "build", POOL, "X", *opts, success=False, contains=message)
    if (work / "X").exists():
        raise AssertionError("a rejected CLI policy created a package")
    model = ("--property", "floor-quotient", "ratio")
    for opts, message in [
        (("--property", "missing", "ratio"), "unknown --property"),
        (("--property", "floor-quotient", 'a"'), "unsupported identifier"),
        (model + ("--engine", "fixed"), "requires strict pure library"),
        (model + ("--trust", "native"), "requires strict pure library"),
        (model + ("--capacity", "2"), "requires strict pure library"),
        (model + ("--check",), "--check requires --out"),
        (model + ("--at", FIRST), "require --property and --package"),
        (model + ("--package", "X", "--at", FIRST, "--nonce", "0"), "--nonce requires --sender"),
        (model + ("--package", "X"), "exactly one"),
        (model + ("--nondecreasing", "x"), "not allowed with"),
        (("--constant", "x", "--at", FIRST), "require --property and --package"),
    ]:
        run(work, "prove", POOL, *opts, success=False, contains=message)


def source_property(work, source, out, options):
    method = options[3]
    rule = "between-inputs" if method == "average" else "floor-quotient"
    path = work / f"{method}.lean"
    model = ["prove", source, "--property", rule, method, "--out", path]
    if not path.exists():
        run(work, *model, contains="source model")
    saved = path.read_bytes()
    if b"Claim target.sourceBytes" not in saved or any(
            word in saved for word in (b"Hence.Proof", b"Hence.IR", b"Hence.EVM", b"runtime")):
        raise AssertionError("expected a source-only claim")
    linked = [*model, "--check", "--package", out, *options[4:]]
    run(work, *linked, contains="Transferred the same law")
    if saved != path.read_bytes():
        raise AssertionError("property replay modified the model proof")
    return linked


def property_controls(work, source, out, peer, linked):
    path = work / "quote.lean"
    marker = work / "executed"
    payload = f'#eval IO.FS.writeFile "{marker}" "untrusted"\n'.encode()
    with change(path, path.read_bytes() + payload):
        run(work, *linked, success=False, contains="proof differs")
    if marker.exists():
        raise AssertionError("untrusted property proof was executed")
    with change(source, source.read_bytes() + b"\n"):
        run(work, *linked, success=False, contains="proof differs")
    with change(out / "static-runtime.hex", b"00\n"):
        run(work, *linked, success=False, contains="static-runtime.hex")
    with change(peer / "runtime.hex", b"00\n"):
        run(work, *linked, success=False, contains="Placement and --peer-package differ")
    run(work, "prove", source, "--property", "floor-quotient", "missing",
        success=False, contains="missing pure method")
    failed = work / "failed.lean"
    run(work, "prove", source, "--property", "between-inputs", "quote", "--out", failed,
        success=False, contains="Could not prove between-inputs")
    with change(source, PRICE.replace("x / y", "(x + 1) / y").encode()):
        run(work, "prove", source, "--property", "floor-quotient", "quote", "--out", failed,
            success=False, contains="Could not prove floor-quotient")
    if failed.exists():
        raise AssertionError("a failed proof was published")
    print("Rejected substituted model, source, proof, dependency, bytecode and invalid laws.", flush=True)


def independent_property(work):
    import binary_property

    source = work / "Weighted.hence"
    source.write_text("contract Composite { external pure weighted(a: UInt, b: UInt) = (2 * a + b) / 3 }\n")
    saved = work / "weighted.lean"
    run(work, "prove", source, "--property", "between-inputs", "weighted", "--out", saved,
        contains="source model")
    # Simulate a producer that proves a weaker statement, bypassing file comparison.
    prefix, sep, _ = saved.read_text().partition("theorem certified : ")
    if not sep:
        raise AssertionError("missing source claim")
    weak = prefix + "theorem certified : True := True.intro\nend Hence.ModelCertificate\n"
    with TemporaryDirectory(dir=ROOT / ".work") as folder:
        try:
            binary_property.certify(source.read_text(), "weighted", "between-inputs", weak, Path(folder))
        except SystemExit as error:
            if "type mismatch" not in str(error).lower():
                raise
        else:
            raise AssertionError("accepted a weakened model certificate")
    print("Proved a weighted mean bound without bytecode and rejected a weaker certificate.", flush=True)


def exercise(work, source, method, peer, target):
    options = ["--engine", "placement", "--method", method, *target]
    if peer:
        options += ["--peer-package", peer]
    out = work / (method + ("-create" if "--sender" in target else "-at"))
    message = "Peer package matched" if peer else "Same result"
    run(work, "build", source, out, *options, contains=message)
    if [item["name"] for item in json.loads((out / "abi.json").read_text())] != [method]:
        raise AssertionError("unexpected public host ABI")
    if (out / "plan.json").exists() != ("--sender" in target):
        raise AssertionError("the proof must bind exactly the requested deployment mode")
    if peer:
        for path in peer.iterdir():
            if path.name != "Certificate.lean" and path.read_bytes() != (out / ("library-" + path.name)).read_bytes():
                raise AssertionError(f"changed library file {path.name}")
    run(work, "verify", source, out, *options, contains=message)
    linked = source_property(work, source, out, options)
    if method == "quote" and peer:
        property_controls(work, source, out, peer, linked)
    print(f"Replayed {method} with {target[0]}", flush=True)
    return out, options


def controls(work, source, out, peer, options):
    def reject(message, opts=options):
        run(work, "verify", source, out, *opts, success=False, contains=message)

    reject("Repeat the original --peer-package", options[:-2])
    for name in ("runtime.hex", "creation.hex", "inline-quote.hex", "abi.json"):
        with change(peer / name, b"00\n"):
            reject(name)
    with change(out / "library-runtime.hex", b"00\n"), change(peer / "runtime.hex", b"00\n"):
        reject("no reconstructed strict proof")
    marker = work / "executed"
    payload = f'#eval IO.FS.writeFile "{marker}" "untrusted"\n'.encode()
    with change(peer / "Certificate.lean", payload):
        reject("no reconstructed strict proof")
    with change(out / "Certificate.lean", payload):
        reject("differs from reconstruction")
    if marker.exists():
        raise AssertionError("untrusted proof text was executed")
    for name in ("inline-runtime.hex", "static-runtime.hex", "static-creation.hex", "meter.json"):
        with change(out / name, b"00\n"):
            reject(name)
    reject("differs from reconstruction", [*options[:5], "0x" + "22"*20, *options[6:]])
    reject("No method 'missing'", [*options[:3], "missing", *options[4:]])
    with change(source, PRICE.replace("x / y", "x - y").encode()):
        reject("no reconstructed strict proof")
        other = work / "other"
        run(work, "build", source, other, "--engine", "library", contains="Verified")
        if (peer / "abi.json").read_bytes() != (other / "abi.json").read_bytes():
            raise AssertionError("the alternate library must have the same ABI")
    reject("Placement and --peer-package differ", [*options[:-1], other])
    with change(peer / "abi.json", b"[]\n"), change(out / "library-abi.json", b"[]\n"):
        reject("Independent library ABI differs")
    with change(peer / "abi.json", b"[]\n"):
        run(work, "verify", source, peer, "--engine", "library", success=False, contains="Library ABI differs")
    print("Rejected altered hosts, policy, target, ABI, source, certificate and same-ABI substitution.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wide", action="store_true", help="exercise both deployment modes for each library")
    parser.add_argument("--anvil", action="store_true", help="run the separate reference and gas checks")
    parser.add_argument("--pool", type=Path, help="reuse an approved PoolMath package")
    parser.add_argument("--only", choices=("small", "pool"))
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        flags(work)
        if args.only != "pool":
            source, peer = work / "Price.hence", work / "peer"
            source.write_text(PRICE)
            run(work, "explain", source, "--engine", "placement", contains="Methods  quote")
            run(work, "build", source, peer, "--engine", "library", contains="Verified")
            run(work, "verify", source, peer, "--engine", "library", contains="Verified")
            out, opts = exercise(work, source, "quote", peer, ["--at", FIRST])
            controls(work, source, out, peer, opts)
            independent_property(work)
            if args.wide:
                exercise(work, source, "quote", None, ["--sender", SENDER, "--nonce", "3"])
        if args.only != "small":
            pool = work / "pool"
            if args.pool:
                shutil.copytree(args.pool, pool, symlinks=True)
            else:
                run(work, "build", POOL, pool, "--engine", "library", contains="Verified")
            out, opts = exercise(work, POOL, "ratio", pool, ["--sender", SENDER])
            with change(out / "plan.json", b"{}\n"):
                run(work, "verify", POOL, out, *opts, success=False, contains="plan.json")
            run(work, "verify", POOL, out, *opts, "--nonce", "1", success=False, contains="differs")
            if args.anvil:
                subprocess.run([sys.executable, ROOT / "bench/placement.py", out], cwd=ROOT, check=True)
            if args.wide:
                exercise(work, POOL, "average", None, ["--at", FIRST])


if __name__ == "__main__":
    main()
