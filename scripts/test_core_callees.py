"""What a contract may conclude from the guarantee of a certified callee, and what it may not.

    python3 -B scripts/test_core_callees.py [--jobs N]

Builds families of contracts with scripts/core.py. Every control changes one thing about a callee and has
to be rejected for the stated reason and at the stated place, which is a method, a contract or a part of the text. The engine
has to be compiled before.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import core

SHOPS, OWN = ROOT / "examples/core/external", ROOT / "tests/core/callees"
SOURCES = {p.stem: p for p in (SHOPS / "PriceFeed.hence", SHOPS / "BoundShop.hence", ROOT / "examples/fixed/Token.hence", *OWN.glob("*.hence"))}
# Every contract with all packages that its certificate needs.
NEEDS = {"PriceFeed": [], "Rates": [], "Token": [], "Swap": ["Token"], "BoundShop": ["PriceFeed"], "Desk": ["Rates"], "Relay": ["PriceFeed"],
         "RelayShop": ["Relay", "PriceFeed"], "Bell": [], "BellFee": ["Bell"]}
RELIES = {"Swap": [("Swap", "Token")], "BoundShop": [("BoundShop", "PriceFeed")], "Desk": [("Desk", "Rates")], "Relay": [("Relay", "PriceFeed")],
          "RelayShop": [("Relay", "PriceFeed"), ("RelayShop", "Relay")], "BellFee": [("BellFee", "Bell")]}


def run(action, source, package, callees, *more):
    flags = [x for pair in callees for x in ("--callee", *pair)]
    out = subprocess.run([sys.executable, "-B", ROOT / "scripts/core.py", action, source, package, *flags, *more],
                         cwd=ROOT, capture_output=True, text=True)
    if out.returncode not in (0, 3):
        raise SystemExit(f"core.py {action} {source}: {out.stderr or out.stdout}")
    return json.loads(out.stdout.splitlines()[-1])


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    start = time.time()
    with TemporaryDirectory(prefix="hence-callees-") as tmp, ThreadPoolExecutor(args.jobs) as pool:
        tmp = Path(tmp)
        pair = lambda name: (SOURCES[name], tmp / name)

        def positive(name):
            others = [pair(x) for x in NEEDS[name]]
            report = run("build", *pair(name), others)
            assert report["status"] == "verified", f"{name}: {report}"
            assert [x["contract"] for x in report["callees"]] == NEEDS[name], f"{name}: {report['callees']}"
            assert sorted((x["contract"], x["callee"]) for x in report["deployment"]) == RELIES.get(name, []), report["deployment"]
            assert report["premises"] == [], f"{name} has premises"
            print(f"{name}: verified, {time.time()-start:.0f} s", flush=True)

        # Callees first, since a build reads their packages.
        for wave in ("PriceFeed", "Rates", "Token", "Bell"), ("BoundShop", "Desk", "Relay", "Swap", "BellFee"), ("RelayShop",):
            list(pool.map(positive, wave))

        def altered(name, tag, old, new):
            """A verified package of a callee whose source differs in one place."""
            text = core.joined(SOURCES[name])
            assert text.count(old) == 1, f"{old!r} is not in {name}"
            source, package = tmp / f"{tag}.hence", tmp / tag
            source.write_text(text.replace(old, new))
            report = run("build", source, package, [pair(x) for x in NEEDS[name]])
            assert report["status"] == "verified", f"{tag}: {report}"
            return source, package

        def changed_bytes(name):
            """The callee answers with another word, and all hashes fit."""
            package = tmp / f"{name}-bytes"
            shutil.copytree(tmp / name, package)
            runtime = core.read_image(package / "runtime.hex")
            other = runtime[:-1] + bytes([runtime[-1] ^ 1])
            hints = json.loads((package / "hints.json").read_text())
            for file, image in ("creation", core.read_image(package / "creation.hex").replace(runtime, other)), ("runtime", other):
                (package / f"{file}.hex").write_text(f"0x{image.hex()}\n")
                hints[file].update(size=len(image), sha256=core.digest(image))
            (package / "hints.json").write_text(json.dumps(hints))
            return SOURCES[name], package

        controls = [
            ("the feed may have the price zero", "BoundShop", "condition", "buy(uint256)",
             lambda: [altered("PriceFeed", "zero", "  invariant current > 0\n", "")]),
            ("the feed has only a weaker invariant", "BoundShop", "condition", "buy(uint256)",
             lambda: [altered("PriceFeed", "weak", "invariant current > 0", "invariant current >= 0")]),
            ("the rates have no limit", "Desk", "condition", "pledge(address,uint256)",
             lambda: [altered("Rates", "free", "invariant each c: Coin, c.rate <= par", "invariant each c: Coin, c.rate <= 2 * par")]),
            ("the worth is rounded up", "Desk", "condition", "pledge(address,uint256)",
             lambda: [altered("Rates", "up", "return amount * Coin(token).rate / par", "return 1 + amount * Coin(token).rate / par")]),
            ("the feed lacks the method", "BoundShop", "callee", "PriceFeed has the method price(), which BoundShop calls",
             lambda: [altered("PriceFeed", "renamed", "view price = current", "view cost = current")]),
            ("the feed has another name", "BoundShop", "callee", "BoundShop relies on PriceFeed",
             lambda: [altered("PriceFeed", "stranger", "contract PriceFeed", "contract Stranger")]),
            ("the callee is missing", "BoundShop", "callee", "BoundShop relies on PriceFeed", lambda: []),
            ("the callee of the callee is missing", "RelayShop", "callee", "Relay relies on PriceFeed", lambda: [pair("Relay")]),
            ("the callee is given twice", "BoundShop", "callee", "two packages are named PriceFeed", lambda: [pair("PriceFeed")] * 2),
            ("the package belongs to another source", "BoundShop", "callee", "the package was built from a different source", lambda: [(SOURCES["PriceFeed"], tmp / "Rates")]),
            ("the callee has other bytes", "BoundShop", "callee", "PriceFeed", lambda: [changed_bytes("PriceFeed")]),
        ]

        def control(row):
            what, name, reason, where, callees = row
            report = run("verify", *pair(name), callees(), "--first")
            assert report["status"] == "rejected" and report["reason"] == reason, f"{what}: expected {reason}, got {report}"
            places = [str(x.get(k)) for x in report["open"] for k in ("contract", "method", "goal")]
            assert any(where in x for x in places), f"{what}: expected it in {where}, got {report['open']}"
            print(f"{what}: {reason}, {report['open'][0]['goal'][:90]!r}", flush=True)
        list(pool.map(control, controls))

        # The verified bell calls foreign code. If that may charge a fee, the bound can fail after the call.
        text = SOURCES["BellFee"].read_text()
        assert text.count("during (repay)") == 1
        source = tmp / "BellOpen.hence"
        source.write_text(text.replace("during (repay)", "during (repay, charge)"))
        report = run("build", source, tmp / "BellOpen", [pair("Bell")])
        assert report["status"] == "rejected" and report["reason"] == "condition", f"a write behind a callee: {report}"
        assert {row["method"] for row in report["open"]} == {"loan(address,uint256)"}, report["open"]
        print("a write behind a callee: condition", flush=True)
    print(f"{len(NEEDS)} contracts and {len(controls)+1} controls, {time.time()-start:.0f} s")


if __name__ == "__main__":
    main()
