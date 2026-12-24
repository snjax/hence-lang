"""Replay linked gas reports in the CLI, optionally on a different compiled lpRate."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from protocol_package import ROOT
from test_three_pool_rebuild import images
from verify_three_pool import APPROVED, RATE, peer_image

LINKED = ("--engine", "three-pool-linked", "--trust", "native")


def hence(work, *args, reject=None):
    p = subprocess.run([sys.executable, "-B", ROOT / "scripts/hence_alpha.py", *args],
                       cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if reject is not None:
        assert p.returncode and reject in p.stdout and '"gas":' not in p.stdout, p.stdout
        return
    assert not p.returncode, p.stdout
    return json.loads(p.stdout.splitlines()[-1])


def check_images(folder, report):
    gas = report["gas"]
    assert report["trust"]["policy"] == "native" and gas["basis"]["entryRule"]
    assert report["sha256"] == {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                                for p in folder.iterdir()}
    for key, name in (("client", "runtime.hex"), ("lp", "curve_lp.runtime.hex"),
                      ("coin", "token.runtime.hex")):
        code = peer_image(folder / name)
        assert gas["images"][key] == {"sha256": hashlib.sha256(code).hexdigest(), "bytes": len(code)}
    abi = json.loads((folder / "abi.json").read_bytes())
    signatures = [e["name"] + "(" + ",".join(a["type"] for a in e["inputs"]) + ")"
                  for e in abi if e["type"] == "function"]
    assert signatures and [h["signature"] for h in gas["methods"]] == signatures
    assert all(h["status"] == "conditional" and h["frame"] > 0 for h in gas["methods"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--specialize", action="store_true", help="compile the historical lpRate variant")
    opts = parser.parse_args()
    stock = APPROVED / RATE
    changed = ROOT / "examples/historical" / RATE
    source, other = (changed, stock) if opts.specialize else (stock, changed)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        folder = work / "delivery"
        hence(work, "build", source, folder, "--engine", "three-pool", "--gas",
            reject="--gas requires --engine three-pool-linked")
        hence(work, "build", source, folder, *LINKED[:2], "--gas", reject="requires --trust native")
        assert not folder.exists()
        built = hence(work, "build", source, folder, *LINKED, "--gas")
        check_images(folder, built)
        assert (folder / RATE).read_bytes() == source.read_bytes()
        assert (peer_image(folder / "runtime.hex") != images(ROOT)["runtime.hex"]) == opts.specialize
        assert built == hence(work, "verify", source, folder, *LINKED, "--gas")
        print("Bound the gas report to the linked package and ABI on build and verify", flush=True)
        hence(work, "verify", other, folder, *LINKED, "--gas", reject="Packaged DSL differs")
        # Keep a well-formed image so the replay itself has to reject it.
        path = folder / "runtime.hex"
        code = bytearray(peer_image(path))
        code[-1] ^= 1
        path.write_text("0x" + code.hex() + "\n")
        hence(work, "verify", source, folder, *LINKED, "--gas", reject="hence:" if opts.specialize else "native_decide")
        print("Rejected a different source and an altered client before reporting gas")


if __name__ == "__main__":
    main()
