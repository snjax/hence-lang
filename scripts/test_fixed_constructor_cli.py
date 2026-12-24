"""Check that the Fixed constructor policy survives a full CLI and certificate replay."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
FIXED = ("--engine", "fixed")
SUFFIX = "--allow-constructor-suffix"


def hence(*args, reject=None):
    p = subprocess.run([sys.executable, "-B", "scripts/hence_alpha.py", *args], cwd=ROOT, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if reject:
        assert p.returncode and reject in p.stdout and '"gas":' not in p.stdout, p.stdout
    else:
        assert not p.returncode, p.stdout
    return p.stdout


def price(action, src, folder, *options, suffix=True):
    result = hence(action, src, folder, *FIXED, "--gas", *options)
    mode = "allow suffix" if suffix else "exact length"
    assert f"{src.stem} constructor arguments: {mode}" in result
    report = json.loads(result.splitlines()[-1])
    assert report.get("allowConstructorSuffix", False) is suffix
    return report["gas"]


def local(tmp):
    source = ROOT / "examples/fixed/Limits.lean"
    exact, relaxed = tmp / "exact", tmp / "suffix"
    hence("build", source, relaxed, "--engine", "accounts", SUFFIX, reject="requires --engine fixed")
    hence("verify", source, exact, *FIXED, SUFFIX, reject="unrecognized arguments")
    gas = price("build", source, exact, suffix=False)
    assert price("verify", source, exact, suffix=False) == gas
    assert price("build", source, relaxed, SUFFIX) == price("verify", source, relaxed) == gas
    for name in ("abi.json", "runtime.hex"):
        assert (relaxed / name).read_bytes() == (exact / name).read_bytes()
    old, new = (bytes.fromhex((folder / "creation.hex").read_text()) for folder in (exact, relaxed))
    assert old[4] == 0x18 and new == old[:4] + b"\x10" + old[5:]
    assert "allowSuffix" not in (exact / "Expected.lean").read_text()
    assert "p.allowSuffix = true" in (relaxed / "Expected.lean").read_text()
    # Both header policies are legitimate. The hint does not authorize using
    # proofs for the other policy, changing the goal, or rewriting the loader.
    for folder, name, contents, reason in [
        (exact, "creation.hex", new.hex() + "\n", "Certificate.lean"),
        (relaxed, "creation.hex", old.hex() + "\n", "Certificate.lean"),
        (relaxed, "creation.hex", new.hex() + "00\n", "creation.hex"),
        *((relaxed, name, (exact / name).read_text(), name)
          for name in ("Certificate.lean", "Expected.lean", "Request.lean")),
    ]:
        target = folder / name
        original = target.read_bytes()
        target.write_text(contents)
        try:
            hence("verify", source, folder, *FIXED, "--gas", reject=reason + " differs from local compilation")
        finally:
            target.write_bytes(original)
    print("Exact and prefix Fixed packages replayed with identical runtime gas, mixed packages rejected", flush=True)


def linked(tmp):
    schedule = ROOT / "examples/fixed/Schedule.lean"
    schedule_gas = price("build", schedule, tmp / "shared", SUFFIX, "--expected-calls", "100")
    assert price("verify", schedule, tmp / "shared") == schedule_gas
    source = ROOT / "examples/fixed/Collection.lean"
    bundle, out = tmp / "bundle", tmp / "linked.lean"
    native = ("--trust", "native")
    hence("certify", source, bundle, *FIXED, SUFFIX, *native, "--expected-calls", "100", "--link-token", "--funded")
    gas = price("verify", source, bundle / "package", *native)
    text = hence("link-token", source, bundle / "package", *native, "--funded", "--out", out)
    assert "constructor arguments: allow suffix" in text
    predictions = {m["signature"]: m["frame"] for m in gas["methods"] if "prediction" in m}
    assert set(predictions) == {"balance()", "collect(uint256)"}
    for signature, price_bound in predictions.items():
        assert f"{signature} {price_bound}" in text
    for path in (out, bundle / "TokenLink.lean"):
        proof = path.read_text()
        assert "allowSuffix := true" in proof and "Timed.TotalWithCatalog" in proof
        assert "Timed.Calls.moveCosts" in proof
    print("Shared kernel and ERC20 link with funded calls replayed from prefix images")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="include a shared library and a funded ERC20")
    options = parser.parse_args()
    with TemporaryDirectory() as folder:
        local(Path(folder))
        if options.linked:
            linked(Path(folder))
