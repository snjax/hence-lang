"""End-to-end controls for the Fixed front end, independent binding and Lean replay."""
import json
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_views as compiler

ROOT = compiler.fixed.ROOT


def priced(action, src, folder, wanted, trust=None):
    stream = StringIO()
    with redirect_stdout(stream):
        compiler.run(action, src, folder, trust, gas=True)
    result = json.loads(stream.getvalue().splitlines()[-1])
    gas = result["gas"]
    assert gas["format"] == "fem-fixed-gas-v1"
    code = bytes.fromhex((folder / "runtime.hex").read_text())
    assert gas["runtime"] == {"bytes": len(code), "sha256": sha256(code).hexdigest()}
    abi = json.loads((folder / "abi.json").read_text())
    methods = gas["methods"]
    assert [m["signature"].split("(")[0] for m in methods] == [
        d["name"] for d in abi if d["type"] == "function"]
    assert {m["signature"] for m in methods if m["status"] == "conditional"} == wanted
    for m in methods:
        assert m["entryFee"] > 0
        if m["signature"] in wanted:
            assert m["view"] and m["frame"] == m["body"] + m["entryFee"]
        else:
            assert m["status"] == "unknown" and m["body"] is m["frame"] is None
    standard = {"propext", "Classical.choice", "Quot.sound"}
    extra = set(gas["basis"]["axioms"]) - standard
    if trust is None:
        assert not extra
    elif src.stem == "Registry":
        assert extra
    assert extra <= {f["name"] for f in result["trust"].get("additional", [])}
    return gas


def reject_binding(src, folder):
    files = {p.name: p.read_text() for p in folder.iterdir()}
    boot = bytes.fromhex(files["creation.hex"])
    code = bytes.fromhex(files["runtime.hex"])
    assert boot.endswith(code)
    # Keep constructor and runtime mutually consistent while reusing the wrong proof.
    bad = bytes([code[0] ^ 1]) + code[1:]
    expected, _ = compiler.obligations(compiler.prelude(src), src.stem,
                                      boot[:-len(code)] + bad, bad)
    try:
        compiler.replay(files | {"Expected.lean": expected}, None)
    except SystemExit as exc:
        if "Request.lean" not in str(exc) or "mismatch" not in str(exc).lower():
            raise
    else:
        raise AssertionError("a certificate for different bytes was accepted")


def main():
    base = ROOT / "examples/fixed"
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        limits = work / "limits"
        src = base / "Limits.lean"
        getters = {"ceiling()", "floor()", "unused()"}
        first = priced("build", src, limits, getters)
        assert not (limits / "trust.json").exists()
        assert "Timed.Total" in (limits / "Expected.lean").read_text()
        reject_binding(src, limits)
        registry = work / "registry"
        src = base / "Registry.lean"
        names = {"manager()", "asset(uint256)", "expires()"}
        built = priced("build", src, registry, names, "native")
        assert priced("verify", src, registry, names, "native") == built
        evidence = registry / "trust.json"
        report = json.loads(evidence.read_bytes())
        providers = {fact["provider"] for fact in report["additional"]}
        assert providers == {"native_decide"}
        report["additional"].pop()
        evidence.write_text(json.dumps(report, sort_keys=True, indent=2)+"\n")
        try:
            compiler.run("verify", src, registry, "native", gas=True)
        except ValueError as exc:
            assert "trust.json differs" in str(exc)
        else:
            raise AssertionError("accepted missing native dependency")
        # Input files are data. A changed proof must not be elaborated by the verifier.
        (registry / "Certificate.lean").write_text("#check ThisIsNotOurProof")
        try:
            compiler.run("verify", src, registry, "native", gas=True)
        except ValueError as exc:
            assert "Certificate.lean differs" in str(exc)
        else:
            raise AssertionError("accepted an unrelated certificate")
        mixed = work / "mixed"
        src = base / "Settings.lean"
        priced("build", src, mixed, {"manager()", "floor()", "ceiling()"}, "native")
        abi = json.loads((mixed / "abi.json").read_text())
        assert {d["name"] for d in abi if d["type"] == "event"} == {"Updated"}
        assert {d["name"] for d in abi if d["type"] == "function"} == {
            "configure", "floor", "setFloor", "ceiling", "manager"}
        broken = work / "OutOfRange.lean"
        broken.write_text(src.read_text().replace("Settings", "OutOfRange")
                          .replace(" ∧ n ≤ s.high", ""))
        try:
            compiler.run("build", broken, work / "broken", "native")
        except SystemExit as exc:
            if "Certificate.lean" not in str(exc) or "omega" not in str(exc):
                raise
            assert not (work / "broken").exists()
        else:
            raise AssertionError("accepted an update that violates the declared invariant")
        actions = work / "Actions.lean"
        actions.write_text("\n".join(line.replace("Settings", "Actions")
            for line in src.read_text().splitlines() if not line.startswith("  view ")))
        priced("build", actions, work / "actions", set(), "native")
        alternate = work / "Reordered.lean"
        text = (base / "Limits.lean").read_text().replace("Limits", "Reordered")
        text = text.replace("  low : Nat\n  high : Nat", "  high : Nat\n  low : Nat")
        alternate.write_text(text)
        second = work / "second"
        assert priced("build", alternate, second, getters)["runtime"] != first["runtime"]
        assert (limits / "abi.json").read_bytes() == (second / "abi.json").read_bytes()
        for name in ("runtime.hex", "creation.hex"):
            assert (limits / name).read_bytes() != (second / name).read_bytes()
    print("Fixed views, updates, interleaved methods, events, totality, changed layout, binding, proof and trust controls checked")


if __name__ == "__main__":
    main()
