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
    assert "FormalEVM.FixedGas.actions" in gas["basis"]["tables"]
    for m in methods:
        assert m["entryFee"] > 0
        if m["signature"] in wanted:
            assert m["frame"] == m["body"] + m["entryFee"] + (0 if m["view"] else 105)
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
    expected = files["Expected.lean"]
    assert expected.count(str(list(boot))) == expected.count(str(list(code))) == 1
    assert expected.count("pinnedInit pinnedRuntime") == 3
    assert "pinnedRuntime" not in files["Certificate.lean"]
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


def reject_probe(src, folder):
    # Keep the creation and runtime images in sync. A changed write probe
    # must fail before any price from the original image can be exported.
    files = {name: (folder / name).read_bytes() for name in ("runtime.hex", "creation.hex")}
    code = bytes.fromhex(files["runtime.hex"].decode())
    offset = code.index(bytes.fromhex("5f5f5d")) + 2
    altered = code[:offset] + bytes([0x50]) + code[offset+1:]
    stream = StringIO()
    try:
        for name, contents in files.items():
            image = bytes.fromhex(contents.decode())
            assert image.endswith(code)
            (folder / name).write_text((image[:-len(code)] + altered).hex() + "\n")
        with redirect_stdout(stream):
            compiler.run("verify", src, folder, "native", gas=True)
    except ValueError as exc:
        assert "runtime.hex differs from local compilation" in str(exc), exc
        assert '"gas":' not in stream.getvalue()
    else:
        raise AssertionError("accepted a different write probe")
    finally:
        for name, contents in files.items():
            (folder / name).write_bytes(contents)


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
        assert "Timed.FixedNetwork.Deployments" in (limits / "Expected.lean").read_text()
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
        writes = {"configure(address,uint256)", "setFloor(uint256)"}
        wanted = {"manager()", "floor()", "ceiling()"} | writes
        mixed_gas = priced("build", src, mixed, wanted, "native")
        assert priced("verify", src, mixed, wanted, "native") == mixed_gas
        bounds = {m["signature"]: m["body"] for m in mixed_gas["methods"] if not m["view"]}
        assert bounds["configure(address,uint256)"] > 2 * 22100
        assert bounds["setFloor(uint256)"] > 22100
        reject_probe(src, mixed)
        plain = work / "plain"
        compiler.run("build", src, plain, "native")
        assert {p.name: p.read_bytes() for p in plain.iterdir()} == {
            p.name: p.read_bytes() for p in mixed.iterdir()}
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
        priced("build", actions, work / "actions", writes, "native")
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
