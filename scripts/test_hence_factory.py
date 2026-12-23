"""Build and verify a market factory package, optionally binding an Anvil --compact history."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from test_hence_market import hence
from verify_market import IMAGES, ROOT, images
from verify_atomic_factory import SOURCES

SOURCE = ROOT / "examples/historical"
ENGINE = ("--engine", "market-factory", "--trust", "native")
PROOF = "Certificate.lean"
AUDIT = PROOF + ".trust.json"
ARTIFACTS = {*SOURCES, *IMAGES, "exchange.creation.hex", "exchange.runtime.hex",
             "abi.json", "exchange.abi.json", PROOF, AUDIT}


def package(work, folder, history=None):
    flags = (*ENGINE, "--history", history) if history else ENGINE
    built = json.loads(hence(work, "build", SOURCE, folder, *flags).splitlines()[-1])
    assert {p.name for p in folder.iterdir()} == ARTIFACTS | ({"history.json"} if history else set())
    assert all(p.is_file() and not p.is_symlink() for p in folder.iterdir())
    files = {p.name: p.read_bytes() for p in folder.iterdir()}
    assert built["scope"] == "Market.ModelDelivery+AtomicFactory.AllCreates+FactoryHistory.Supports"
    assert b"IR.Auto.FactoryRun.AllCreates" in files[PROOF]
    assert b"Registry.Setup.Adapter.Creates" in files[PROOF]
    assert b"IR.Auto.FactoryLink.Refines" in files[PROOF]
    assert b"Market.FactoryHistory.Supports initFactory" in files[PROOF]
    assert b"Market.FactoryHistory.SupportsStart initFactory" in files[PROOF]
    assert b"IR.GatedService.TailIndependent body DSL.Exchange.Full.program" in files[PROOF]
    assert (b"checked net " in files[PROOF]) == bool(history)
    assert built["sha256"] == {name: sha256(data).hexdigest() for name, data in files.items()}
    assert all(files[name] == (SOURCE / name).read_bytes() for name in SOURCES)
    audit = json.loads(files[AUDIT])
    assert built["trust"] == audit and audit["policy"] == "native"
    assert audit["sourceProofSHA256"] == built["sha256"][PROOF]
    assert {row["provider"] for row in audit["additional"]} == {"native_decide"}

    boot, code = images(files)
    child, runtime = images({name: files["exchange." + name] for name in IMAGES})
    assert boot.endswith(code) and code.endswith(child) and child.endswith(runtime)
    assert built["runtimeSHA256"] == {"factory": sha256(code).hexdigest(),
                                      "exchange": sha256(runtime).hexdigest()}
    factory = json.loads(files["abi.json"])
    assert len(factory) == 2 and {f["name"]: f["stateMutability"] for f in factory} == {
        "getExchange": "view", "createExchange": "nonpayable"}
    for method in factory:
        assert method["type"] == "function"
        for key in ("inputs", "outputs"):
            assert [arg["type"] for arg in method[key]] == ["address"]
    exchange = json.loads(files["exchange.abi.json"])
    assert sum(f["type"] == "function" for f in exchange) == 34
    assert sum(f["type"] == "receive" for f in exchange) == 1

    if history:
        assert files["history.json"] == history.read_bytes()
        supplied = json.loads(files["history.json"])
        assert built["transactions"] == len(supplied["calls"]) > 0
    else:
        assert built["transactions"] == 0
    assert built == json.loads(hence(work, "verify", SOURCE, folder, *flags).splitlines()[-1])
    assert files == {p.name: p.read_bytes() for p in folder.iterdir()}
    print(f"Verified both factory and exchange artifacts with {built['transactions']} transactions", flush=True)
    return files


def controls(work, folder, files):
    def reject(edits, reason):
        with TemporaryDirectory(dir=work) as tmp:
            copy = shutil.copytree(folder, Path(tmp) / "altered")
            for name, data in edits.items():
                if data is None:
                    (copy / name).unlink()
                else:
                    (copy / name).write_bytes(data)
            result = hence(work, "verify", SOURCE, copy, *ENGINE, reject=True)
            assert reason in result, result

    # A legal hex image with a broken dispatcher. Fail before expensive replay.
    reject({"runtime.hex": b"0x01" + files["runtime.hex"][4:]}, "unsupported entry opcode")
    reject({"exchange.creation.hex": b"0xgg\n"}, "Malformed creation.hex")
    reject({"ExchangeActions.hence": files["ExchangeActions.hence"] + b"\n"}, "Different factory input")
    reject({"unexpected": b""}, "Unexpected factory package contents")
    reject({"exchange.abi.json": None}, "Unexpected factory package contents")
    reject({AUDIT: None}, "Unexpected factory package contents")

    # A matching sidecar digest must not authorize executing supplied Lean.
    marker = work / "ran"
    payload = files[PROOF] + f'\n#eval IO.FS.writeFile "{marker}" "unexpected"\n'.encode()
    audit = json.loads(files[AUDIT])
    audit["sourceProofSHA256"] = sha256(payload).hexdigest()
    sidecar = (json.dumps(audit, sort_keys=True, indent=2) + "\n").encode()
    reject({PROOF: payload, AUDIT: sidecar}, "Different factory artifact Certificate.lean")
    assert not marker.exists()

    # Use the identical bytes so rejection cannot be explained by a bad hash.
    linked = shutil.copytree(folder, work / "linked")
    (linked / PROOF).unlink()
    (linked / PROOF).symlink_to(folder / PROOF)
    assert "regular file" in hence(work, "verify", SOURCE, linked, *ENGINE, reject=True)
    other = work / "other"
    other.mkdir()
    for name in SOURCES:
        (other / name).write_bytes(files[name] + (b"\n" if name == "Exchange.hence" else b""))
    assert "Different factory input Exchange.hence" in hence(work, "verify", other, folder, *ENGINE, reject=True)
    print("Rejected changed images, DSL and proof, missing or extra files, symlinks and a foreign source",
          flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", type=Path, help="JSON from scripts/test_atomic_factory.py --compact")
    history = parser.parse_args().history
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        baseline = work / "factory package"
        assert "requires --trust native" in hence(work, "build", SOURCE, baseline, *ENGINE[:2], reject=True)
        assert not baseline.exists()
        files = package(work, baseline)
        controls(work, baseline, files)
        if history:
            history = history.absolute()
            replay = work / "with history"
            bound = package(work, replay, history)
            assert bound[PROOF] != files[PROOF]
            assert all(bound[k] == files[k] for k in ARTIFACTS - {PROOF, AUDIT})
            hence(work, "verify", SOURCE, replay, *ENGINE, reject=True)
            hence(work, "verify", SOURCE, baseline, *ENGINE, "--history", history, reject=True)
            # Bind the exact caller-supplied file, even for equivalent JSON.
            other = work / "other history.json"
            other.write_bytes(bound["history.json"] + b"\n")
            error = hence(work, "verify", SOURCE, replay, *ENGINE, "--history", other, reject=True)
            assert "Different factory input history.json" in error, error


if __name__ == "__main__":
    main()
