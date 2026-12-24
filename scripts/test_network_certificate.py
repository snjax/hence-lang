"""Exercise the closed component with real nested CALLs and shared rollback."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from network_certificate import propose

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "examples/fixed/PublishBatch.lean"
CATALOG = SOURCE.with_suffix(".network.json")


def check(action, output, catalog=CATALOG, reject=None):
    cmd = [sys.executable, "scripts/hence_alpha.py", action, SOURCE, output, "--engine", "fixed",
           "--trust", "native", "--closed-peers", catalog]
    if not reject:
        subprocess.run(cmd, cwd=ROOT, check=True)
        return
    proc = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if not proc.returncode or reject not in proc.stdout:
        raise AssertionError(proc.stdout)


def exercise(folder):
    sys.path.insert(0, str(ROOT / "experiment/erc20"))
    import chain

    def at(n):
        return f"0x{n:040x}"

    def word(rpc, address, n):
        return int(rpc.call("eth_getStorageAt", address, hex(n), "latest"), 16)

    with chain.anvil() as rpc:
        base = {"from": rpc.call("eth_accounts")[0], "gas": hex(2_000_000)}
        for addr, code in json.loads(CATALOG.read_text())["code"].items():
            rpc.call("anvil_setCode", at(int(addr)), "0x" + code)
        boot = (folder / "creation.hex").read_text().strip()
        deployed = rpc.send(base | {"data": "0x" + boot})
        assert deployed["status"] == "0x1"
        client = deployed["contractAddress"]
        assert rpc.call("eth_getCode", client, "latest") == "0x" + (folder / "runtime.hex").read_text().strip()
        selector = rpc.keccak(b"recordBoth(uint256,uint256)")[:10]
        for a, b, ok in ((5, 0, False), (7, 11, True), (1, 0, False), (0, 2, False)):
            sent = rpc.send(base | {"to": client, "data": selector + f"{a:064x}{b:064x}"})
            assert sent["status"] == hex(int(ok))
            assert word(rpc, client, 0) == 1024
            values = word(rpc, client, 1), word(rpc, at(1024), 0), word(rpc, at(512), 2)
            assert values == ((0, 0, 0) if a == 5 else (11, 0x070b, 2)), values
        sent = rpc.send(base | {"to": at(512), "data": "0x"})
        assert sent["status"] == "0x1"
        assert word(rpc, at(512), 2) == 3 and word(rpc, at(1024), 0) == 0x070b
        assert word(rpc, client, 1) == 11
        print("Independent leaf entry and joint rollback at two call depths passed.")


def run(folder, anvil):
    table = json.loads(CATALOG.read_text())
    peers = {int(a): bytes.fromhex(code) for a, code in table["code"].items()}
    expected = {1024: [0], 512: [2]}, [1024, 512]
    assert propose(peers) == propose(dict(reversed(peers.items()))) == expected
    # PUSH data is not a call or SSTORE. CALL uses only the low 160 bits.
    literal = ((1 << 192) + 512).to_bytes(32, "big")
    assert propose({512: b"\x00", 1024: b"\x61\xf1\x55\x7f" + literal + b"\x5a\xfa"})[1] == expected[1]
    package = folder / "network"
    check("build", package)
    check("verify", package)
    report = json.loads((package / "assumptions.json").read_text())["network"]
    assert report["order"] == expected[1]
    assert report["peerWritableSlots"] == {"1024": [0], "512": [2]}
    assert "joint invocation history" in report["guarantees"]
    assert "FixedRequest.network.history" in (package / "Request.lean").read_text()
    if anvil:
        exercise(package)
    # Weakening the independently regenerated claim must fail, even if the
    # altered package could be proved with a larger set of writable slots.
    source = package / "Expected.lean"
    original = source.read_text()
    source.write_text(original.replace("⟨512, by decide⟩, [2]", "⟨512, by decide⟩, [1, 2]"))
    assert source.read_text() != original
    check("verify", package, reject="Expected.lean differs")
    cycle = folder / "cycle.json"
    table["code"]["512"] = "5f5f5f5f6104005afa00"
    cycle.write_text(json.dumps(table))
    check("build", folder / "invalid", cycle, reject="acyclic peer graph")
    assert not (folder / "invalid" / "runtime.hex").exists()
    subprocess.run(["lake", "env", "lean", "tests/NetworkFrame.lean"], cwd=ROOT, check=True)
    print("Network certificates, prefix frames and invalid graphs checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anvil", action="store_true")
    with tempfile.TemporaryDirectory() as out:
        run(Path(out), parser.parse_args().anvil)
