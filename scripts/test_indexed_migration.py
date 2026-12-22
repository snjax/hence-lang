"""End-to-end indexed state migration, with optional Cancun proxy execution."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from test_hence import ROOT, run
from test_indexed_relation import REGISTRY


def request(folder, old, new, name, admin, *, native=False):
    code, proof = folder / (name + ".hex"), folder / (name + ".lean")
    args = ["migrate-indexed", old, new, "--indexed-relation", name, "--capacity", "2",
            "--migration-proxy", hex(admin), "0x12d", "0x12e", "--migration-code", code, "--out", proof]
    if native:
        args.extend(("--trust", "native"))
    return code, proof, args


def controls(folder):
    source = folder / "Registry.hence"
    source.write_bytes(REGISTRY)
    later = folder / "Later.hence"
    later.write_bytes(REGISTRY.replace(b"Registry", b"Rates"))
    code, proof, args = request(folder, source, later, "rate", 303)
    run(folder, *args, "--new-capacity", "1", success=False, contains="capacity <=")
    run(folder, *args, "--new-capacity", str(2**95-1), success=False, contains="capacity <=")
    later.write_bytes(later.read_bytes().replace(b"rate(source, asset)", b"rate(asset, source)"))
    run(folder, *args, success=False, contains="Retention.behavior")
    assert not code.exists() and not proof.exists()
    later.write_bytes(REGISTRY.replace(b"Registry", b"Rates"))
    run(folder, *args, contains="capacity 2 to 2")
    saved = proof.read_bytes()
    assert not (folder / "rate.lean.trust.json").exists()
    assert len(bytes.fromhex(code.read_text())) == 133
    run(folder, *args, "--check", "--new-capacity", "3", success=False, contains="proof differs")
    marker = folder / "executed"
    proof.write_bytes(saved + f'#eval IO.FS.writeFile "{marker}" "unsafe"\n'.encode())
    run(folder, *args, "--check", success=False, contains="proof differs")
    assert not marker.exists()
    proof.write_bytes(saved)
    # Changing the whole linked address in an internally consistent proof and
    # code must not satisfy the independently requested proxy configuration.
    raw = bytes.fromhex(code.read_text())
    altered = raw.replace((303).to_bytes(20), (304).to_bytes(20))
    assert altered != raw
    code.write_text(altered.hex() + "\n")
    proof.write_bytes(saved.replace(str(list(raw)).encode(), str(list(altered)).encode()))
    run(folder, *args, "--check", success=False, contains="type mismatch")
    print("Strict proxy commit checked. Rejected reversed key order, shrink, edited proof and admin.", flush=True)


def token(folder, admin):
    old = ROOT / "examples/fixed/Token.hence"
    later = folder / "Next.hence"
    later.write_bytes(old.read_bytes().replace(b"state supply:", b"state counter: UInt\n  state supply:"))
    code, proof, args = request(folder, old, later, "limit", admin, native=True)
    args.extend(("--new-capacity", "4"))
    run(folder, *args, contains="Requires zero storage")
    report = folder / "limit.lean.trust.json"
    inputs = {p: p.read_bytes() for p in (report, proof, code)}
    assert json.loads(inputs[report])["additional"]
    run(folder, *args, "--check", contains="Verified existing indexed migration")
    assert {p: p.read_bytes() for p in inputs} == inputs
    later.write_bytes(later.read_bytes().replace(b"limit(owner, spender)", b"limit(spender, owner)"))
    run(folder, *args, "--check", success=False, contains="proof differs")
    print("Rechecked supply move, balance bank, allowance debits and capacity increase with native policy.", flush=True)
    return inputs[code].decode().strip()


def execute(folder):
    """Fixture starts from an initialized proxy, including a full index."""
    from auto_tune import sandbox
    with sandbox() as (rpc, *_):
        admin, other = rpc.call("eth_accounts")[:2]
        code = token(folder, int(admin, 16))
        address = "0x" + "0011" * 10
        rpc.call("anvil_setCode", address, "0x" + code)
        maximum, last = 2**256-1, 2**160-1

        def slot(i, owner):
            return (2**95 + i) * 2**160 + owner

        def snapshot():
            return {k: int(rpc.call("eth_getStorageAt", address, f"0x{k:064x}", "latest"), 16)
                    for k in start}

        def tx(sender=admin, gas=200000, value=0, tail="", *, ok=False):
            rec = rpc.send({"from": sender, "to": address, "data": "0xd55ec697" + tail,
                            "gas": hex(gas), "value": hex(value)})
            assert rec["status"] == hex(int(ok)) and not rec["logs"]
            return int(rec["gasUsed"], 16)

        start = {0: 100, 1: 0, maximum: 0, 2**160: 17, 2**160 + last: 83,
                 2**255-1: 2, 2**240: 1, 2**240 + last: 2}
        for i in range(5):
            for owner in (0, 1, last):
                start[slot(i, owner)] = 0
        start.update({slot(1, 0): maximum, slot(1, last): 11, slot(2, 0): 23, slot(2, last): 37})
        for k, v in start.items():
            if v:
                rpc.call("anvil_setStorageAt", address, f"0x{k:064x}", f"0x{v:064x}")
        assert snapshot() == start
        tx(sender=other)
        tx(value=1)
        assert snapshot() == start
        assert tx(gas=55000) == 55000 and snapshot() == start
        paid = tx(tail="aabb", ok=True)
        after = start | {0: 0, 1: 100, maximum: 1}
        assert snapshot() == after
        tx()
        assert snapshot() == after
        print(f"Cancun proxy used {paid} tx gas. Checked wrong caller, value, rollback, commit and replay.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--anvil", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        controls(folder)
        if args.anvil:
            execute(folder)
        else:
            token(folder, 303)
