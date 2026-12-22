"""End-to-end indexed state migration, with optional Cancun proxy execution."""
import argparse
import json
from pathlib import Path
import subprocess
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


def combined_imports():
    """The application and migration packages must coexist in one Lean environment."""
    import verify_auto
    imports = ("Hence.IR.Auto.Relation.MigrationDeploy", "Hence.IR.Auto.Relation.Mixed")
    verify_auto.dependencies(*imports)
    source = "".join(f"import {module}\n" for module in imports)
    import auto_proxy
    from inventory_boot import creation
    proxy, (sender, nonce, address) = auto_proxy.derive(303, 301, 128)
    runtime = auto_proxy.runtime(proxy, bytes([0]))
    init = creation(dict(initial=[], slots=[]), {}, runtime, reject=79)
    bad = bytearray(init)
    bad[9] ^= 1
    source += f"""
open Hence Hence.EVM Hence.IR.Auto
example : Migration.Boot ⟨[],[],[]⟩ [] {list(init)} {list(runtime)} :=
  Genesis.run (by decide +kernel) (by decide +kernel)
example : Genesis.checked ⟨[],[],[]⟩ (slot []) {list(bad)} {list(runtime)} = false := by decide +kernel
example : EVM.Create.address {sender} {nonce+2} = {address} := by native_decide
example : EVM.Create.address {sender} {nonce+3} ≠ {address} := by native_decide
"""
    subprocess.run(["lake", "env", "lean", "--trust=0", "--stdin"], cwd=ROOT,
                   input=source, text=True, check=True)


def controls(folder):
    source = folder / "Registry.hence"
    source.write_bytes(REGISTRY)
    later = folder / "Later.hence"
    later.write_bytes(REGISTRY.replace(b"Registry", b"Rates"))
    code, proof, args = request(folder, source, later, "rate", 303)
    init = folder / "init.hex"
    run(folder, *args, "--migration-init", init, success=False, contains="requires both")
    run(folder, *args, "--migration-init", init, "--package", folder, success=False, contains="requires both")
    create = args.copy()
    i = create.index("--migration-proxy")
    create[i:i+4] = ["--migration-create", "0x12f", "0x12d", str(2**64-3)]
    run(folder, *create, success=False, contains="requires --migration-init")
    run(folder, *create, "--migration-init", init, "--package", folder, "--new-package", folder,
        success=False, contains="needs nonce space")
    for path in (code, proof, folder / "rate.lean.trust.json"):
        run(folder, *args, "--migration-init", path, "--package", folder, "--new-package", folder,
            success=False, contains="separate paths")
    assert not init.exists()
    run(folder, *args, "--new-capacity", "1", success=False, contains="capacity <=")
    run(folder, *args, "--new-capacity", str(2**95-1), success=False, contains="capacity <=")
    later.write_bytes(later.read_bytes().replace(b"rate(source, asset)", b"rate(asset, source)"))
    run(folder, *args, success=False, contains="Retention.behavior")
    assert not code.exists() and not proof.exists()
    later.write_bytes(REGISTRY.replace(b"Registry", b"Rates"))
    result = run(folder, *args, contains="capacity 2 to 2")
    assert "Ordinary proxy calls are outside this proof" in result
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


def forwarding(new, first, second, code, init, proxy, placement):
    """Exercise both implementations in actual proxy storage on a private Anvil."""
    from verify_auto import parse
    from auto_tune import GAS, sandbox
    parsed = parse(new.read_bytes(), direct=True)
    selectors = {m["name"]: tag for m, tag in zip(parsed["ast"]["contract"]["methods"],
                                                  parsed["selectors"], strict=True)}
    selectors["upgrade"] = 0xd55ec697
    from auto_tune import send
    sender, nonce, target = placement
    with sandbox() as (rpc, *_):
        admin, other, creator = rpc.call("eth_accounts")[-3:]
        user = admin
        assert (int(admin, 16), int(creator, 16)) == (proxy[0], sender)
        assert int(rpc.call("eth_getTransactionCount", creator, "latest"), 16) == nonce
        images = [(p / "creation.hex", p / "runtime.hex") for p in (first, second)] + [(init, code)]
        for (creation, runtime), expected in zip(images, (*proxy[1:], target), strict=True):
            data = bytes.fromhex(creation.read_text().strip().removeprefix("0x"))
            expected_code = bytes.fromhex(runtime.read_text().strip().removeprefix("0x"))
            _, addr, rec = send(rpc, {"data": "0x" + data.hex(), "gas": hex(GAS), "from": creator})
            assert rec["result"] == "success" and int(addr, 16) == expected
            assert rec["output"] == "0x" + expected_code.hex()

        def tx(sender, name, *args):
            data = f'0x{selectors[name]:08x}' + ''.join(
                f"{int(x,16) if isinstance(x,str) else x:064x}" for x in args)
            return {"to": addr, "from": sender, "gas": hex(GAS), "data": data}

        def read(sender, name, *args):
            ok, reply = rpc.query(tx(sender, name, *args))
            return int(reply, 16) if ok else None

        def check_calls():
            query = tx(other, "grantedToMe", user)
            ok, data = rpc.query(query)
            assert ok and int(data, 16) == maximum
            assert rpc.query(dict(query, data=query["data"] + "aabb" * 64)) == (ok, data)
            for bad in ("0x", "0x010203", "0xdeadbeef", query["data"][:-2],
                        query["data"][:10] + "01" + query["data"][12:]):
                assert not rpc.query(dict(query, data=bad))[0]
            revoke = tx(user, "revoke", other)
            assert rpc.send(dict(revoke, gas=hex(26000)))["status"] == "0x0"
            assert read(other, "grantedToMe", user) == maximum

        assert read(other, "grantedToMe", user) == 0
        assert rpc.send(tx(other, "upgrade"))["status"] == "0x0"
        maximum = 2**256-1
        assert rpc.send(tx(user, "authorize", maximum, other))["status"] == "0x1"
        assert rpc.send(tx(other, "authorize", 21, user))["status"] == "0x1"
        assert rpc.send(tx(user, "redeem", other, 4))["status"] == "0x1"
        check_calls()
        assert read(other, "mirrored", other, user) is None
        assert rpc.send(tx(admin, "upgrade"))["status"] == "0x1"
        check_calls()
        assert read(other, "mirrored", other, user) == maximum
        assert read(other, "mirrored", user, other) == 17
        assert rpc.send(tx(user, "redeem", other, 18))["status"] == "0x0"
        assert rpc.send(tx(user, "draw", other, 16))["status"] == "0x1"
        assert read(user, "grantedToMe", other) == 1
        assert rpc.send(tx(other, "draw", user, 42))["status"] == "0x1"
        assert read(other, "grantedToMe", user) == maximum
        assert rpc.send(tx(user, "revoke", other))["status"] == "0x1"
        assert read(other, "remaining", user, other) == 0
        assert rpc.send(tx(admin, "upgrade"))["status"] == "0x0"
        print("Checked three CREATE transactions and Cancun proxy forwarding before and after upgrade, including debits and revocation.", flush=True)


def histories(folder, anvil):
    """Check both packages against their own source and the same migration."""
    old, new = ROOT / "examples/auto/Limits.hence", folder / "Extended.hence"
    first, second = folder / "first", folder / "second"
    new.write_bytes(old.read_bytes().rsplit(b"}", 1)[0] +
                    b"  external view mirrored(user: Member, peer: Member) = quota(peer, user)\n}\n")
    for source, dest in ((old, first), (new, second)):
        run(folder, "build", source, dest, "--engine", "auto", "--trust", "native", contains="Verified Limits")
    code, proof, args = request(folder, old, new, "quota", 303, native=True)
    run(folder, *args, "--package", first, success=False, contains="packages require capacity")
    args[args.index("--capacity")+1] = str(2**95-2)
    run(folder, *args, "--package", second, success=False, contains="source mismatch")
    run(folder, *args, "--new-package", first, success=False, contains="source mismatch")
    run(folder, *args, "--package", first, "--out", first / "proof.lean", success=False,
        contains="outside the input packages")
    assert not code.exists() and not proof.exists()
    args.extend(("--package", first, "--new-package", second))
    import auto_proxy
    admin, sender, nonce = 303, 301, 128
    if anvil:
        from auto_tune import sandbox
        with sandbox() as (rpc, *_):
            who, _, creator = rpc.call("eth_accounts")[-3:]
            admin, sender = int(who, 16), int(creator, 16)
            nonce = int(rpc.call("eth_getTransactionCount", creator, "latest"), 16)
    proxy, placement = auto_proxy.derive(admin, sender, nonce)
    init = folder / "proxy.init.hex"
    i = args.index("--migration-proxy")
    args[i:i+4] = ["--migration-create", hex(admin), hex(sender), str(nonce)]
    run(folder, *args, "--migration-init", first / "init.hex", success=False, contains="outside the input packages")
    args.extend(("--migration-init", init))
    result = run(folder, *args, contains="Verified proxy upgrade()")
    assert "Verified all three constructors" in result
    line = "Verified consecutive CREATE addresses " + " ".join(f"0x{x:040x}" for x in (*proxy[1:], placement[2]))
    assert line in result
    assert result.count("direct deployment, runtime and storage history") == 2
    assert "both runtime histories connected" in result
    assert "Verified proxy forwarding" in result
    report = json.loads((folder / "quota.lean.trust.json").read_bytes())
    for prefix in ("EarlierPackage", "LaterPackage", "IndexedUpgrade"):
        assert any(row["name"].startswith("Hence." + prefix + ".") for row in report["additional"])
    # Forwarding requires the suffix facts of both real runtimes. A receipt
    # covering only storage histories would silently omit them.
    joint = {row["name"] for row in report["additional"]}
    for scope, package in (("EarlierPackage", first), ("LaterPackage", second)):
        facts = json.loads((package / "trust.json").read_bytes())["additional"]
        expected = {row["name"].replace("Hence.Generated.", f"Hence.{scope}.", 1)
                    for row in facts if row["name"].startswith("Hence.Generated.tailBody")}
        assert expected and expected <= joint, expected - joint
    checked = run(folder, *args, "--check", contains="Verified existing indexed migration")
    assert "Verified proxy forwarding" in checked and line in checked
    if anvil:
        forwarding(new, first, second, code, init, proxy, placement)
    before = first / "AutoProof.lean"
    marker = folder / "ran"
    before.write_bytes(before.read_bytes() + f'#eval IO.FS.writeFile "{marker}" ""\n'.encode())
    run(folder, *args, "--check", success=False, contains="proof differs")
    assert not marker.exists()
    print("Checked both deployment histories and rejected mismatched and edited packages.", flush=True)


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
    parser.add_argument("--packages", action="store_true", help="also build, verify and replay both implementation packages")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        controls(folder)
        if args.anvil:
            execute(folder)
        else:
            token(folder, 303)
        if args.packages:
            combined_imports()
            histories(folder, args.anvil)
