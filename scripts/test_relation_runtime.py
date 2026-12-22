"""Check complete indexed Auto contracts and changes to what the prover sees."""
import argparse
import json
import shutil
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import auto
import auto_relation
from test_hence import ROOT, run
from test_indexed_relation import REGISTRY

LIMITS = ROOT / "examples/auto/Limits.hence"


def blocks(package):
    """Check the actual emitted region at its final PC, including the negative cases."""
    code = bytes.fromhex((package / "runtime.hex").read_text()[2:])
    pc = code.index(bytes.fromhex("600160f01b018054"))
    deny = code.index(bytes.fromhex("5b5f5fa0"))
    cap = auto_relation.MAX_CAPACITY
    lines = ["import Hence.IR.Auto.Relation.Blocks", "open Hence.IR.Auto.Relation"]
    # Index shift, hit target, limit, denial target, ID encoding, final SSTORE and failure probe.
    for offset in (None, pc + 3, pc + 14, pc + 40, pc + 44, pc + 61, pc + 68, deny + 3):
        candidate = bytearray(code)
        if offset is not None:
            candidate[offset] ^= 1
        claim = "true" if offset is None else "false"
        lines.append(f"example : Reservation {list(candidate)} {pc} {cap} {pc + 55} {deny} "
                     f"= {claim} := by decide +kernel")
    subprocess.run(["lake", "env", "lean", "--trust=0", "--stdin"], cwd=ROOT,
                   input="\n".join(lines) + "\n", text=True, check=True)


def tampered(source, package):
    """Rebuild all metadata for a wrong SLOAD address and require rejection in Lean."""
    bad = package.with_name("tampered")
    shutil.copytree(package, bad)
    data = auto.frontend(source.read_bytes())
    old = auto.checker.literal(bad, "runtime.hex", 24576)
    offset = old.index(bytes.fromhex("600160f01b018054")) + 3
    runtime = old[:offset] + bytes([old[offset] ^ 1]) + old[offset+1:]
    for path in (bad / "runtime.hex", bad / "creation.hex"):
        assert path.read_text().count(old.hex()) == 1
        path.write_text(path.read_text().replace(old.hex(), runtime.hex()))
    (_, _, _, manifest), _ = auto.checker._evidence(bad, source.read_bytes(), data, create=True, direct=True)
    (bad / "manifest.json").write_bytes(manifest)
    run(package.parent, "verify", source, bad, success=False, contains="Relation.Reservation code")


def strict(folder):
    source = folder / "Registry.hence"
    source.write_bytes(REGISTRY)
    package = folder / "table"
    run(folder, "explain", source, contains="permanent counterparty IDs")
    for opt in ("--qualify", "--gas", "--cover", "--pack", "--auto-pack"):
        run(folder, "build", source, package, "--engine", "auto", opt, success=False, contains="indexed Auto")
        assert not package.exists()
    run(folder, "build", source, package, "--engine", "auto", contains="Verified Registry")
    replay = ("verify", source, package)
    run(folder, *replay, contains="Verified Registry")
    blocks(package)
    tampered(source, package)
    plan = package / "plan.json"
    settings = json.loads(plan.read_text())
    assert settings["capacity"] == auto_relation.MAX_CAPACITY and settings["relation"] == "rate"
    for update in ({"relation": "wrong"}, {"capacity": 2}):
        plan.write_bytes(auto.checker.obj(settings | update))
        run(folder, *replay, success=False, contains="invalid indexed Auto layout or capacity")
    plan.write_bytes(auto.checker.obj(settings))
    source.write_bytes(REGISTRY.replace(b"rate(source, asset)", b"rate(asset, source)"))
    run(folder, *replay, success=False, contains="source mismatch")
    source.write_bytes(REGISTRY.replace(b"= value", b"= value + 1"))
    run(folder, "build", source, folder / "bad", success=False, contains="indexed assignment")
    source.write_bytes(REGISTRY)
    abi = package / "abi.json"
    old = abi.read_bytes()
    abi.write_bytes(b"[]")
    run(folder, *replay, success=False, contains="ABI differs")
    abi.write_bytes(old)
    proof = package / "AutoProof.lean"
    marker = folder / "executed"
    proof.write_bytes(proof.read_bytes() + f'#eval IO.FS.writeFile "{marker}" "unsafe"\n'.encode())
    run(folder, *replay, success=False, contains="proof differs")
    assert not marker.exists()
    print("Strict build and replay verified. Rejected corrupted bytes, source, ABI, plan and proof.", flush=True)


def native(folder):
    package = folder / "rights"
    args = (LIMITS, package, "--trust", "native")
    run(folder, "build", *args, contains="Verified Limits")
    run(folder, "verify", *args, contains="Verified Limits")
    report = json.loads((package / "trust.json").read_bytes())
    assert report["additional"] and all(row["provider"] == "native_decide" for row in report["additional"])
    print("Both key orders, msg.sender, revocation and four selectors verified with native evaluation.", flush=True)


def execution():
    """Exercise exhaustion on the real backend with two available counterparty IDs."""
    from auto_tune import GAS, sandbox, send
    sys.path.insert(0, str(ROOT))
    try:
        from backend.auto_relation import compile_ast
    finally:
        sys.path.pop(0)
    parsed = auto.frontend(LIMITS.read_bytes())
    methods = parsed["ast"]["contract"]["methods"]
    selectors = {m["name"]: tag for m, tag in zip(methods, parsed["selectors"], strict=True)}
    image = compile_ast(parsed, auto_relation.describe(parsed), 2)
    boot = auto.initial_plan(parsed["ast"]["contract"], image.slots, image.packing, image.banks)
    init = auto.creation(boot, image.slots, image.runtime, reject=image.reject)

    def word(x):
        return f"{int(x, 16) if isinstance(x, str) else x:064x}"

    with sandbox() as (rpc, *_):
        a, b, c = rpc.call("eth_accounts")[:3]
        _, address, result = send(rpc, {"from": a, "gas": hex(GAS), "data": "0x" + init.hex()})
        assert result["output"] == "0x" + image.runtime.hex()
        expected, ids = {}, {}

        def tx(user, name, *args):
            data = f'0x{selectors[name]:08x}' + ''.join(map(word, args))
            return dict(to=address, gas=hex(GAS), data=data, **{"from": user})

        def read(slot):
            return int(rpc.call("eth_getStorageAt", address, "0x" + word(slot), "latest"), 16)

        def put(owner, delegate, amount, ok=True):
            request = (tx(owner, "authorize", amount, delegate) if amount is not None
                       else tx(owner, "revoke", delegate))
            _, _, receipt = send(rpc, request)
            assert receipt == dict(result="success" if ok else "revert", logs=[],
                                   output="0x" + (word(1) if ok else ""))
            if ok:
                expected[owner, delegate] = amount or 0
                if amount:
                    ids.setdefault(delegate, len(ids) + 1)
            assert read(2**255 - 1) == len(ids)
            for y in (a, b, c, 0, 2**160-1):
                assert read(2**240 + int(word(y), 16)) == ids.get(y, 0)
                for x in (a, b, c, 0, 2**160-1):
                    reply = True, "0x" + word(expected.get((x, y), 0))
                    query = tx(a, "remaining", x, y)
                    assert rpc.query(query) == reply
                    assert rpc.query(query | {"data": query["data"] + "ff0102"}) == reply
                    if isinstance(y, str):
                        assert rpc.query(tx(y, "grantedToMe", x)) == reply

        put(a, a, 0)
        put(a, b, 2**256-1)
        put(b, b, 47)
        put(c, 0, 1)
        put(a, c, 1, False)
        put(a, c, 0)
        put(b, b, None)
        put(a, b, None)
        put(b, 2**160-1, 1, False)
        put(c, b, 19)
        dirty = tx(b, "authorize", 1, 2**160)
        assert rpc.query(dirty) == (False, "0x")
        assert rpc.query(dirty | {"data": "0xfeedface"}) == (False, "0x")
        assert rpc.query(dirty | {"data": dirty["data"][:-2]}) == (False, "0x")
        print("Anvil confirmed exhausted allocation, aliases, old rights, revocation and calldata checks.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--anvil", action="store_true", help="run only the transaction test")
    if parser.parse_args().anvil:
        execution()
    else:
        with TemporaryDirectory() as folder:
            strict(Path(folder))
            native(Path(folder))
