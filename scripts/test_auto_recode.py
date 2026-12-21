"""Differential and adversarial checks for the explicit snapshot migration."""
import argparse
from dataclasses import replace
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import auto_migration
from auto_recode import plan
from auto_upgrade import Artifact, assemble, certify
import lake_build
from test_auto_bank_upgrade import SIZE, layout
from test_auto_packing import stage
from verify_auto import ROOT, WORK, SUPPORT
from verify_fixed import ALLOWED


def model(before, after, label, *, change=None, reject=None, bad_code=None):
    # Exercise the real proof generator with the original specifications
    # and physical layouts. The linked cases also check both code images.
    def declarations(a):
        text, marker, _ = a.proof.partition("theorem parsed")
        return replace(a, proof=text + ("end Hence.Generated\n" if marker else ""))

    code = auto_migration.runtime(before, after) if bad_code is None else bad_code
    text = assemble(declarations(before), declarations(after), migrate_layout=True, execution=code)
    text, marker, _ = text.partition("theorem verified : ")
    assert marker
    text += "end Hence.AutoUpgrade\n#print axioms Hence.AutoUpgrade.compatible\n#print axioms Hence.AutoUpgrade.executes\n"
    if change:
        old, new = change
        assert text.count(old) == 1
        text = text.replace(old, new)
    proc = lake_build.run(ROOT, "env", "lean", "--trust=0", "--stdin", input=text,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    result = proc.stdout.strip()
    if reject:
        start = text[:text.index("theorem compatible")].count("\n") + 1
        first = result.splitlines()[0]
        assert proc.returncode == 1 and int(first.split(":")[1]) >= start, result
        assert reject in first, result
    else:
        assert not proc.returncode, result
        for theorem, line in zip(("compatible", "executes"), result.splitlines(), strict=True):
            prefix = f"'Hence.AutoUpgrade.{theorem}' depends on axioms: ["
            assert line.startswith(prefix) and line.endswith("]"), result
            assert set(line[len(prefix):-1].split(", ")) <= ALLOWED, result
    print(label, "rejected" if reject else "verified", flush=True)


def banks():
    total = '.sum "balance" (.scalar "supply")'
    new = '.sum "locked" (.scalar "held")'
    first = layout({"balance": SIZE}, ("supply", 0), invariants=(total,))
    second = layout({"balance": SIZE, "locked": 2*SIZE}, ("held", 0), ("supply", 1),
                    invariants=(total, new))
    model(first, second, "move total, keep balances and add a zero bank")
    model(first, layout({"balance": 2*SIZE}, ("supply", 1)),
          "moved address bank", reject="Tactic `decide` proved")
    cap = '.holds (.le (.scalar "supply") (.lit 10))'
    model(first, layout({"balance": SIZE}, ("supply", 1), invariants=(cap,)),
          "stronger target invariant without a bound", reject="omega could not prove")


def words():
    # Sequential writes would destroy the next input in the cycle.
    size = 16
    a = layout({}, *((f"k{i}", i) for i in range(size)))
    b = layout({}, *((f"k{i}", (i+1) % size) for i in range(size)))
    model(a, b, "rotate 16 words")
    single = layout({}, ("x", 0))
    wide = replace(single, wide={"x": 1}, proof=single.proof.replace(".direct 0", ".wide 0 1"))
    model(single, wide, "one to two limbs")
    flipped = replace(wide, slots={"x": 1}, wide={"x": 0}, proof=wide.proof.replace(".wide 0 1", ".wide 1 0"))
    model(wide, flipped, "reverse the limbs of every uint512")
    model(wide, single, "unbounded narrowing", reject="omega could not prove")


def corrupted():
    a, b = layout({}, ("x", 0)), layout({}, ("x", 1))
    code = auto_migration.runtime(a, b)
    assert code == bytes.fromhex("5f5f546001555f5500")
    model(a, b, "SSTORE substituted for SLOAD in the byte array",
          change=(str(list(code)), str(list(code.replace(b"\x54", b"\x55")))), reject="Application type mismatch")
    # Give the prover a syntactically valid alternative trace. Its steps
    # replay correctly, but the value read from slot 1 violates the plan.
    model(a, b, "wrong slot in a regenerated proof", bad_code=bytes.fromhex("5f6001546001555f5500"),
          reject="omega could not prove")
    for bad in (b"", code[:-1], code + b"\x00", b"\x7f\x00", b"\x5f\x00", b"\xf1\x00"):
        try:
            auto_migration.trace(bad)
        except ValueError:
            pass
        else:
            raise AssertionError("accepted malformed migration runtime")
    for src, dst in ((layout({}), layout({})), (replace(a, slots={}, derived={"x": 1}), b)):
        try:
            auto_migration.runtime(src, dst)
        except ValueError:
            pass
        else:
            raise AssertionError("unsupported migration silently compiled")
    print("Malformed and unsupported migration code rejected", flush=True)


def chain(packed, plain):
    """Exercise owner storage directly. No claim about installing code on chain."""
    import auto_tune
    with auto_tune.sandbox() as (rpc, _, _):
        user = rpc.call("eth_accounts")[0]
        creation = {"from": user, "gas": hex(2_000_000), "data": "0x" + packed.creation.hex()}
        _, at, _ = auto_tune.send(rpc, creation)

        def selector(sig):
            return rpc.call("web3_sha3", "0x" + sig.encode().hex())[:10]

        def tx(data="0x", gas=100000):
            return {"from": user, "to": at, "data": data, "gas": hex(gas)}

        def state():
            return tuple(int(rpc.call("eth_getStorageAt", at, f"0x{i:064x}", "latest"), 16) for i in range(2))

        def price():
            return int(rpc.call("eth_call", tx(selector("price()")), "latest"), 16)

        def install(code):
            rpc.call("anvil_setCode", at, "0x" + code.hex())

        def migrate(a, b, expected, fail=False):
            before, quote = state(), price()
            install(auto_migration.runtime(a, b))
            if fail:
                # The first cold SSTORE succeeds, the second cannot finish.
                rec = rpc.send(tx(gas=47000))
                assert rec["status"] == "0x0" and int(rec["gasUsed"], 16) == 47000
                assert state() == before
            gas, _, res = auto_tune.send(rpc, tx())
            assert state() == expected and res == dict(result="success", output="0x", logs=[])
            install(b.runtime)
            assert price() == quote
            print("Migrated", state(), "price", quote, "tx gas", gas, flush=True)

        for amount, count in [(123, 4), (2**112-1-123, 2**112-1-5)]:
            data = selector("add(uint256,uint256)") + f"{amount:064x}{count:064x}"
            _, _, res = auto_tune.send(rpc, tx(data))
            assert res["result"] == "success"
            before = state()
            unpacked = (before[0] % 2**112, 1 + (before[0] >> 112))
            assert unpacked == ((123, 5) if amount == 123 else (2**112-1, 2**112-1))
            migrate(packed, plain, unpacked, fail=amount == 123)
            migrate(plain, packed, before)


def rates(base, linked, anvil):
    raw = (ROOT / "examples/auto/curves/Rate.hence").read_bytes()

    def build(tag, pins):
        folder = stage(base, tag, raw, pins)[0]
        return Artifact.read(folder / "source.hence", folder)

    old, new = build("packed", None), build("plain", {})
    assert old.runtime != new.runtime and old.raw == new.raw and old.abi == new.abi
    for a, b in [(old, new), (new, old)]:
        try:
            assemble(a, b)
        except ValueError as exc:
            assert "migration" in str(exc)
        else:
            raise AssertionError("accepted a representation change without --migrate-layout")
    unpack = plan(old, new)
    pack = plan(new, old)
    assert unpack == '[(0, .word "budget"), (1, .word "units")]'
    assert pack == '[(0, .packed "budget" "units" 112 1), (1, .clear)]'
    if anvil:
        chain(old, new)
    if not linked:
        model(old, new, "unpack with bias")
        model(new, old, "repack, clear and preserve derived ratio")
    model(old, new, "discard units", change=(unpack, unpack.replace('"units"', '"budget"')),
          reject="omega could not prove")
    model(old, new, "overlap", change=(unpack, unpack.replace("(1,", "(0,")),
          reject="Tactic `decide` proved")
    model(new, old, "leave a retired word uncleared", change=(pack, pack.replace(", (1, .clear)", "")),
          reject="Tactic `decide` proved")
    if not linked:
        return
    for a, b, policy in [(old, new, {}), (new, old, {"keep_behavior": True})]:
        code = auto_migration.runtime(a, b)
        proof = assemble(a, b, migrate_layout=True, execution=code, **policy)
        certify(a, b, proof, migrate_layout=True, execution=code, **policy)
        print("Verified linked migration", len(a.runtime), "to", len(b.runtime), len(code), "bytes", flush=True)
    # An unreachable STOP cannot affect a single result. Only the request
    # knows which exact bytes were approved.
    literal = f"def migrationCode : Bytes := {list(code)}"
    assert proof.count(literal) == 1
    try:
        certify(new, old, proof.replace(literal, literal[:-1] + ", 0]"),
                migrate_layout=True, execution=code, keep_behavior=True)
    except SystemExit as exc:
        assert all(x in str(exc) for x in ("Request.lean:", "AutoUpgrade.verified", "mismatch")), exc
        print("Rejected substitution of equivalent runtime bytes", flush=True)
    else:
        raise AssertionError("unbound migration code")
    # Reordering parallel writes preserves every value. The independent
    # request must nevertheless reject a certificate for a different plan.
    swapped = '[(1, .clear), (0, .packed "budget" "units" 112 1)]'
    proof = assemble(new, old, migrate_layout=True, keep_behavior=True)
    assert proof.count(pack) == 1
    try:
        certify(new, old, proof.replace(pack, swapped), migrate_layout=True, keep_behavior=True)
    except SystemExit as exc:
        assert all(x in str(exc) for x in ("Request.lean:", "AutoUpgrade.verified", "mismatch")), exc
        print("Rejected substitution of an equivalent plan", flush=True)
    else:
        raise AssertionError("unbound migration plan")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="also check deployment, runtime and plan binding")
    parser.add_argument("--anvil", action="store_true", help="also replay a Cancun round trip in owner storage")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    lake_build.build(*SUPPORT, "Hence.IR.Auto.Export", "Hence.IR.Auto.RecodeCode")
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp, lake_build.prebuilt_imports():
        corrupted()
        banks()
        words()
        rates(Path(tmp), args.linked, args.anvil)
