"""Differential and adversarial checks for the explicit snapshot migration."""
import argparse
from dataclasses import replace
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import auto_migration
import auto_proxy
from auto_recode import plan
from auto_proof import render_layout
from auto_trust import Tactics
from auto_upgrade import Artifact, assemble, certify, interface, upgrade
import lake_build
from test_auto_bank_upgrade import SIZE, layout
from test_auto_packing import decline, stage
from verify_auto import ROOT, WORK, SUPPORT
from verify_fixed import ALLOWED


def model(before, after, label, *, change=None, reject=None, bad_code=None, proxy=None):
    # Exercise the real proof generator with the original specifications
    # and physical layouts. The linked cases also check both code images.
    def declarations(a):
        text, marker, _ = a.proof.partition("theorem parsed")
        return replace(a, proof=text + ("end Hence.Generated\n" if marker else ""))

    code = auto_migration.runtime(before, after, proxy=proxy) if bad_code is None else bad_code
    if proxy is not None:
        code = auto_proxy.runtime(proxy, code)
    text = assemble(declarations(before), declarations(after), migrate_layout=True, execution=code,
                    migration_proxy=proxy)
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


def formulas(base):
    # Test arbitrary old layouts independently of the compiler's choice of
    # derived fields. The same physical words can violate different obligations.
    b = layout({}, ("x", 0), ("y", 1), ("value", 2))

    def derived(tree):
        a = replace(b, slots={"x": 0, "y": 1}, derived={"value": tree})
        return replace(a, proof=b.proof.replace(render_layout({}, b), render_layout({}, a)))

    x, y = ("scalar", "x"), ("scalar", "y")
    for op, why in [("div", "possible zero divisor"), ("sub", "possible underflow"),
                    ("add", "possible word overflow")]:
        model(derived((op, x, y)), b, why, reject="omega could not prove")
    model(derived(("div", x, ("lit", 5))), b, "constant divisor")
    model(derived(("sub", ("add", x, ("lit", 0)), x)), b, "defined subtraction")
    wide = replace(derived(x), wide={"x": 3})
    decline(lambda: auto_migration.runtime(wide, b), "one-word input")
    for name in ("value", "absent"):
        bad = replace(wide, derived={"value": ("scalar", name)})
        decline(lambda: auto_migration.runtime(bad, b), "invalid layout expression")

    def build(tag, source):
        folder = stage(base, tag, source, {})[0]
        return Artifact.read(folder / "source.hence", folder)

    raw = (ROOT / "examples/auto/Distribution.hence").read_bytes()
    a = build("computed", raw)
    ctor = b"  constructor() { earned = 0 fees = 0 }\n  invariant units"
    b = build("stored", raw.replace(b"  invariant units", ctor))
    assert set(a.derived) == {"earned", "fees"} and not b.derived
    model(a, b, "store two computed fields")
    code = auto_migration.runtime(a, b)
    assert code.count(b"\x60\x03") == 1
    model(a, b, "substitute a multiplier", bad_code=code.replace(b"\x60\x03", b"\x60\x02"),
          reject="omega could not prove")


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


ADDRESSES = (303, 301, 302)


def relay():
    for bad in (-1, 2**64 - 3, True):
        decline(lambda: auto_proxy.derive(301, 302, bad), "nonce space")
    for bad in (0, 10, 2**160):
        decline(lambda: auto_proxy.derive(301, bad, 0), "160-bit")
        decline(lambda: auto_proxy.derive(bad, 302, 0), "160-bit")
    decline(lambda: upgrade(None, None, None, None, migration_create=(301, 302, 0)), "requires --migration-init")
    decline(lambda: upgrade(None, None, None, None, migration_create=(301, 302, 0),
                            migration_proxy=ADDRESSES), "choose either")
    a, b = layout({}, ("x", 0)), layout({}, ("x", 1))
    code = auto_proxy.runtime(ADDRESSES, auto_migration.runtime(a, b))
    assert len(code) == 141
    model(a, b, "single word and version switch", proxy=ADDRESSES)
    source, dest = layout({"units": SIZE}), layout({"units": SIZE, "reserved": 2*SIZE})
    model(source, dest, "version switch with bank-only state", proxy=ADDRESSES)
    decline(lambda: auto_migration.runtime(source, dest), "at least one scalar write")
    version = auto_proxy.runtime(ADDRESSES, auto_migration.runtime(source, dest, proxy=ADDRESSES))
    assert version[auto_proxy.ENTRY:] == auto_proxy.COMMIT
    decline(lambda: auto_migration.trace(version[:-5]+b"\x00"+version[-4:], proxy=ADDRESSES),
            "version commit")
    model(layout({"rows": SIZE}, ("x", 0)), layout({"rows": SIZE}, ("x", 1)),
          "switch next to a bank", proxy=ADDRESSES)
    for bad in [(0, 301, 302), (303, 1, 302), (303, 303, 302), (303, 301, SIZE), (303, 301, 301)]:
        try:
            auto_proxy.runtime(bad, b"\x00")
        except ValueError:
            pass
        else:
            raise AssertionError("invalid proxy addresses accepted")
    for pc in (13, 27, 49, 86, 112, 126, -5, -2):
        bad = bytearray(code)
        bad[pc] ^= 1
        try:
            auto_migration.trace(bytes(bad), proxy=ADDRESSES)
        except ValueError:
            pass
        else:
            raise AssertionError("altered proxy header or commit accepted")
    # Check Lean independently of the prefix decoder. Only the version
    # constant in the image used by the execution proof is changed.
    body = str(list(code[auto_proxy.ENTRY:]))
    model(a, b, "store version zero", proxy=ADDRESSES,
          change=(body, body.replace("96, 1, 95, 25", "96, 0, 95, 25")),
          reject="Application type mismatch")
    model(a, b, "wrong source slot under authorization", proxy=ADDRESSES,
          bad_code=bytes.fromhex("5f6001546001555f5500"), reject="omega could not prove")
    # Ask only for the isolation witness. A reserved key cannot serve
    # even as a read-only input to a derived scalar.
    collision = ('methods := [{name := "upgrade", inputs := [], output := .unit, '
                 'mutability := .nonpayable, body := [], result := .lit 0}]')
    oversized = 'methods := [], errors := [⟨"TooLong", [.uint,.uint,.uint,.uint]⟩]'
    for fixture, reason in [
        (a.proof.replace(".direct 0", ".direct Proof.Account.Proxy.tag"), "unsolved goals"),
        (a.proof.replace(".direct 0", ".derived (fun s => s.current Proof.Account.Proxy.tag)"), "unsolved goals"),
        (a.proof.replace("methods := []", collision), "methodID m.canonical"),
        (a.proof.replace("methods := []", oversized), "Generated.spec.errors"),
    ]:
        check = ("import Hence.IR.Auto.MigrationProxy\n" + fixture +
                 "namespace Hence\nopen IR.Auto EVM\n" +
                 auto_proxy.isolated("Generated", Tactics(None)) +
                 "\nend Hence\n")
        proc = lake_build.run(ROOT, "env", "lean", "--trust=0", "--stdin", input=check,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        assert proc.returncode == 1 and reason in proc.stdout, proc.stdout
    print("Invalid addresses, guards, version bytes, slot aliases, selectors and error widths rejected", flush=True)


def proxy_chain(earlier, later):
    """Launch all three creation images. Exercise the genuine delegate paths."""
    import auto_tune
    with auto_tune.sandbox() as (rpc, _, _):
        admin, guest = rpc.call("eth_accounts")[:2]

        def deploy(code):
            _, addr, _ = auto_tune.send(rpc, {"from": admin, "gas": hex(2_000_000), "data": "0x" + code.hex()})
            return addr

        def selector(sig):
            return rpc.call("web3_sha3", "0x" + sig.encode().hex())[:10]

        first, second = deploy(earlier.creation), deploy(later.creation)
        addresses = tuple(int(addr, 16) for addr in (admin, first, second))
        proxy = auto_proxy.runtime(addresses, auto_migration.runtime(earlier, later))
        init = auto_proxy.creation(earlier, proxy)
        at = deploy(init)
        assert rpc.call("eth_getCode", at, "latest") == "0x" + proxy.hex()

        def tx(data, sender=admin, gas=150000, value=0):
            return {"from": sender, "to": at, "data": data, "gas": hex(gas), "value": hex(value)}

        def words(addr):
            return tuple(int(rpc.call("eth_getStorageAt", addr, f"0x{i:064x}", "latest"), 16)
                         for i in (0, 1, 2, auto_proxy.TAG))

        def price():
            return int(rpc.call("eth_call", tx(selector("price()")), "latest"), 16)

        def add(amount, count):
            data = selector("add(uint256,uint256)") + f"{amount:064x}{count:064x}"
            assert rpc.send(tx(data, sender=guest))["status"] == "0x1"

        def encoding(image, amount, count, tag):
            if image.packing:
                return amount + ((count - 1) << 112), 0, 0, tag
            return amount, count, (amount // count if "rate" in image.slots else 0), tag

        upgrade = selector("upgrade()")
        initial = (words(first), words(second))
        assert words(at) == initial[0] == encoding(earlier, 0, 1, 0)
        assert price() == 0
        add(123, 4)
        before = words(at)
        assert before == encoding(earlier, 123, 5, 0) and price() == 24
        # Exhaust gas on the version commit after all application stores,
        # including the extra zero-to-nonzero write for a materialized rate.
        extra = int("rate" in later.slots)
        low_gas = (60000 if earlier.packing else 40000) + 22000 * extra
        for opts in (dict(sender=guest), dict(value=1), dict(gas=low_gas)):
            receipt = rpc.send(tx(upgrade, **opts))
            assert receipt["status"] == "0x0" and words(at) == before and price() == 24
            if "gas" in opts:
                assert int(receipt["gasUsed"], 16) == opts["gas"]
                trace = rpc.call("debug_traceCall", tx(upgrade, **opts), "latest", {"disableStorage": True})
                stores = [step for step in trace["structLogs"] if step["op"] == "SSTORE"]
                assert len(stores) == 3 + extra and stores[-1]["pc"] == len(proxy) - 2, stores
                assert int(stores[-1]["stack"][-1], 16) == auto_proxy.TAG
        receipt = rpc.send(tx(upgrade + "fa11"))
        assert receipt["status"] == "0x1" and words(at) == encoding(later, 123, 5, 1) and price() == 24
        add(27, 1)
        assert rpc.send(tx(upgrade))["status"] == "0x0"
        assert words(at) == encoding(later, 150, 6, 1) and price() == 25
        assert (words(first), words(second)) == initial
        print("Owner-only proxy, init", len(init), "runtime", len(proxy), "bytes, upgrade gas",
              int(receipt["gasUsed"], 16), flush=True)


def proxy_policy(old, new, addresses=ADDRESSES):
    code = auto_proxy.runtime(addresses, auto_migration.runtime(old, new))
    return dict(migrate_layout=True, keep_behavior=True, migration_proxy=addresses, execution=code,
                deployment=auto_proxy.creation(old, code))


def bad_init(base, packed, plain):
    opts = proxy_policy(plain, packed)
    ctor = replace(plain, abi=[{"type": "constructor"}])
    for a, b, change, reason in [
        (ctor, packed, {}, "argument-free"), (plain, ctor, {}, "argument-free"),
        (plain, packed, dict(migration_proxy=None), "requires --migration-proxy"),
    ]:
        try:
            interface(a, b, **(opts | change))
        except ValueError as exc:
            assert reason in str(exc)
        else:
            raise AssertionError("unsupported proxy initialization")
    for init in (base / "runtime", base / "runtime" / "init.hex", base / "proof.trust.json"):
        try:
            upgrade(None, None, None, None, base / "proof", trust="native", migrate_layout=True,
                    migration_code=base / "runtime", migration_proxy=ADDRESSES, migration_init=init)
        except ValueError as exc:
            assert "separate paths" in str(exc)
        else:
            raise AssertionError("overlapping output paths")

    # Recreate the same runtime with a constructor that omits units = 1.
    # There is no proxy code mismatch. The missing store alone must fail.
    from inventory_boot import creation
    missing = creation({"slots": list(plain.slots), "initial": []}, plain.slots, opts["execution"], reject=79)
    assert missing != opts["deployment"]
    assignments = next(x for x in plain.proof.splitlines() if x.startswith("def assignments :"))
    layout = next(x for x in plain.proof.splitlines() if x.startswith("def layout :"))
    for bad in (missing, opts["deployment"][:-1] + b"\x01"):
        text = f"""import Hence.IR.Auto.MigrationDeploy
namespace Hence
open IR.Auto EVM
set_option maxRecDepth 6000
namespace Earlier
{assignments}
{layout}
end Earlier
def migrationCode : Bytes := {list(opts["execution"])}
{auto_proxy.initialization(bad, Tactics(None))}
end Hence
"""
        proc = lake_build.run(ROOT, "env", "lean", "--trust=0", "--stdin", input=text,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        assert proc.returncode == 1 and "Tactic `decide` proved" in proc.stdout, proc.stdout
    print("Rejected missing initial store, wrong deployed bytes, arguments and overlapping paths", flush=True)


def linked_proxy(old, new):
    opts = proxy_policy(old, new)
    proof = assemble(old, new, **opts)
    certify(old, new, proof, **opts)
    print("Verified three linked launches", len(opts["deployment"]), "init bytes", flush=True)
    # Independently pin the constructor even if the proof describes a
    # perfectly valid launch. Appending STOP changes the requested bytes.
    if old.packing:
        # Regenerate an otherwise exact certificate from the old bytes and a
        # changed administrator. Header equality must fail inside Lean even
        # when there is no independent Python assembly of the guard.
        changed = opts | dict(migration_proxy=(304, 301, 302))
        try:
            certify(old, new, assemble(old, new, **changed), **changed)
        except SystemExit as exc:
            assert all(x in str(exc) for x in ("Certificate.lean:", "relay.runtime = migrationCode")), exc
        else:
            raise AssertionError("regenerated proof bypassed guard equality")
        other = assemble(old, new, **proxy_policy(old, new, (304, 301, 302)))
        reason = "administrator"
    else:
        other = proof
        opts["deployment"] += b"\x00"
        reason = "initcode"
    try:
        certify(old, new, other, **opts)
    except SystemExit as exc:
        assert all(x in str(exc) for x in ("Request.lean:", "AutoUpgrade.verified", "mismatch")), exc
        print("Rejected substitution of proxy", reason, flush=True)
    else:
        raise AssertionError("unbound proxy " + reason)


def launches(base, linked, anvil):
    """Bind constructor CALLER, a bank endowment and three derived addresses."""
    from contextlib import nullcontext
    from auto_creation_gas import limit
    import auto_tune

    raw = b"""contract Founder {
  state admin: address
  entity Wallet(owner: address) { units: UInt }
  constructor() {
    admin = msg.sender
    let wallet = Wallet(msg.sender)
    wallet.units = 100
  }
  external view founder() = admin
  external view balanceOf(user: Wallet) = user.units
}
"""

    def build(tag, pins):
        folder = stage(base, tag, raw, pins)[0]
        return Artifact.read(folder / "source.hence", folder)

    old, new = build("founder", {}), build("moved", {"admin": 5})
    assert old.slots["admin"] == 0 and new.slots["admin"] == 5
    nonce = 128  # first RLP nonce with a length byte
    with (auto_tune.sandbox() if anvil else nullcontext((None, None, None))) as (rpc, _, _):
        if anvil:
            sender, admin = rpc.call("eth_accounts")[:2]
            caller, owner = int(sender, 16), int(admin, 16)
        else:
            caller, owner = 301, 303
        route, placement = auto_proxy.derive(owner, caller, nonce)
        target = placement[2]
        opts = proxy_policy(old, new, route) | dict(placement=placement)
        decline(lambda: auto_proxy.derive(target, caller, nonce), "Invalid CREATE")
        if anvil:
            rpc.call("anvil_setNonce", sender, hex(nonce))
            for addr, init, code in ((route[1], old.creation, old.runtime), (route[2], new.creation, new.runtime),
                                     (target, opts["deployment"], opts["execution"])):
                cap = limit(init, code)
                used, at, _ = auto_tune.send(rpc, {"from": sender, "data": "0x" + init.hex(), "gas": hex(cap)})
                assert used <= cap and int(at, 16) == addr
                assert rpc.call("eth_getCode", at, "latest") == "0x" + code.hex()

            def selector(sig):
                return rpc.call("web3_sha3", "0x" + sig.encode().hex())[:10]

            def view(sig, data=""):
                return int(rpc.call("eth_call", {"to": at, "data": selector(sig) + data}, "latest"), 16)

            def read():
                assert view("founder()") == caller
                assert view("balanceOf(address)", f"{caller:064x}") == 100
                assert view("balanceOf(address)", f"{owner:064x}") == 0
                return tuple(int(rpc.call("eth_getStorageAt", at, f"0x{i:064x}", "latest"), 16)
                             for i in (0, 5, auto_proxy.TAG))

            tx = {"to": at, "data": selector("upgrade()"), "gas": hex(150000)}
            assert read() == (caller, 0, 0)
            assert rpc.send(tx | {"from": sender})["status"] == "0x0" and read() == (caller, 0, 0)
            assert rpc.send(tx | {"from": admin})["status"] == "0x1" and read() == (0, caller, 1)
            print("Three CREATE addresses, caller grant and distinct administrator checked on Anvil", flush=True)

    if linked:
        proof = assemble(old, new, **opts)
        certify(old, new, proof, **opts)
        print("Verified deployment and upgrade for three derived addresses", flush=True)
        other = opts | dict(placement=(caller, nonce + 1, target))
        try:
            certify(old, new, proof, **other)
        except SystemExit as exc:
            assert all(x in str(exc) for x in ("Request.lean:", "AutoUpgrade.verified", "mismatch")), exc
            print("Rejected substitution of starting nonce", flush=True)
        else:
            raise AssertionError("unbound starting nonce")


def rates(base, linked, anvil):
    raw = (ROOT / "examples/auto/curves/Rate.hence").read_bytes()

    def build(tag, pins, source=raw):
        folder = stage(base, tag, source, pins)[0]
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
    bad_init(base, old, new)
    if anvil:
        chain(old, new)
        proxy_chain(old, new)
        proxy_chain(new, old)
    # Initializing the same logical rate explicitly keeps it in a physical
    # slot in the second version. Its migrated value must come from the old
    # snapshot, even if the target constructor happens to say zero.
    stored = build("quote", {}, raw.replace(b"units = 1 }", b"units = 1 rate = 0 }"))
    assert "rate" in old.derived and stored.slots["rate"] == 2
    if anvil:
        proxy_chain(old, stored)
    if linked:
        first, second = base / "packed", base / "quote"
        for check in (False, True):
            upgrade(first / "source.hence", first, second / "source.hence", second, base / "quote.lean",
                    check=check, migrate_layout=True, keep_behavior=True,
                    migration_code=base / "quote.hex", migration_init=base / "quote.init",
                    migration_create=(303, 301, 128))
    else:
        model(old, stored, "store a computed quotient from packed lanes", proxy=ADDRESSES)
    code = auto_migration.runtime(old, stored)
    p = code.rindex(b"\x60\x01\x01")
    model(old, stored, "wrong bias in denominator", proxy=ADDRESSES,
          bad_code=code[:p+1] + b"\x02" + code[p+2:], reject="omega could not prove")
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
    linked_proxy(old, new)
    linked_proxy(new, old)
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
    lake_build.build(*SUPPORT, "Hence.IR.Auto.Export", "Hence.IR.Auto.MigrationDeploy")
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp, lake_build.prebuilt_imports():
        corrupted()
        relay()
        banks()
        words()
        formulas(Path(tmp))
        rates(Path(tmp), args.linked, args.anvil)
        if args.linked or args.anvil:
            launches(Path(tmp), args.linked, args.anvil)
