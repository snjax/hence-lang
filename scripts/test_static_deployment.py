"""Static ABI arguments for both implementations and the migrating proxy."""
import argparse
from contextlib import nullcontext
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_migration
import auto_proxy
import auto_reader
import auto_tune
import auto_upgrade
from proxy_runtime import Layout
from test_auto_packing import decline, stage
from test_auto_reader import meter, underquote
from test_hence import ROOT, run


def encoded(args):
    return b"".join(n.to_bytes(32, "big") for n in args)


def deploy(rpc, sender, admin, nonce, route, target, a, b, code, init, inputs, bad, reader, quote):
    rpc.call("anvil_setNonce", sender, hex(nonce))
    for addr, prefix, rt, args in ((route[1], a.creation, a.runtime, inputs[0]),
                                   (route[2], b.creation, b.runtime, inputs[1]),
                                   (target, init, code, inputs[2])):
        data = "0x" + (prefix + encoded(args)).hex()
        _, at, output = auto_tune.send(rpc, {"from": sender, "data": data, "gas": hex(5_000_000)})
        assert output["result"] == "success" and int(at, 16) == addr
        assert rpc.call("eth_getCode", at, "latest") == "0x" + rt.hex()

    for suffix, value in bad:
        _, _, output = auto_tune.send(rpc, {"from": sender, "gas": hex(5_000_000),
                                           "data": "0x" + (init + suffix).hex(), "value": hex(value)})
        assert output["result"] == "revert" and output["output"] == "0x"

    def slot(i, addr=at):
        return int(rpc.call("eth_getStorageAt", addr, hex(i), "latest"), 16)

    def state(image):
        return {name: slot(i) for name, i in image.slots.items()}

    def balances():
        return [slot(2**160 + owner) for owner in inputs[2]]

    if a.banks:
        assert balances() == [40, 60]
    before = state(a)
    if "funds" in before:
        assert before == dict(admin=91, vault=92, funds=194, founder=int(sender, 16), rate=25)
    if "held" in before:
        assert before["held"] == (inputs[2][0] if a.parameterized else 15)

    if reader:
        _, client, result = auto_tune.send(rpc, {"from": sender, "gas": hex(300_000),
                                                "data": "0x" + reader.creation.hex()})
        assert result["result"] == "success"
        assert rpc.call("eth_getCode", client, "latest") == "0x" + reader.runtime.hex()
        sig = reader.abi[0]["name"] + "()"
        read = {"to": client, "data": rpc.call("web3_sha3", "0x" + sig.encode().hex())[:10]}
        expected = "0x" + encoded([before["held" if "held" in before else "funds"]]).hex()

        def verify(epoch):
            for suffix in ("", "cd" * 4096):
                request = read | {"data": read["data"] + suffix}
                if quote:
                    data = bytes.fromhex(request["data"][2:])
                    intrinsic = 21000 + sum(16 if x else 4 for x in data)
                    request["gas"] = hex(intrinsic + quote[epoch])
                assert rpc.call("eth_call", request, "latest") == expected

        verify(0)
    assert slot(auto_proxy.TAG) == 0
    call = {"to": at, "data": rpc.call("web3_sha3", "0x" + b"upgrade()".hex())[:10], "gas": hex(300_000)}
    assert rpc.send(call | {"from": sender})["status"] == "0x0"
    assert slot(auto_proxy.TAG) == 0 and state(a) == before
    assert rpc.send(call | {"from": admin})["status"] == "0x1"
    assert slot(auto_proxy.TAG) == 1 and state(b) == {k: before.get(k, 0) for k in b.slots}
    if reader:
        verify(1)
    if a.banks:
        assert balances() == [40, 60]


def check(base, first, second, inputs, rpc, linked, *, placed=True, bad=(), view=None, funded=False):
    name = first.name + "-" + second.name
    a, b = (auto_upgrade.Artifact.read(p / "source.hence", p) for p in (first, second))
    sender, admin = rpc.call("eth_accounts")[:2] if rpc else ("0xabcde", "0x12345")
    nonce = 128 + (int(rpc.call("eth_getTransactionCount", sender, "latest"), 16) if rpc else 0)
    route, placement = auto_proxy.derive(int(admin, 16), int(sender, 16), nonce)
    layout = Layout.propose(a.proxy_inputs(), b.proxy_inputs())
    code = layout.runtime(route, auto_migration.runtime(a, b, proxy=route))
    init = auto_proxy.creation(a, code, layout=layout)
    opts = dict(migrate_layout=True, migration_proxy=route, deployment=init,
                execution=code, placement=placement, relay_layout=layout)
    decline(lambda: auto_upgrade.interface(a, b, **opts, keep_behavior=True, funded=True), "argument-free")
    decline(lambda: auto_upgrade.interface(a, b, **(opts | dict(placement=None)), readers=(object(),)),
            "--migration-create")
    abi_only = funded or "funds" in a.slots
    options = {"keep_abi": True} if abi_only else {"keep_behavior": True}
    claim = opts | options | dict(placement=placement if placed else None)
    reader = quote = None
    if view:
        source, package = base / (name + ".hence"), base / name
        source.write_text(f"contract Client {{ external view {view}() via {a.contract['name']} certified }}\n")
        run(base, "build", source, package, "--at", f"0x{placement[2]:040x}", "--peer", first / "source.hence",
            "--peer-package", first, contains="Peer package matched")
        reader = auto_reader.Reader.read(source, package, a, placement[2], None)
        claim["readers"] = (reader,)
        if funded:
            claim["funded"] = True
            decline(lambda: auto_upgrade.interface(a, replace(b, fees=()), **claim), "built with --gas")
            [[(method, left, right)]] = auto_reader.schedule([reader], a, b)
            assert method == view
            quote = left, right
    expected = auto_upgrade.assemble(a, b, **claim)
    assert "StaticDeployment.certify" in expected
    assert ("StaticDeployment (some " in expected) == placed
    if linked or view:
        proxy, boot, proof = (base / (name + ext) for ext in (".hex", ".init.hex", ".lean"))
        address = (["--migration-create", admin, sender, str(nonce)] if placed else
                   ["--migration-proxy", *map(hex, route)])
        args = ["upgrade", first / "source.hence", first, second / "source.hence", second,
                "--migrate-layout", "--migration-code", proxy, "--migration-init", boot, "--out", proof,
                "--keep-abi" if abi_only else "--keep-behavior", *address]
        if view:
            args.extend(["--migration-reader", source, package])
        if funded:
            args.append("--funded")
            assert "StaticDeployment.withFunding" in expected and "verified : StaticFunded" in expected
        elif view:
            assert "StaticDeployment.withReaders" in expected and "verified : StaticReaders" in expected
            wrong = args.copy()
            wrong[wrong.index("--migration-create") + 3] = str(nonce + 1)
            run(base, *wrong, success=False, contains="differs from reconstruction")
            if view == "balance":
                # Retain the ABI while changing only the subscribed getter.
                raw = b.raw.replace(b"balance() = funds", b"balance() = rate")
                changed = stage(base, "Changed", raw, {})[0]
                wrong = args.copy()
                wrong[3:5] = [changed / "source.hence", changed]
                result = run(base, *wrong, success=False, contains="reader dependency changed or missing: balance")
                assert "Migration.supports" in result
        report = run(base, *args, contains="Append canonical ABI constructor arguments")
        assert ("  PROXY  (" in report) == a.parameterized
        assert proof.read_text() == expected
        assert proxy.read_text() == code.hex() + "\n" and boot.read_text() == init.hex() + "\n"
        if view:
            replay = run(base, *args, "--check", contains="Proved successful replies through both proxy versions")
            if funded:
                for output in (report, replay):
                    assert f"reader 1  {view}  before {left}  after {right}" in output
                    assert "Reader placement is outside this proof" in output
                if view == "heldNow":
                    assert right == left + 1
                    underquote(proof, view, quote)
                run(base, *args[:-1], "--check", success=False, contains="proof differs")
        if view and not funded:
            assumptions = package / "assumptions.json"
            assumptions.write_text(assumptions.read_text().replace('"argumentBytes": ', '"argumentBytes": 99'))
            run(base, *args, "--check", success=False, contains="reconstruction in assumptions.json")
        if not placed:
            run(base, *args, "--check", contains="Proved proxy initialization")
            # Change the SSTORE slot before the identical runtime suffix, then
            # also change the proof literal. Only the bytecode check can catch it.
            assert init[22:25] == b"\x60\x00\x55"
            wrong = init[:23] + b"\x01" + init[24:]
            boot.write_text(wrong.hex() + "\n")
            run(base, *args, "--check", success=False, contains="proof differs")
            proof.write_text(proof.read_text().replace(str(list(init)), str(list(wrong))))
            run(base, *args, "--check", success=False, contains="Parameter.checked")
    if rpc:
        suffix = encoded(inputs[2])
        invalid = list(bad) + [(suffix, 1)]
        if a.parameterized:
            invalid.extend([(suffix[:-1], 0), (suffix + b"\x00", 0)])
        deploy(rpc, sender, admin, nonce, route, placement[2], a, b, code, init, inputs, invalid, reader, quote)
    print(name, "checked", quote or "", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anvil", action="store_true")
    parser.add_argument("--linked", action="store_true", help="request and recheck full Lean deliveries")
    parser.add_argument("--readers", action="store_true", help="run two linked reader migrations and controls")
    parser.add_argument("--funded", action="store_true", help="check metered reader migrations in both epochs")
    args = parser.parse_args()
    with TemporaryDirectory() as directory, (auto_tune.sandbox() if args.anvil else nullcontext((None,))) as net:
        base = Path(directory)
        samples = ROOT / "examples/auto"

        def build(name, source=None):
            package = stage(base, name, source or (samples / (name + ".hence")).read_bytes(), {})[0]
            if args.funded:
                meter(package)
            return package

        def test(a, b, inputs, **kw):
            check(base, a, b, inputs, net[0], args.linked, **kw)

        initial = build("Initial")
        simple = (initial / "source.hence").read_bytes()
        closed = simple.replace(b"amount: UInt) { held = amount", b") { held = 15")
        if args.funded:
            # Moving held out of slot zero changes the reader's second budget.
            closed = closed.replace(b"state held:", b"state extra, held:")
        fixed = build("Fixed", closed)
        treasury = ([12, 13, 14], [31, 32, 33, 34], [91, 194, 92])
        if args.readers or args.funded:
            test(initial, fixed, ([11], [], [933]), view="heldNow", funded=args.funded)
            test(build("Treasury"), build("TreasuryV2"), treasury, view="balance", funded=args.funded)
            return
        test(initial, initial, ([11], [12], [2**256-1]), placed=False)
        test(initial, fixed, ([11], [], [0]))
        test(fixed, initial, ([], [11], []))
        test(build("Treasury"), build("TreasuryV2"), treasury,
             bad=[(encoded([2**160, 194, 92]), 0)])
        grant = build("Grant")
        test(grant, grant, ([13, 14], [15, 16], [91, 92]), bad=[(encoded([91, 91]), 0)])


if __name__ == "__main__":
    main()
