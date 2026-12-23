"""Replay Auto upgrades with new methods and retained multiword inputs."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import auto
import auto_migration
import auto_proxy
import auto_upgrade
import lake_build
import verify_auto
from proxy_runtime import Layout
from test_auto_packing import stage
from test_auto_rights import package
from test_hence import run
from test_proxy_runtime import SMALL, NEXT
from verify_auto import WORK


def versions(root):
    # One source, two physical layouts. Each package must determine its own
    # prices and proof even when the Lean parser only sees one input.
    source = lake_build.ROOT / "examples/auto/curves/Rate.hence"
    raw = source.read_bytes()
    data = verify_auto.parse(raw)
    packed, plain = root / "packed", root / "plain"
    for folder in (packed, plain):
        folder.mkdir()
        auto.prepare(folder, raw, data, pack=folder == packed)
        (_, _, _, manifest), _ = verify_auto._evidence(folder, raw, data, create=True, gas=True)
        (folder / "manifest.json").write_bytes(manifest)
    targets = set()
    with patch.object(verify_auto, "run", wraps=verify_auto.run) as calls, \
            patch.object(verify_auto, "dependencies", wraps=verify_auto.dependencies) as deps:
        a, b = auto_upgrade.read_pair(source, packed, plain / "source.hence", plain, targets=targets)
    jobs = [c.args for c in calls.call_args_list if "--run" in c.args]
    assert len(jobs) == 1 and jobs[0][-2] == "scripts/Auto.lean"
    deps.assert_called_once_with(*verify_auto.SUPPORT, "Hence.IR.Auto.Export")
    assert targets == {"Hence.IR.Auto.Fulfillment", "Hence.IR.Auto.CreationGas"}
    assert a.packing and not b.packing and a.fees != b.fees
    assert a.proof != b.proof and a.runtime != b.runtime
    a.contract["methods"].clear()
    assert b.contract["methods"]
    (plain / "AutoProof.lean").write_text(a.proof)
    try:
        auto_upgrade.read_pair(source, packed, source, plain, targets=set())
    except ValueError as exc:
        assert "proof differs" in str(exc), exc
    else:
        raise AssertionError("reused the first package instead of checking the second")


def test(root):
    def build(tag, raw, slot):
        source = root / (tag + ".hence")
        source.write_bytes(raw)
        package, *_ = stage(root, tag, raw, {"assets": slot})
        return source, package

    old = build("old", SMALL, 0)
    new = build("new", NEXT, 4)
    proxy = (303, 301, 302)
    args = dict(migrate_layout=True, keep_behavior=True, migration_proxy=proxy)
    path, image, boot = root / "Proof.lean", root / "relay.hex", root / "init.hex"
    auto_upgrade.upgrade(*old, *new, path, **args, migration_code=image, migration_init=boot)
    approved = path.read_text()
    assert "theorem verified : BoundedDeployment " in approved
    assert bytes.fromhex(boot.read_text()).endswith(bytes.fromhex(image.read_text()))

    # Shorten gain(uint256), introduced by the second version. The table
    # and emitted bytes agree with each other and with all old methods.
    # The independent check against Later.spec must still reject them.
    first, second = auto_upgrade.Artifact.read(*old), auto_upgrade.Artifact.read(*new)
    valid = Layout.propose(first.proxy_inputs(), second.proxy_inputs())
    assert valid.mode == "low" and valid.cells.count(36) == 1
    bad = Layout(valid.mode, bytes([4] * 32))
    body = auto_migration.runtime(first, second, proxy=proxy)
    runtime = bad.runtime(proxy, body)
    proof = auto_upgrade.assemble(first, second, **args, execution=runtime, relay_layout=bad)
    replay = lake_build.run(lake_build.ROOT, "env", "lean", "--trust=0", "--stdin",
                            input=proof, capture_output=True, text=True)
    assert replay.returncode == 1 and "BoundedABI.inputs" in replay.stdout, replay
    assert replay.stdout.count("error:") == 1, replay.stdout
    print("Verified a moved field and rejected a shortened request for a new method.")


def funded(root):
    # Move both words, reusing the old low slot for the high limb.
    source = lake_build.ROOT / "examples/auto/WideBid.hence"
    first = package(root, "bid", source.read_bytes(), {"accepted": 0})
    second = package(root, "moved", source.read_bytes(), {"accepted": 4})
    admin, sender, nonce = 0x12345, 0xabcde, 128
    _, (_, _, proxy) = auto_proxy.derive(admin, sender, nonce)
    reader, client = root / "Audit.hence", root / "client"
    reader.write_text("contract Audit { external view normalized() via WideBid certified }\n")
    run(root, "build", reader, client, "--at", f"0x{proxy:040x}", "--peer", source,
        "--peer-package", first, contains="Peer package matched")
    proof = root / "Bid.lean"
    result = run(root, "upgrade", source, first, source, second,
                 "--migrate-layout", "--keep-behavior", "--funded", "--out", proof,
                 "--migration-code", "bid.hex", "--migration-init", "bid.init.hex",
                 "--migration-create", hex(admin), hex(sender), str(nonce),
                 "--migration-reader", reader, client, contains="1 supplied reader")
    assert "theorem verified : ProxyClients " in proof.read_text()
    assert "proxy  quote  before 50108  after 50108  joint 50108  minimum left 687" in result, result
    print("Verified a method taking two tuples and its reader across a wide storage migration.")


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        versions(Path(tmp))
        test(Path(tmp))
        funded(Path(tmp))
