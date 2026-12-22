"""Replay an Auto upgrade and corrupt the argument length of a new method."""
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_migration
import auto_upgrade
import lake_build
from proxy_runtime import Layout
from test_auto_packing import stage
from test_proxy_runtime import SMALL, NEXT
from verify_auto import WORK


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


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        test(Path(tmp))
