"""Drive the public pool module from a directory of DSL files outside the compiler."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from test_three_pool_rebuild import ROOT, SOURCE, mutate, check_change, images


def run(root, linked):
    source = root / SOURCE
    source.mkdir(parents=True)
    public = source / "Public.hence"
    rate = source / "ThreePool.hence"
    original = (ROOT / SOURCE / public.name).read_bytes()
    defaults = (ROOT / SOURCE / rate.name).read_bytes()
    package = root / "delivery"

    def cli(command, *, reject=None):
        args = [sys.executable, "-B", ROOT / "scripts/hence.py", command, source]
        if command != "explain":
            args.extend([package, "--trust", "native"])
        result = subprocess.run([*args, "--engine", "three-pool-linked"], cwd=root, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if reject:
            assert result.returncode and reject in result.stdout, result.stdout[-2000:]
            return
        assert result.returncode == 0, result.stdout[-3000:]
        if command == "explain":
            return result.stdout.split("Methods  ")[1].strip().split(", ")
        return json.loads(result.stdout.splitlines()[-1])

    # A directory with just Public.hence selects the default economics.
    public.write_bytes(original.replace(b"view fee()", b"view fee40()"))
    names = cli("explain")
    assert len(names) == 38 and "fee40" in names and "fee" not in names
    # Reuse the old name in the extension. Checking the extension against
    # the stock 38 methods would incorrectly report a duplicate selector.
    rate.write_bytes(defaults.replace(b"}", b"external view fee() = fee }"))
    assert cli("explain") == names + ["fee"]
    public.write_bytes(original)
    cli("explain", reject="duplicate")
    module = source / "Contract.lean"
    module.write_text("invalid")
    cli("explain", reject="local certified modules")
    module.unlink()
    rate.write_bytes(defaults)
    order = mutate(root, rename=True, reorder=True, extend=True)
    assert cli("explain") == order and len(order) == 40
    assert {p.name for p in source.iterdir()} == {public.name, rate.name}
    print("Checked a public module, a split ABI, duplicate rejection and an edited 40-method pool", flush=True)
    if not linked:
        return

    built = cli("build")
    assert built == cli("verify")
    for path in (public, rate):
        assert (package / path.name).read_bytes() == path.read_bytes()
    abi = json.loads((package / "abi.json").read_bytes())
    assert [r["name"] for r in abi if r["type"] == "function"] == order
    assert len([r for r in abi if r["type"] == "event"]) == 12
    check_change(images(ROOT), {k: bytes.fromhex((package / k).read_text()[2:])
                                for k in ("creation.hex", "runtime.hex")}, True, True)
    assert built["scope"] == "ThreePool.Linked+Lifetime+TotalWithChecks"
    # Same ABI, different economics. Replaying the prior package must fail.
    rule = public.read_bytes()
    changed = rule.replace(b"delay > 0", b"delay > 1")
    assert changed != rule
    public.write_bytes(changed)
    cli("verify", reject="Packaged DSL differs")
    print("Replayed the edited public module and rejected a stale delivery", flush=True)


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        run(Path(tmp), "--linked" in sys.argv)
