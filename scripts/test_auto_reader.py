"""Revalidate scalar readers through an Auto proxy upgrade and test stale evidence."""
import argparse
from contextlib import nullcontext
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_proxy
import auto_reader
import auto_upgrade
import auto_tune
from test_auto_packing import stage
from test_hence import ROOT, run


def deploy(rpc, sender, admin, first, second, route, target, proxy, readers):
    def image(folder, file):
        return "0x" + (folder / file).read_text().strip().removeprefix("0x")

    def install(init, code):
        _, at, _ = auto_tune.send(rpc, {"from": sender, "data": init, "gas": hex(2_000_000)})
        assert rpc.call("eth_getCode", at, "latest") == code
        return at

    def create(folder):
        return install(image(folder, "creation.hex"), image(folder, "runtime.hex"))

    assert int(create(first), 16) == route[1]
    assert int(create(second), 16) == route[2]
    at = install(image(proxy, "proxy.init.hex"), image(proxy, "proxy.hex"))
    assert int(at, 16) == target
    a, b = map(create, readers)

    def selector(sig):
        return rpc.call("web3_sha3", "0x" + sig.encode().hex())[:10]

    def read(addr, sig, data=""):
        return int(rpc.call("eth_call", {"to": addr, "data": selector(sig) + data}, "latest"), 16)

    def check(n, state):
        assert read(a, "available()") == 10000 - n
        for client in (a, b):
            assert read(client, "remaining(uint256)", f"{13:064x}") == 10000 - n - 13
            assert not rpc.query({"to": client, "from": sender, "gas": hex(300000),
                                  "data": selector("remaining(uint256)") + f"{10001:064x}"})[0]
        assert tuple(int(rpc.call("eth_getStorageAt", at, hex(i), "latest"), 16)
                     for i in (0, 4, auto_proxy.TAG)) == state

    tx = {"from": sender, "to": at, "data": selector("book(uint256)") + f"{41:064x}", "gas": hex(200000)}
    assert rpc.send(tx)["status"] == "0x1"
    check(41, (41, 0, 0))
    assert rpc.send(tx | {"from": admin, "data": selector("upgrade()")})["status"] == "0x1"
    check(41, (0, 41, 1))
    assert rpc.send(tx)["status"] == "0x1"
    check(82, (0, 82, 1))
    print("Anvil confirmed both readers, slot migration, failed subtractions and the next write", flush=True)


def incomplete(base, first, second, route, placement, applicants):
    """A genuine proof covering one reader cannot discharge a request for both."""
    a, b = (auto_upgrade.Artifact.read(folder / "source.hence", folder) for folder in (first, second))
    requested = tuple(auto_reader.Reader.read(src, folder, a, placement[2], None) for src, folder in applicants)
    proof = (base / "valid-upgrade.lean").read_text()
    code = bytes.fromhex((base / "valid-proxy.hex").read_text())
    init = bytes.fromhex((base / "valid-proxy.init.hex").read_text())
    try:
        auto_upgrade.certify(a, b, proof, migrate_layout=True, migration_proxy=route, execution=code,
                             deployment=init, placement=placement, readers=requested)
    except SystemExit as exc:
        assert all(s in str(exc) for s in ("Request.lean:", "AutoUpgrade.verified", "mismatch")), exc
    else:
        raise AssertionError("Independent request accepted an omitted reader")
    print("Independent binding rejected a producer proof omitting a requested reader", flush=True)


def exercise(base, rpc, controls):
    raw = (ROOT / "examples/static/Limits.hence").read_bytes()
    first = stage(base, "before", raw, {"held": 0})[0]
    second = stage(base, "after", raw.replace(b"return held + amount", b"return amount"), {"held": 4})[0]
    # Both standalone versions have identical ABIs. Only the reader's selected
    # methods must retain their implementations. book() may change.
    assert (first / "abi.json").read_bytes() == (second / "abi.json").read_bytes()
    sender, admin, nonce = "0xabcde", "0x12345", 128
    if rpc:
        sender, admin = rpc.call("eth_accounts")[:2]
        nonce = int(rpc.call("eth_getTransactionCount", sender, "latest"), 16)
    route, placement = auto_proxy.derive(int(admin, 16), int(sender, 16), nonce)
    target = placement[2]
    short = base / "One.hence"
    short.write_text("contract One { external view remaining(amount: UInt) via Limits certified }\n")
    applicants = [(ROOT / "examples/static/LimitsView.hence", base / "both"), (short, base / "one")]
    readers = []
    for source, package in applicants:
        run(base, "build", source, package, "--at", f"0x{target:040x}", "--peer", first / "source.hence",
            "--peer-package", first, contains="Peer package matched")
        readers.extend(["--migration-reader", source, package])

    def upgrade(to, prefix=""):
        return ["upgrade", first / "source.hence", first, to / "source.hence", to,
                "--migrate-layout", "--migration-code", prefix + "proxy.hex",
                "--migration-init", prefix + "proxy.init.hex", "--out", prefix + "upgrade.lean"]

    creator = ["--migration-create", admin, sender, str(nonce)]
    run(base, *upgrade(second), *readers, success=False, contains="requires --migration-create")
    run(base, *upgrade(second), *creator, *readers, contains="2 supplied reader")
    print("Verified both bytecode paths through the proxy and both active layouts", flush=True)
    if rpc:
        deploy(rpc, sender, admin, first, second, route, target, base, [p for _, p in applicants])
    if not controls:
        return

    bad = stage(base, "bad", raw.replace(b"available() = 10000", b"available() = 10001"), {"held": 4})[0]
    assert (first / "abi.json").read_bytes() == (bad / "abi.json").read_bytes()
    denied = upgrade(bad, "reject-")
    failure = run(base, *denied, *creator, *readers, success=False,
                  contains="reader dependency changed or missing: available")
    assert "Migration.supports" in failure
    # A caller that only depends on remaining() can still use this replacement.
    run(base, *upgrade(bad, "valid-"), *creator, *readers[3:], contains="1 supplied reader")
    print("The same changed view invalidated its own client and preserved an independent one", flush=True)
    incomplete(base, first, bad, route, placement, applicants)
    denied = upgrade(second, "reject-")
    run(base, *denied, *creator[:-1], str(nonce + 1), *readers, success=False, contains="runtime.hex")
    for name, data in (("runtime.hex", "00\n"), ("peer-runtime.hex", "0x00\n"), ("creation.hex", "00\n"),
                       ("Certificate.lean", "#eval IO.println 1\n"), ("abi.json", "[]")):
        path = base / "both" / name
        original = path.read_bytes()
        path.write_text(data)
        run(base, *denied, *creator, *readers, success=False,
            contains="ABI differs from the independent specification" if name == "abi.json" else name)
        path.write_bytes(original)
    assert not list(base.glob("reject-*"))
    print("Rejected wrong address, client and peer images, supplied proof and ABI without writing outputs", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anvil", action="store_true")
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, (auto_tune.sandbox() if args.anvil else nullcontext((None,))) as env:
        exercise(Path(tmp), env[0], args.controls)
