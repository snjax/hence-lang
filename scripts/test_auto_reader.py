"""Revalidate scalar readers through an Auto proxy upgrade and test stale evidence."""
import argparse
from contextlib import nullcontext
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import auto_proxy
import auto_reader
import auto_upgrade
import auto_tune
import lake_build
import verify_auto
from test_auto_packing import stage
from test_hence import ROOT, run


def depth(base, first, second, route, target, reader, proxy, limits):
    """Execute both bytecode images on either side of each call-depth boundary."""
    def code(path):
        return list(bytes.fromhex(path.read_text().strip().removeprefix("0x")))

    script = base / "Depth.lean"
    script.write_text(f"""import Hence.IR.Auto.MigrationReaderGas
open Hence Hence.World Hence.World.Execution
def check (v depth gas : Nat) : Bool :=
  let code (a : Address) : Bytes :=
    if a.val = 42 then {code(reader / "runtime.hex")}
    else if a.val = {target} then {code(proxy)}
    else if a.val = {route[1]} then {code(first / "runtime.hex")}
    else if a.val = {route[2]} then {code(second / "runtime.hex")}
    else []
  let cells (a : Address) (key : Nat) :=
    if a.val != {target} then 0
    else if key = EVM.modulus-1 then v
    else if key = 4*v then 41 else 0
  let j : State := {{ledger := {{state := {{current := cells,original := cells}},code}},depth}}
  let f : Frame := ⟨42,42,44,0,EVM.write 4 (EVM.methodID "remaining(uint256)") ++ EVM.write 32 13,gas,false⟩
  match run j f with
  | none => false
  | some out =>
    out.exit == (if depth = 1022 then Exit.returned (EVM.write 32 9946) else Exit.reverted []) &&
      out.observed.map (·.kind) == ([Kind.staticCall,.delegateCall].take (1024-depth))
#eval do
  for (v,gas) in [(0,{limits[0]}),(1,{limits[1]})] do
    for d in [1022,1023,1024] do
      unless check v d gas do throw (IO.userError s!"version {{v}}, depth {{d}}")
""")
    lake_build.run(ROOT, "env", "lean", "--trust=0", str(script), check=True)
    print("Both epochs succeeded at depth 1022, blocked DELEGATECALL at 1023 and STATICCALL at 1024", flush=True)


def underquote(base, limits):
    """Lower only the replacement budget in the genuine emitted certificate."""
    proof = (base / "upgrade.lean").read_text()
    before, after = limits[1, "remaining"]
    entry = f'("remaining", {before}, {after})'
    assert proof.count(entry) == 1
    path = base / "ShortBudget.lean"
    path.write_text(proof.replace(entry, f'("remaining", {before}, {after-1})'))
    check = lake_build.run(ROOT, "env", "lean", "--trust=0", str(path), text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if check.returncode != 1 or "Reader.quoteReader" not in check.stdout or "is false" not in check.stdout:
        raise AssertionError("expected Lean to reject a lower frame gas quote\n" + check.stdout)
    print("Rejected a one-gas change to the certified quote", flush=True)


def deploy(rpc, sender, admin, first, second, route, target, proxy, readers, limits):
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

    def read(addr, sig, epoch, data=""):
        request = selector(sig) + data
        intrinsic = 21000 + sum(16 if x else 4 for x in bytes.fromhex(request[2:]))
        fee = limits[(1 if addr == a else 2, sig.split("(")[0])][epoch]
        call = {"to": addr, "gas": hex(intrinsic + fee), "data": request}
        return int(rpc.call("eth_call", call, "latest"), 16)

    def check(n, state):
        assert read(a, "available()", state[-1]) == 10000 - n
        for client in (a, b):
            assert read(client, "remaining(uint256)", state[-1], f"{13:064x}") == 10000 - n - 13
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


def incomplete(base, first, second, route, placement, applicants, *, funded=False):
    """A genuine proof must still cover all requested readers and gas obligations."""
    a, b = (auto_upgrade.Artifact.read(folder / "source.hence", folder) for folder in (first, second))
    requested = tuple(auto_reader.Reader.read(src, folder, a, placement[2], None) for src, folder in applicants)
    proof = (base / "valid-upgrade.lean").read_text()
    code = bytes.fromhex((base / "valid-proxy.hex").read_text())
    init = bytes.fromhex((base / "valid-proxy.init.hex").read_text())
    try:
        auto_upgrade.certify(a, b, proof, migrate_layout=True, migration_proxy=route, execution=code,
                             deployment=init, placement=placement, readers=requested, funded=funded)
    except SystemExit as exc:
        assert all(s in str(exc) for s in ("Request.lean:", "AutoUpgrade.verified", "mismatch")), exc
    else:
        raise AssertionError("Independent request accepted weaker evidence")
    print("Independent binding rejected missing " + ("gas evidence" if funded else "reader"), flush=True)


def exercise(base, rpc, controls):
    raw = (ROOT / "examples/static/Limits.hence").read_bytes()
    first = stage(base, "before", raw, {"held": 0})[0]
    second = stage(base, "after", raw.replace(b"return held + amount", b"return amount"), {"held": 4})[0]

    def meter(folder):
        src = (folder / "source.hence").read_bytes()
        (_, _, _, manifest), _ = verify_auto._evidence(folder, src, verify_auto.parse(src), create=True, gas=True)
        (folder / "manifest.json").write_bytes(manifest)

    meter(first)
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
    run(base, *upgrade(second), *creator, "--funded", success=False, contains="requires --migration-reader")
    run(base, *upgrade(second), *creator, *readers, "--funded", success=False, contains="built with --gas")
    meter(second)
    result = run(base, *upgrade(second), *creator, *readers, "--funded", contains="2 supplied reader")
    limits = {(int(i), name): (int(a), int(b)) for i, name, a, b in
              re.findall(r"reader (\d+)  (\w+)  before (\d+)  after (\d+)", result)}
    assert set(limits) == {(1, "available"), (1, "remaining"), (2, "remaining")}, result
    assert limits[1, "remaining"] != limits[2, "remaining"]
    print("Verified both bytecode paths through the proxy and both active layouts", limits, flush=True)
    depth(base, first, second, route, target, applicants[0][1], base / "proxy.hex", limits[1, "remaining"])
    if rpc:
        deploy(rpc, sender, admin, first, second, route, target, base, [p for _, p in applicants], limits)
    if not controls:
        return

    underquote(base, limits)
    bad = stage(base, "bad", raw.replace(b"available() = 10000", b"available() = 10001"), {"held": 4})[0]
    assert (first / "abi.json").read_bytes() == (bad / "abi.json").read_bytes()
    meter(bad)
    denied = upgrade(bad, "reject-")
    failure = run(base, *denied, *creator, *readers, success=False,
                  contains="reader dependency changed or missing: available")
    assert "Migration.supports" in failure
    # A caller that only depends on remaining() can still use this replacement.
    run(base, *upgrade(bad, "valid-"), *creator, *readers[3:], contains="1 supplied reader")
    print("The same changed view invalidated its own client and preserved an independent one", flush=True)
    incomplete(base, first, bad, route, placement, applicants)
    incomplete(base, first, bad, route, placement, applicants[1:], funded=True)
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
