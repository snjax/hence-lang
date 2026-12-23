"""Revalidate scalar readers through an Auto proxy upgrade and test stale evidence."""
import argparse
from contextlib import ExitStack, nullcontext
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from unittest.mock import patch

import auto_proxy
import auto_reader
import auto_upgrade
import auto_tune
import lake_build
from proxy_runtime import Layout
import verify_auto
from test_auto_packing import decline, stage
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


def mixed(base, first, second, route, target, applicants, installs, limits, book):
    """Replay both readers and the migrated proxy across fresh and continued transactions."""
    def code(path):
        return list(bytes.fromhex(path.read_text().strip().removeprefix("0x")))

    left, right = (site for site, _ in installs)
    script = base / "Readers.lean"
    script.write_text(f"""import Hence.IR.Auto.MigrationClients
open Hence Hence.World Hence.World.Execution

def table (a : Address) : Bytes :=
  if a.val = {target} then {code(base / "proxy.hex")}
  else if a.val = {route[1]} then {code(first / "runtime.hex")}
  else if a.val = {route[2]} then {code(second / "runtime.hex")}
  else if a.val = {left} then {code(applicants[0][1] / "runtime.hex")}
  else if a.val = {right} then {code(applicants[1][1] / "runtime.hex")}
  else []

def check : Bool :=
  let proxy : Address := {target}
  let sig (s : String) := EVM.write 4 (EVM.methodID s)
  let call (a : Address) (data : Bytes) (gas : Nat) : Frame := ⟨a,a,42,0,data,gas,false⟩
  let tail := List.replicate 4096 123
  let book := call proxy (sig "book(uint256)" ++ EVM.write 32 41 ++ tail) {book}
  let upgrade := {{call proxy (sig "upgrade()") 100000 with sender := {route[0]}}}
  let rem (n : Nat) := sig "remaining(uint256)" ++ EVM.write 32 n
  let a := call {left} (rem 13 ++ tail) {max(limits[1, "remaining"])}
  let b := call {right} (rem 13 ++ tail) {max(limits[2, "remaining"])}
  let calls : List Invocation := [
    ⟨a,none⟩, ⟨book,none⟩, ⟨b,some {{}}⟩,
    ⟨{{a with data := []}},none⟩, ⟨{{b with gas := 1}},none⟩, ⟨upgrade,none⟩,
    ⟨{{a with data := rem 13 ++ [255]}},some {{}}⟩, ⟨{{b with data := rem 10001}},none⟩,
    ⟨upgrade,none⟩, ⟨book,some {{}}⟩, ⟨b,none⟩, ⟨a,none⟩]
  let initial : State := {{ledger := {{state := {{}},code := table}}}}
  match series calls initial with
  | none => false
  | some (outs,_) =>
    let value (o : Outcome) := if o.exit.success && (Calls.data o.exit).length == 32 then some (EVM.read 32 (Calls.data o.exit)) else none
    let slots (o : Outcome) :=
      let get := o.pending.ledger.state.current proxy
      (get 0,get 4,get (EVM.modulus-1))
    outs.map value == [some 9987,some 41,some 9946,none,none,none,some 9946,none,none,some 82,some 9905,some 9905] &&
      outs.map (·.exit.success) == [true,true,true,false,false,true,true,false,false,true,true,true] &&
      outs.map slots == ([(0,0,0)] ++ List.replicate 4 (41,0,0) ++ List.replicate 4 (0,41,1) ++
        List.replicate 3 (0,82,1)) &&
      (outs.zip calls).all fun (o,i) =>
        o.pending.depth == 0 && [proxy,{left},{right}].all (fun x => o.pending.ledger.code x == table x) &&
          (i.frame.owner == proxy || o.observed.all (·.frame.readOnly))
#eval do
  unless check do throw (IO.userError "unexpected mixed reader/proxy history")
""")
    lake_build.run(ROOT, "env", "lean", "--trust=0", str(script), check=True)
    print("Mixed history preserved both readers across malformed, low-gas and failed reads and a retry", flush=True)


def meter(folder):
    src = (folder / "source.hence").read_bytes()
    (_, _, _, manifest), _ = verify_auto._evidence(folder, src, verify_auto.parse(src), create=True, gas=True)
    (folder / "manifest.json").write_bytes(manifest)


def underquote(certificate, method, quote):
    """Lower only the replacement budget in the genuine emitted certificate."""
    proof = certificate.read_text()
    before, after = quote
    entry = f'("{method}", {before}, {after})'
    assert proof.count(entry) == 1
    path = certificate.with_name("ShortBudget.lean")
    path.write_text(proof.replace(entry, f'("{method}", {before}, {after-1})'))
    check = lake_build.run(ROOT, "env", "lean", "--trust=0", str(path), text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if check.returncode != 1 or "Reader.quoteReader" not in check.stdout or "is false" not in check.stdout:
        raise AssertionError("expected Lean to reject a lower frame gas quote\n" + check.stdout)
    print("Rejected a one-gas change to the certified quote", flush=True)


def check_sites(base, route, placement, installs):
    """Use the real derived sites. Placement must reject missing, duplicate, and changed rows."""
    sender, nonce, target = placement
    admin, first, second = route
    left, right = (site for site, _ in installs)
    script = base / "CheckSites.lean"
    claims = []
    for sites, owner, ok in (([left, right], admin, True), ([left, right + 1], admin, False),
                             ([right, left], admin, False), ([left, left], admin, False),
                             ([left], admin, False), ([left, right], left, False)):
        negation = "" if ok else "¬ "
        claims.append(f"""example : {negation}Migration.Placement {sites} [r,r] {sender} {nonce} {target}
    {owner} {first} {second} := by
  unfold Migration.Placement Hence.Proof.Bundle.Placed
  decide +kernel
""")
    script.write_text("""import Hence.IR.Auto.MigrationClients
open Hence.IR.Auto
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
def r : Migration.Reader := ⟨[],[],[],0,0⟩
""" + "".join(claims))
    lake_build.run(ROOT, "env", "lean", "--trust=0", str(script), check=True)
    print("Lean rejected changed, reordered, repeated, missing and administrative reader sites", flush=True)


def deploy(rpc, sender, admin, first, second, route, target, proxy, readers, limits, installs=()):
    def image(folder, file):
        return "0x" + (folder / file).read_text().strip().removeprefix("0x")

    def install(init, code, gas=2_000_000):
        used, at, _ = auto_tune.send(rpc, {"from": sender, "data": init, "gas": hex(gas)})
        assert used <= gas
        assert rpc.call("eth_getCode", at, "latest") == code
        return at

    def create(folder, gas=2_000_000):
        return install(image(folder, "creation.hex"), image(folder, "runtime.hex"), gas)

    assert int(create(first), 16) == route[1]
    assert int(create(second), 16) == route[2]
    at = install(image(proxy, "proxy.init.hex"), image(proxy, "proxy.hex"))
    assert int(at, 16) == target
    if installs:
        a, b = (create(folder, gas) for folder, (_, gas) in zip(readers, installs, strict=True))
        assert (int(a, 16), int(b, 16)) == tuple(x for x, _ in installs)
    else:
        a, b = map(create, readers)

    def selector(sig):
        return rpc.call("web3_sha3", "0x" + sig.encode().hex())[:10]

    def read(addr, sig, epoch, data=""):
        request = selector(sig) + data
        intrinsic = 21000 + sum(16 if x else 4 for x in bytes.fromhex(request[2:]))
        quote = limits[(1 if addr == a else 2, sig.split("(")[0])]
        fee = max(quote) if installs else quote[epoch]
        call = {"to": addr, "gas": hex(intrinsic + fee), "data": request}
        return int(rpc.call("eth_call", call, "latest"), 16)

    def check(n, state):
        assert read(a, "available()", state[-1]) == 10000 - n
        for client in (a, b):
            for suffix in ("", "cd" * 4096):
                assert read(client, "remaining(uint256)", state[-1], f"{13:064x}" + suffix) == 10000 - n - 13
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
                             relay_layout=Layout.propose(a.proxy_inputs(), b.proxy_inputs()),
                             deployment=init, placement=placement, readers=requested, funded=funded)
    except SystemExit as exc:
        assert all(s in str(exc) for s in ("Request.lean:", "AutoUpgrade.verified", "mismatch")), exc
    else:
        raise AssertionError("Independent request accepted weaker evidence")
    print("Independent binding rejected missing " + ("gas evidence" if funded else "reader"), flush=True)


def replay(base, first, second, applicants, creator, *, trust=None):
    """Check existing artifacts with all of their bytecode producers disabled."""
    proof, code, init = (base / f for f in ("upgrade.lean", "proxy.hex", "proxy.init.hex"))
    sidecar = base / "upgrade.lean.trust.json"
    args = first / "source.hence", first, second / "source.hence", second
    opts = dict(out=proof, migrate_layout=True, migration_code=code, migration_init=init,
                migration_create=creator, migration_readers=applicants, funded=True, keep_behavior=True)

    def verify(**changes):
        auto_upgrade.upgrade(*args, **(opts | dict(check=True, trust=trust) | changes))

    def snapshot():
        paths = [proof, code, init] + ([sidecar] if trust else [])
        return [(p.read_bytes(), p.stat().st_mtime_ns) for p in paths]

    with ExitStack() as stack:
        for fn in ("auto.prepare", "auto_migration.runtime", "auto_proxy.runtime", "auto_proxy.creation",
                   "auto_proxy.prefix", "proxy_runtime.Layout.runtime", "view_router.router", "checked.initcode"):
            stack.enter_context(patch(fn, side_effect=AssertionError("replay invoked " + fn)))
        before = snapshot()
        verify()
        assert snapshot() == before
        decline(lambda: verify(out=None), "--check requires --out")
        if trust:
            decline(lambda: verify(trust=None), "unexpected trust report")
            receipt = json.loads(sidecar.read_bytes())
            assert receipt["additional"]
            receipt["additional"] = []
            sidecar.write_bytes(verify_auto.obj(receipt))
            decline(verify, "trust report differs")
            sidecar.write_bytes(before[3][0])
            print("Rejected a matching proof hash with the native trust facts removed", flush=True)
            return
        decline(lambda: verify(funded=False), "proof differs")
        decline(lambda: verify(migration_readers=applicants[:-1]), "proof differs")
        admin, sender, nonce = creator
        decline(lambda: verify(migration_create=(admin ^ 1, sender, nonce)), "proof differs")
        for path in (code, init):
            data = path.read_bytes()
            path.write_bytes(b"00" + data[2:])
            assert path.read_bytes() != data
            decline(verify, "proof differs")
            path.write_bytes(data)
        code.write_bytes(before[1][0].rstrip())
        decline(verify, "expected canonical hex")
        code.write_bytes(before[1][0])
        link = base / "linked.lean"
        link.symlink_to(proof)
        decline(lambda: verify(out=link), "expected a regular file")
        marker = base / "marker"
        proof.write_text(proof.read_text() + f"\n#eval IO.FS.writeFile \"{marker}\" \"imported\"\n")
        decline(verify, "proof differs")
        assert not marker.exists()
        proof.write_bytes(before[0][0])
    print("Upgrade replay rejected changed gas policy, reader set, admin, bytes and proof", flush=True)
    native = base / "native"
    auto_upgrade.upgrade(*args, **(opts | dict(out=native / proof.name, migration_code=native / code.name,
                                             migration_init=native / init.name, trust="native")))
    replay(native, first, second, applicants, creator, trust="native")


def exercise(base, rpc, controls, history=False):
    raw = (ROOT / "examples/static/Limits.hence").read_bytes()
    first = stage(base, "before", raw, {"held": 0})[0]
    after = raw if history else raw.replace(b"return held + amount", b"return amount")
    second = stage(base, "after", after, {"held": 4})[0]

    meter(first)
    # Only the history mode requires retaining book() as well as the two views.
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
    extras = ("--keep-behavior",) if history else ()
    result = run(base, *upgrade(second), *creator, *readers, "--funded", *extras, contains="2 supplied reader")
    assert "Bounded relay" in result and "ignore trailing calldata" in result
    limits = {(int(i), name): (int(a), int(b)) for i, name, a, b in
              re.findall(r"reader (\d+)  (\w+)  before (\d+)  after (\d+)", result)}
    assert set(limits) == {(1, "available"), (1, "remaining"), (2, "remaining")}, result
    assert limits[1, "remaining"] != limits[2, "remaining"]
    print("Verified both bytecode paths through the proxy and both active layouts", limits, flush=True)
    depth(base, first, second, route, target, applicants[0][1], base / "proxy.hex", limits[1, "remaining"])
    installs = []
    if history:
        for n, i, site, gas in re.findall(r"nonce (\d+)  READER (\d+)  (0x[0-9a-f]+)  gas (\d+)", result):
            assert int(n) == nonce + 3 + len(installs) and int(i) == len(installs) + 1
            installs.append((int(site, 16), int(gas)))
        assert len(installs) == len(applicants) and "Reader placement is outside" not in result
        assert "direct calls to the proxy and these readers" in result
        book = int(re.search(r"proxy  book  before [0-9]+  after [0-9]+  joint ([0-9]+)", result)[1])
        mixed(base, first, second, route, target, applicants, installs, limits, book)
        for (i, name), (left, right) in limits.items():
            assert f"reader {i}  {name}  before {left}  after {right}  joint {max(left, right)}" in result
    if rpc:
        deploy(rpc, sender, admin, first, second, route, target, base, [p for _, p in applicants], limits, installs)
    if not controls:
        return

    if history:
        check_sites(base, route, placement, installs)
        replay(base, first, second, applicants, (int(admin, 16), int(sender, 16), nonce))
        run(base, *upgrade(second, "reject-"), *creator[:-1], str(2**64 - 5), *readers, "--funded",
            *extras, success=False, contains="needs nonce space for the supplied readers")
        assert not list(base.glob("reject-*"))
        return

    underquote(base / "upgrade.lean", "remaining", limits[1, "remaining"])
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
    parser.add_argument("--history", action="store_true", help="Check reader installation and post-prefix availability")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, (auto_tune.sandbox() if args.anvil else nullcontext((None,))) as env:
        exercise(Path(tmp), env[0], args.controls, args.history)
