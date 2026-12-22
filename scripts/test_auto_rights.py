"""Check successful access to previous methods through an additive or storage-moving Auto upgrade."""
import argparse
import json
from contextlib import nullcontext
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import auto
import auto_proxy
import auto_reader
import auto_tune
import auto_upgrade
import lake_build
from proxy_runtime import Layout
import verify_auto
from test_hence import ROOT, run

SIZE = 1 << 160
SUPPLY = 10**24


def package(base, tag, raw, pinned=None):
    folder = base / tag
    folder.mkdir()
    parsed = verify_auto.parse(raw)
    auto.prepare(folder, raw, parsed, pinned=pinned)
    (_, _, _, manifest), _ = verify_auto._evidence(folder, raw, parsed, create=True, gas=True)
    (folder / "manifest.json").write_bytes(manifest)
    return folder


def exercise(base, rpc, controls, move):
    samples = ROOT / "examples/auto"
    if move:
        updated = (samples / "Shares.hence").read_bytes()
        first = package(base, "before", updated, {"supply": 0})
        pin = {"supply": 4}
    else:
        first = package(base, "before", (samples / "FixedUnits.hence").read_bytes())
        updated = (samples / "FixedUnitsV2.hence").read_bytes()
        pin = auto.previous(first)
    second = package(base, "after", updated, pin)
    sender, admin, nonce = "0xabcde", "0x12345", 128
    if rpc:
        sender, admin = rpc.call("eth_accounts")[:2]
        nonce = int(rpc.call("eth_getTransactionCount", sender, "latest"), 16)
    route, placement = auto_proxy.derive(int(admin, 16), int(sender, 16), nonce)
    target = placement[2]

    def upgrade(to, prefix=""):
        return ["upgrade", first / "source.hence", first, to / "source.hence", to,
                "--migrate-layout", "--migration-code", prefix + "proxy.hex",
                "--migration-init", prefix + "proxy.init.hex", "--out", prefix + "upgrade.lean",
                "--keep-behavior", "--funded"]

    creator = ["--migration-create", admin, sender, str(nonce)]
    run(base, *upgrade(second), success=False, contains="requires --migration-create")
    result = run(base, *upgrade(second), *creator, contains="Sufficient proxy frame gas")
    assert "Bounded relay" in result and "ignore trailing calldata" in result
    limits = {name: (int(a), int(b)) for name, a, b in
              re.findall(r"proxy  (\w+)  before (\d+)  after (\d+)", result)}
    quotes = {name: (int(budget), int(floor)) for name, budget, floor in
              re.findall(r"proxy  (\w+)  before \d+  after \d+  joint (\d+)  minimum left (\d+)", result)}
    widths = {m["name"]: 4 + 32 * len(m["inputs"]) for m in json.loads((first / "abi.json").read_text())
              if m["type"] == "function"}
    assert set(quotes) == set(limits) == set(widths), result
    assert quotes["transfer"] == ((54402, 754) if move else (56221, 782)), result
    for name, (budget, floor) in quotes.items():
        assert budget == max(limits[name])
        assert floor == auto_reader.minimum_left(widths[name], budget)
    if move:
        assert set(limits) == {"balanceOf", "transfer", "totalSupply", "mint", "burn"}, result
    else:
        assert set(limits) == {"balanceOf", "transfer"}, result
        a, b = (auto_upgrade.Artifact.read(folder / "source.hence", folder) for folder in (first, second))
        entry = Layout.propose(a.proxy_inputs(), b.proxy_inputs()).entry
        assert bytes.fromhex((base / "proxy.hex").read_text())[entry:] == auto_proxy.COMMIT
    print("Proved original operations under both layouts", limits, flush=True)
    checks = [(widths[name], budget, floor) for name, (budget, floor) in quotes.items()]
    depth(base, first, second, route, target, limits, move, checks)
    if rpc:
        deploy(rpc, sender, admin, first, second, route, target, base, limits, move)
    if controls:
        reject(base, first, second, route, placement, limits)
        changed = package(base, "changed", updated.replace(b"return true", b"return false"), pin)
        assert (changed / "abi.json").read_bytes() == (second / "abi.json").read_bytes()
        bad = run(base, *upgrade(changed, "bad-"), *creator, success=False,
                  contains="changed DSL body or result of transfer")
        assert "Retention.behavior" in bad and not list(base.glob("bad-*"))
        print("Rejected altered transfer with unchanged ABI and no partial outputs", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--move", action="store_true", help="use Shares and relocate the supply slot")
    parser.add_argument("--anvil", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory(dir=verify_auto.WORK) as folder:
        with auto_tune.sandbox() if args.anvil else nullcontext((None, None, None)) as (rpc, _, _):
            exercise(Path(folder), rpc, args.controls, args.move)


def depth(base, first, second, route, target, limits, move, checks):
    """Check both depth boundaries and a mixed series across transaction resets."""
    def code(path):
        return list(bytes.fromhex(path.read_text().strip().removeprefix("0x")))

    low, high = limits["transfer"]
    joint = max(low, high)
    floor = auto_reader.minimum_left(68, joint)
    supply = f"else if key = 4*v then {SUPPLY}" if move else ""
    script = base / "Depth.lean"
    script.write_text(f"""import Hence.IR.Auto.MigrationRights
open Hence Hence.World Hence.World.Execution
def initial (v depth : Nat) : State :=
  let code (a : Address) : Bytes :=
    if a.val = {target} then {code(base / "proxy.hex")}
    else if a.val = {route[1]} then {code(first / "runtime.hex")}
    else if a.val = {route[2]} then {code(second / "runtime.hex")}
    else []
  let cells (a : Address) (key : Nat) :=
    if a.val != {target} then 0
    else if key = EVM.modulus-1 then v
    {supply}
    else if key = 2^160 + 42 then {SUPPLY} else 0
  {{ledger := {{state := {{current := cells,original := cells}},code}},depth}}

def transfer (gas : Nat) : Frame :=
  let data := EVM.write 4 (EVM.methodID "transfer(address,uint256)") ++ EVM.write 32 99 ++ EVM.write 32 17
  ⟨{target},{target},42,0,data,gas,false⟩

def check (v depth gas : Nat) : Bool :=
  match run (initial v depth) (transfer gas) with
  | none => false
  | some out =>
    let ok := depth == 1023
    let post := out.pending.ledger.state
    out.exit == (if ok then Exit.returned (EVM.write 32 1) else Exit.reverted []) &&
      out.observed.map (·.kind) == (if ok then [Kind.delegateCall] else []) &&
      post.current {target} (2^160 + 42) == (if ok then {SUPPLY-17} else {SUPPLY}) &&
      post.current {target} (2^160 + 99) == (if ok then 17 else 0) &&
      post.logs.length == (if ok then {0 if move else 1} else 0)

def stable (v gas : Nat) (sig : String) (present : Bool) : Bool :=
  let data := EVM.write 4 (EVM.methodID sig) ++ EVM.write 32 42
  let j := initial v 0
  let f : Frame := ⟨{target},{target},42,0,data,gas,false⟩
  match run j f, run j {{f with data := data ++ List.replicate 4096 123}} with
  | some o, some extra =>
    o.exit == extra.exit && o.gasLeft == extra.gasLeft &&
    o.observed.map (·.frame.data) == extra.observed.map (·.frame.data) &&
    (gas != 20000 || (o.exit.success == present && o.observed.map (·.frame.data) == [data]))
  | _,_ => false

def lateFailure (v : Nat) : Bool :=
  let j := {{initial v 0 with warm := fun _ => true, warmSlot := fun _ _ => true}}
  let data := EVM.write 4 (EVM.methodID "balanceOf(address)") ++ EVM.write 32 42
  let f : Frame := ⟨{target},{target},42,0,data,100000,false⟩
  match run j f with
  | none => false
  | some baseline =>
    let cost := f.gas - baseline.gasLeft
    let expected := Exit.returned (EVM.write 32 {SUPPLY})
    match run j {{f with gas := cost}},run j {{f with gas := cost-1}} with
    | some ok, some short =>
      ok.exit == expected && short.exit == Exit.exception &&
      short.observed.map (·.exit) == [expected] && short.pending.ledger.state.current {target} (EVM.modulus-1) == v
    | _,_ => false

def mixed : Bool :=
  let upgrade : Frame := ⟨{target},{target},{route[0]},0,EVM.write 4 (EVM.methodID "upgrade()"),100000,false⟩
  let calls : List Invocation := [
    ⟨transfer {joint},none⟩,
    ⟨{{upgrade with sender := 42}},none⟩,
    ⟨{{upgrade with gas := 100}},some {{}}⟩,
    ⟨{{upgrade with readOnly := true}},none⟩,
    ⟨upgrade,none⟩,
    ⟨transfer {joint},some {{}}⟩,
    ⟨upgrade,none⟩,
    ⟨{{upgrade with data := []}},none⟩]
  match series calls (initial 0 0) with
  | none => false
  | some (outs,final) =>
    let cells := final.ledger.state.current {target}
    (outs.zip calls).all (fun (o,i) => !o.exit.success || i.frame.sender != 42 ||
      ({floor} == IR.Auto.proxyFloor 68 i.frame.gas && decide ({floor} ≤ o.gasLeft))) &&
    outs.map (·.exit.success) == [true,false,false,false,true,true,false,false] &&
      outs.map (fun o => o.pending.ledger.state.current {target} (EVM.modulus-1)) == [0,0,0,0,1,1,1,1] &&
      outs.map (fun o => o.pending.ledger.state.current {target} (2^160 + 99)) == [17,17,17,17,17,34,34,34] &&
      cells (2^160 + 42) == {SUPPLY-34} && cells 0 == 0 && cells 4 == {SUPPLY if move else 0} &&
      final.ledger.state.logs.length == {0 if move else 1}
#eval do
  for (width,gas,floor) in {list(checks)} do
    unless floor == IR.Auto.proxyFloor width gas do throw (IO.userError "incorrect quoted gas floor")
  unless mixed do throw (IO.userError "incorrect migration receipt or state in mixed series")
  for (v,gas) in [(0,{low}),(1,{high})] do
    for g in [4900,7500,20000] do
      unless stable v g "balanceOf(address)" true do throw (IO.userError "suffix changed a getter")
      if {str(not move).lower()} then
        unless stable v g "targetOf(address)" (v == 1) do throw (IO.userError "new getter width or epoch")
    unless lateFailure v do throw (IO.userError s!"unexpected relay on low gas, version {{v}}")
    for d in [1023,1024] do
      unless check v d gas do throw (IO.userError s!"version {{v}}, depth {{d}}")
""")
    lake_build.run(ROOT, "env", "lean", "--trust=0", str(script), check=True)
    print("Checked 4096 trailing bytes at equal frame gas on both epochs", flush=True)
    print("Both versions discarded a successful delegate return one gas below the relay cost", flush=True)
    print("Mixed receipts matched across two resets, four rejected upgrades and one activation", flush=True)
    print("Both epochs committed a transfer at depth 1023 and rolled back at depth 1024", flush=True)


def deploy(rpc, sender, admin, first, second, route, target, base, limits, move):
    def image(folder, file):
        return "0x" + (folder / file).read_text().strip().removeprefix("0x")

    def install(init, code):
        _, at, _ = auto_tune.send(rpc, {"from": sender, "data": init, "gas": hex(2_000_000)})
        assert rpc.call("eth_getCode", at, "latest") == code
        return at

    for package, address in zip((first, second), route[1:], strict=True):
        actual = install(image(package, "creation.hex"), image(package, "runtime.hex"))
        assert int(actual, 16) == address
    at = install(image(base, "proxy.init.hex"), image(base, "proxy.hex"))
    assert int(at, 16) == target
    _, _, alice, bob = rpc.call("eth_accounts")[:4]
    supply = SUPPLY
    balances = {sender: SUPPLY, admin: 0, alice: 0, bob: 0}
    goals = {owner: 0 for owner in balances}
    epoch = 0

    def digest(sig):
        return rpc.call("web3_sha3", "0x" + sig.encode().hex())

    def word(n):
        return f"{int(n, 16) if isinstance(n, str) else n:064x}"

    def tx(user, sig, *args, suffix=b"", joint=False):
        request = digest(sig)[:10] + "".join(map(word, args))
        data = bytes.fromhex(request[2:])
        intrinsic = 21000 + sum(16 if x else 4 for x in data + suffix)
        budget = limits.get(sig.partition("(")[0], (100000, 100000))
        gas = max(budget) if joint else budget[epoch]
        return {"to": at, "from": user, "gas": hex(intrinsic + gas), "data": request + suffix.hex()}

    def check_gas(request, receipt, width):
        data = bytes.fromhex(request["data"][2:])
        initial = int(request["gas"], 16)
        frame = initial - 21000 - sum(16 if x else 4 for x in data)
        # Receipts include refunds. The mixed World series above checks gas before refunds.
        actual = initial - int(receipt["gasUsed"], 16)
        assert actual >= auto_reader.minimum_left(width, frame), receipt

    def slot(i):
        return int(rpc.call("eth_getStorageAt", at, hex(i), "latest"), 16)

    def check():
        assert slot(auto_proxy.TAG) == epoch
        for owner, balance in balances.items():
            assert rpc.query(tx(owner, "balanceOf(address)", owner)) == (True, "0x" + word(balance))
            assert slot(SIZE + int(owner, 16)) == balance
            if move:
                continue
            assert slot(2 * SIZE + int(owner, 16)) == goals[owner]
            expected = (True, "0x" + word(goals[owner])) if epoch else (False, "0x")
            assert rpc.query(tx(owner, "targetOf(address)", owner)) == expected
            if owner == alice:
                assert rpc.query(tx(owner, "targetOf(address)", owner, suffix=b"t" * 4096)) == expected
        assert sum(balances.values()) == supply
        if move:
            assert slot(4 * epoch) == supply and slot(4 * (1 - epoch)) == 0
            assert rpc.query(tx(sender, "totalSupply()")) == (True, "0x" + word(supply))

    def issue(user, delta):
        nonlocal supply
        op = "mint" if delta > 0 else "burn"
        request = tx(user, op + "(uint256)", abs(delta), joint=(epoch == 0 and delta > 0))
        ok = balances[user] + delta >= 0 and supply + delta < 2**256
        assert rpc.query(request) == (ok, "0x")
        receipt = rpc.send(request)
        assert receipt["status"] == hex(int(ok))
        if ok:
            check_gas(request, receipt, 36)
            supply += delta
            balances[user] += delta
        check()

    def transfer(user, dst, n, suffix=b""):
        request = tx(user, "transfer(address,uint256)", dst, n, suffix=suffix)
        response = rpc.query(request)
        receipt = rpc.send(request)
        if balances[user] < n:
            error = "0x" if move else digest("InsufficientBalance(uint256)")[:10] + word(n)
            assert response == (False, error)
            assert receipt["status"] == "0x0" and receipt["logs"] == []
        else:
            assert response == (True, "0x" + word(1)) and receipt["status"] == "0x1"
            check_gas(request, receipt, 68)
            if move:
                assert receipt["logs"] == []
            else:
                log, = receipt["logs"]
                assert log["address"] == at and log["data"] == "0x" + word(n)
                assert log["topics"] == [digest("Transfer(address,address,uint256)"), "0x" + word(user), "0x" + word(dst)]
            balances[user] -= n
            balances[dst] += n
        check()

    check()
    transfer(sender, alice, 50)
    transfer(alice, bob, 17, b"\xcd" * 4096)
    transfer(bob, bob, 17)
    transfer(alice, bob, 34)
    if move:
        issue(alice, 77)
        issue(alice, -30)
        issue(bob, -18)
    assert rpc.send(tx(sender, "upgrade()"))["status"] == "0x0"
    check()
    assert rpc.send(tx(admin, "upgrade()"))["status"] == "0x1"
    epoch = 1
    check()
    if move:
        issue(alice, -60)
        issue(alice, 2**256 - supply)
        issue(alice, 2**256 - 1 - supply)
        issue(bob, 1)
    else:
        for owner, goal in ((alice, 37), (bob, 2**256-1)):
            assert rpc.send(tx(owner, "setTarget(uint256)", goal))["status"] == "0x1"
            goals[owner] = goal
    transfer(bob, alice, 12, b"\xaa" * 4096)
    transfer(alice, alice, 11)
    transfer(sender, bob, 0)
    transfer(bob, alice, 6)
    assert rpc.send(tx(admin, "upgrade()"))["status"] == "0x0"
    check()
    print("Anvil checked supply, balances, failure paths, suffixes and one-shot authorization", flush=True)


def reject(base, first, second, route, placement, limits):
    proof = (base / "upgrade.lean").read_text()
    before, after = limits["transfer"]
    exact = f'("transfer", {before}, {after})'
    assert proof.count(exact) == 1
    short = base / "Short.lean"
    short.write_text(proof.replace(exact, f'("transfer", {before}, {after-1})'))
    rejected = lake_build.run(ROOT, "env", "lean", "--trust=0", str(short), text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if rejected.returncode != 1 or "proxyQuotes" not in rejected.stdout or "is false" not in rejected.stdout:
        raise AssertionError("expected rejection of a reduced upgrade budget\n" + rejected.stdout)
    print("Rejected one-gas reduction of the new transfer budget", flush=True)
    a, b = (auto_upgrade.Artifact.read(folder / "source.hence", folder) for folder in (first, second))
    opts = dict(relay_layout=Layout.propose(a.proxy_inputs(), b.proxy_inputs()),
                migrate_layout=True, keep_behavior=True, migration_proxy=route, placement=placement,
                execution=bytes.fromhex((base / "proxy.hex").read_text()),
                deployment=bytes.fromhex((base / "proxy.init.hex").read_text()))
    weaker = auto_upgrade.assemble(a, b, **opts)
    try:
        auto_upgrade.certify(a, b, weaker, funded=True, **opts)
    except SystemExit as exc:
        assert all(s in str(exc) for s in ("Request.lean:", "AutoUpgrade.verified", "mismatch")), exc
    else:
        raise AssertionError("independent request accepted logical equality without availability")
    print("Independent binding rejected a weaker certificate", flush=True)


if __name__ == "__main__":
    main()
