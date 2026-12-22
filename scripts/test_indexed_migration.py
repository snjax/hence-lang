"""End-to-end indexed state migration, with optional Cancun proxy execution."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from test_hence import ROOT, run
from test_indexed_relation import REGISTRY


def request(folder, old, new, name, admin, *, native=False):
    code, proof = folder / (name + ".hex"), folder / (name + ".lean")
    args = ["migrate-indexed", old, new, "--indexed-relation", name, "--capacity", "2",
            "--migration-proxy", hex(admin), "0x12d", "0x12e", "--migration-code", code, "--out", proof]
    if native:
        args.extend(("--trust", "native"))
    return code, proof, args


def combined_imports():
    """The application and migration packages must coexist in one Lean environment."""
    from types import SimpleNamespace

    import auto_proxy
    import verify_auto
    from auto_batch import creation as batch_creation
    from inventory_boot import creation

    imports = ("Hence.IR.Auto.Relation.MigrationBatchDeploy", "Hence.IR.Auto.Relation.Mixed",
               "Hence.IR.Auto.Relation.MigrationSeries")
    verify_auto.dependencies(*imports)
    source = "".join(f"import {module}\n" for module in imports)
    proxy, (sender, nonce, address) = auto_proxy.derive(303, 301, 128)
    runtime = auto_proxy.runtime(proxy, bytes([0]))
    init = creation(dict(initial=[], slots=[]), {}, runtime, reject=79)
    bad = bytearray(init)
    bad[9] ^= 1
    # Keep the proxy and scalar write intact, but change the balance bank
    # targeted by the proxy constructor. The schedule must reject the image.
    data = verify_auto.parse((ROOT / "examples/fixed/Token.hence").read_bytes(), direct=True)

    def deploy(banks):
        return list(batch_creation(data, SimpleNamespace(slots={"supply": 0}, banks=banks, runtime=runtime)))

    valid = deploy(("balance",))
    altered = deploy(("extra", "balance"))
    assert valid != altered
    source += f"""
open Hence Hence.EVM Hence.IR.Auto
example : Migration.Boot ⟨[],[],[]⟩ [] {list(init)} {list(runtime)} :=
  Genesis.run (by decide +kernel) (by decide +kernel)
example : Genesis.checked ⟨[],[],[]⟩ (slot []) {list(bad)} {list(runtime)} = false := by decide +kernel
def schedule : Batch.Schedule := ⟨[⟨0, .arg 0⟩], [⟨1, .caller, .arg 0, []⟩], []⟩
example : Batch.checked {valid} {list(runtime)} [.uint] schedule = true := by decide +kernel
example : Batch.checked {altered} {list(runtime)} [.uint] schedule = false := by decide +kernel
example : EVM.Create.address {sender} {nonce+2} = {address} := by native_decide
example : EVM.Create.address {sender} {nonce+3} ≠ {address} := by native_decide
"""
    source += """
def mini : Hence.DSL.Contract :=
  {name := "Small", scalars := ["start", "next"], fields := ["left"], methods := []}
def slots : Layout := [("start",.direct 1), ("next",.direct 0), ("left",.bank (2^160))]
example : Relation.Placed mini slots (some [("start",1),("next",0)]) :=
  ⟨rfl, by decide, by decide, by decide, by decide, rfl⟩
example : ¬ Relation.Placed mini slots (some [("start",1),("next",1)]) := by
  intro h
  exact (by decide : ¬ [1,1].Nodup) h.2.2.2.1
example : ¬ Relation.Placed mini slots (some [("start",1),("absent",0)]) := by
  intro h
  exact Bool.false_ne_true h.2.1
example : Relation.confined slots = true := by decide +kernel
example : Relation.confined [("a",.bank (Relation.index 0 - 1))] = false := by decide +kernel
example : Relation.confined [("b",.direct (Relation.index 0))] = false := by decide +kernel
"""
    subprocess.run(["lake", "env", "lean", "--trust=0", "--stdin"], cwd=ROOT,
                   input=source, text=True, check=True)


def controls(folder):
    source = folder / "Registry.hence"
    source.write_bytes(REGISTRY)
    later = folder / "Later.hence"
    later.write_bytes(REGISTRY.replace(b"Registry", b"Rates"))
    code, proof, args = request(folder, source, later, "rate", 303)
    init = folder / "init.hex"
    run(folder, *args, "--migration-init", init, success=False, contains="requires both")
    run(folder, *args, "--migration-init", init, "--package", folder, success=False, contains="requires both")
    create = args.copy()
    i = create.index("--migration-proxy")
    create[i:i+4] = ["--migration-create", "0x12f", "0x12d", str(2**64-3)]
    run(folder, *create, success=False, contains="requires --migration-init")
    run(folder, *create, "--migration-init", init, "--package", folder, "--new-package", folder,
        success=False, contains="needs nonce space")
    for path in (code, proof, folder / "rate.lean.trust.json"):
        run(folder, *args, "--migration-init", path, "--package", folder, "--new-package", folder,
            success=False, contains="separate paths")
    assert not init.exists()
    run(folder, *args, "--new-capacity", "1", success=False, contains="capacity <=")
    run(folder, *args, "--new-capacity", str(2**95-1), success=False, contains="capacity <=")
    later.write_bytes(later.read_bytes().replace(b"rate(source, asset)", b"rate(asset, source)"))
    run(folder, *args, success=False, contains="Retention.behavior")
    assert not code.exists() and not proof.exists()
    later.write_bytes(REGISTRY.replace(b"Registry", b"Rates"))
    result = run(folder, *args, contains="capacity 2 to 2")
    assert "Ordinary proxy calls are outside this proof" in result
    saved = proof.read_bytes()
    assert not (folder / "rate.lean.trust.json").exists()
    assert len(bytes.fromhex(code.read_text())) == 133 + 46
    run(folder, *args, "--check", "--new-capacity", "3", success=False, contains="proof differs")
    marker = folder / "executed"
    proof.write_bytes(saved + f'#eval IO.FS.writeFile "{marker}" "unsafe"\n'.encode())
    run(folder, *args, "--check", success=False, contains="proof differs")
    assert not marker.exists()
    proof.write_bytes(saved)
    # Changing the whole linked address in an internally consistent proof and
    # code must not satisfy the independently requested proxy configuration.
    raw = bytes.fromhex(code.read_text())
    altered = raw.replace((303).to_bytes(20), (304).to_bytes(20))
    assert altered != raw
    code.write_text(altered.hex() + "\n")
    proof.write_bytes(saved.replace(str(list(raw)).encode(), str(list(altered)).encode()))
    run(folder, *args, "--check", success=False, contains="Migration.Admin.check")
    print("Strict proxy commit checked. Rejected reversed key order, shrink, edited proof and admin.", flush=True)


def token(folder, admin):
    old = ROOT / "examples/fixed/Token.hence"
    later = folder / "Next.hence"
    later.write_bytes(old.read_bytes().replace(b"state supply:", b"state counter: UInt\n  state supply:"))
    code, proof, args = request(folder, old, later, "limit", admin, native=True)
    args.extend(("--new-capacity", "4"))
    run(folder, *args, contains="Requires zero storage")
    report = folder / "limit.lean.trust.json"
    inputs = {p: p.read_bytes() for p in (report, proof, code)}
    assert json.loads(inputs[report])["additional"]
    run(folder, *args, "--check", contains="Verified existing indexed migration")
    assert {p: p.read_bytes() for p in inputs} == inputs
    later.write_bytes(later.read_bytes().replace(b"limit(owner, spender)", b"limit(spender, owner)"))
    run(folder, *args, "--check", success=False, contains="proof differs")
    print("Rechecked supply move, balance bank, allowance debits and capacity increase with native policy.", flush=True)
    return inputs[code].decode().strip()


def forwarding(new, first, second, code, init, proxy, placement, *, batch=False):
    """Exercise both implementations in actual proxy storage on a private Anvil."""
    from verify_auto import parse
    from auto_tune import GAS, sandbox
    parsed = parse(new.read_bytes(), direct=True)
    selectors = {m["name"]: tag for m, tag in zip(parsed["ast"]["contract"]["methods"],
                                                  parsed["selectors"], strict=True)}
    selectors["upgrade"] = 0xd55ec697
    from auto_tune import send
    sender, nonce, target = placement
    with sandbox() as (rpc, *_):
        accounts = rpc.call("eth_accounts")
        other, creator = accounts[-2:]
        admin = user = next(a for a in accounts if int(a, 16) == proxy[0])
        assert int(creator, 16) == sender
        assert int(rpc.call("eth_getTransactionCount", creator, "latest"), 16) == nonce
        images = [(p / "creation.hex", p / "runtime.hex") for p in (first, second)] + [(init, code)]
        args = (2**256-1, 0, 100) if batch else (None,) * 3
        for (creation, runtime), expected, argument in zip(images, (*proxy[1:], target), args, strict=True):
            data = bytes.fromhex(creation.read_text().strip().removeprefix("0x"))
            if argument is not None:
                data += argument.to_bytes(32, "big")
            expected_code = bytes.fromhex(runtime.read_text().strip().removeprefix("0x"))
            _, addr, rec = send(rpc, {"data": "0x" + data.hex(), "gas": hex(GAS), "from": creator})
            assert rec["result"] == "success" and int(addr, 16) == expected
            assert rec["output"] == "0x" + expected_code.hex()

        def tx(sender, name, *args):
            data = f'0x{selectors[name]:08x}' + ''.join(
                f"{int(x,16) if isinstance(x,str) else x:064x}" for x in args)
            return {"to": addr, "from": sender, "gas": hex(GAS), "data": data}

        def read(sender, name, *args):
            ok, reply = rpc.query(tx(sender, name, *args))
            return int(reply, 16) if ok else None

        def suffix(sender, name, *args):
            # Match proxy entry gas after the Cancun intrinsic charge.
            call = tx(sender, name, *args)
            payload = bytes.fromhex(call["data"][2:])
            tail = bytes([0x5b]) * 4096
            entry = 11500

            def probe(data):
                intrinsic = 21000 + len(data) * 16 - data.count(0) * 12
                return rpc.query(dict(call, gas=hex(entry + intrinsic), data="0x" + data.hex()))

            expected = probe(payload)
            assert expected[0] and probe(payload + tail) == expected, name

        if batch:
            spender = next(a for a in accounts if a not in (admin, other, creator))

            def state():
                return (read(other, "totalSupply"), read(other, "balanceOf", creator),
                        read(other, "balanceOf", other), read(other, "allowance", creator, spender))

            def write(sender, method, *args, ok=True):
                receipt = rpc.send(tx(sender, method, *args))
                assert receipt["status"] == hex(int(ok))

            assert state() == (100, 100, 0, 0)
            write(creator, "approve", spender, 50)
            write(spender, "transferFrom", creator, other, 30)
            assert state() == (100, 70, 30, 20)
            write(spender, "upgrade", ok=False)
            # A valid caller with too little gas also leaves the prior decoder active.
            assert rpc.send(dict(tx(admin, "upgrade"), gas=hex(26000)))["status"] == "0x0"
            assert state() == (100, 70, 30, 20)
            suffix(other, "allowance", creator, spender)
            assert read(other, "count") is None
            write(admin, "upgrade")
            suffix(other, "allowance", creator, spender)
            suffix(other, "count")
            assert read(other, "count") == 0 and state() == (100, 70, 30, 20)
            write(spender, "transferFrom", creator, other, 21, ok=False)
            assert state() == (100, 70, 30, 20)
            write(spender, "transferFrom", creator, other, 20)
            assert state() == (100, 50, 50, 0)
            write(admin, "upgrade", ok=False)
            assert read(other, "count") == 0 and state() == (100, 50, 50, 0)
            print("Checked distinct constructor tuples, relocated supply, balances and approvals.", flush=True)
            return

        def check_calls():
            query = tx(other, "grantedToMe", user)
            ok, data = rpc.query(query)
            assert ok and int(data, 16) == maximum
            suffix(other, "grantedToMe", user)
            for bad in ("0x", "0x010203", "0xdeadbeef", query["data"][:-2],
                        query["data"][:10] + "01" + query["data"][12:]):
                assert not rpc.query(dict(query, data=bad))[0]
            revoke = tx(user, "revoke", other)
            assert rpc.send(dict(revoke, gas=hex(26000)))["status"] == "0x0"
            assert read(other, "grantedToMe", user) == maximum

        assert read(other, "grantedToMe", user) == 0
        assert rpc.send(tx(other, "upgrade"))["status"] == "0x0"
        maximum = 2**256-1
        assert rpc.send(tx(user, "authorize", maximum, other))["status"] == "0x1"
        assert rpc.send(tx(other, "authorize", 21, user))["status"] == "0x1"
        assert rpc.send(tx(user, "redeem", other, 4))["status"] == "0x1"
        check_calls()
        assert read(other, "mirrored", other, user) is None
        assert rpc.send(tx(admin, "upgrade"))["status"] == "0x1"
        check_calls()
        suffix(other, "mirrored", other, user)
        assert read(other, "mirrored", other, user) == maximum
        assert read(other, "mirrored", user, other) == 17
        assert rpc.send(tx(user, "redeem", other, 18))["status"] == "0x0"
        assert rpc.send(tx(user, "draw", other, 16))["status"] == "0x1"
        assert read(user, "grantedToMe", other) == 1
        assert rpc.send(tx(other, "draw", user, 42))["status"] == "0x1"
        assert read(other, "grantedToMe", user) == maximum
        assert rpc.send(tx(user, "revoke", other))["status"] == "0x1"
        assert read(other, "remaining", user, other) == 0
        assert rpc.send(tx(admin, "upgrade"))["status"] == "0x0"
        print("Checked three CREATE transactions and Cancun proxy forwarding before and after upgrade, including debits and revocation.", flush=True)


def proxy_series(folder, first, second, code, proxy, target, *, batch):
    """Check mixed same-transaction and fresh-transaction receipts on the delivered images."""
    import lake_build

    def image(path):
        return list(bytes.fromhex(path.read_text().strip().removeprefix("0x")))

    def data(signature, *words):
        return " ++ ".join([f'EVM.write 4 (EVM.methodID "{signature}")'] + [f"EVM.write 32 {x}" for x in words])

    width_test = ""
    if batch:
        # count() is new and is the only selector using cell zero. Change
        # both the table and its PUSH32, so the relay code still matches.
        bad = image(code)
        assert bad[17:19] == [0x7F, 4]
        bad[18] = 36
        old = list((ROOT / "examples/fixed/Token.hence").read_bytes())
        new = list((folder / "Extended.hence").read_bytes())
        width_test = f"""
namespace Altered
def cfg : Proof.Account.Proxy.Config := ⟨{proxy[0]}, {proxy[1]}, {proxy[2]}, true⟩
def wrong : IR.Auto.ProxyWidths.Table := ⟨.high, {bad[18:50]}⟩
def rejectedBySecond : Bool :=
  match IR.Auto.Version.decoded true {old}, IR.Auto.Version.decoded true {new} with
  | some a, some b =>
    let check := IR.Auto.BoundedABI.check cfg wrong false {bad} a.contract
    check a.contract && !(check b.contract)
  | _, _ => false
#eval do
  unless rejectedBySecond do
    throw (IO.userError "expected only the second ABI to reject the altered relay")
end Altered
"""
        seed = "if _key = 0 ∨ _key = 2^160 + 42 then 100 else 0"
        final = f"final.ledger.state.current {target} 1 == 100 && final.ledger.state.current {target} (2^160 + 51) == 50"
        grant = data("approve(address,uint256)", 99, 50)
        debit = ("transferFrom(address,address,uint256)", 42, 51)
        getter = data("allowance(address,address)", 42, 99)
        added = data("count()")
    else:
        seed = "0"
        final = "permission final == 0"
        grant = data("authorize(uint256,address)", 50, 99)
        debit = ("redeem(address,uint256)", 42)
        getter = data("remaining(address,address)", 42, 99)
        added = data("mirrored(address,address)", 99, 42)
    # Cold calls exercise the index edits. A warmed read isolates the
    # relay return path from the more expensive storage and call costs.
    script = folder / "Series.lean"
    script.write_text(f"""import Hence.IR.Auto.Relation.MigrationSeries
open Hence Hence.World Hence.World.Execution
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
{width_test}
def initial : State :=
  let code (a : Address) : Bytes :=
    if a.val = {target} then {image(code)}
    else if a.val = {proxy[1]} then {image(first / "runtime.hex")}
    else if a.val = {proxy[2]} then {image(second / "runtime.hex")}
    else []
  let cells (a : Address) (_key : Nat) :=
    if a.val != {target} then 0 else {seed}
  {{ledger := {{state := {{current := cells, original := cells}}, code}}}}

def frame (sender : Address) (data : Bytes) : Frame :=
  ⟨{target},{target},sender,0,data,300000,false⟩

def permission (j : State) : Nat :=
  IR.Auto.Relation.read (j.ledger.state.current {target}) 42 99

def relay (j : State) (input : Bytes) (value : Nat) : Bool :=
  let j := {{j with warm := fun _ => true, warmSlot := fun _ _ => true}}
  let f := frame 42 input
  match run j f with
  | none => false
  | some baseline =>
    let cost := f.gas - baseline.gasLeft
    let expected := Exit.returned (EVM.write 32 value)
    [input, input ++ List.replicate 4096 91].all fun data =>
      match run j {{f with data, gas := cost}},run j {{f with data, gas := cost - 1}} with
      | some ok, some short =>
        ok.exit == expected && ok.gasLeft == 0 && short.exit == Exit.exception &&
        ok.observed.map (·.frame.data) == [input] &&
        short.observed.map (·.exit) == [expected] && permission short.pending == permission j
      | _,_ => false

def check : Bool :=
  let up := frame {proxy[0]} (EVM.write 4 (EVM.methodID "upgrade()"))
  let calls : List Invocation := [
    ⟨frame 42 ({grant}), none⟩,
    ⟨frame 99 ({data(*debit, 30)}), none⟩,
    ⟨{{up with sender := 42}},none⟩,
    ⟨{{up with gas := 100}},some {{}}⟩,
    ⟨{{up with readOnly := true}},none⟩,
    ⟨up,none⟩,
    ⟨frame 99 ({data(*debit, 21)}), some {{}}⟩,
    ⟨frame 99 ({data(*debit, 20)}), none⟩,
    ⟨up,none⟩,
    ⟨frame 42 [],none⟩]
  match series calls initial with
  | none => false
  | some (outs,final) =>
    outs.map (·.exit.success) == [true,true,false,false,false,true,false,true,false,false] &&
    outs.map (fun o => o.pending.ledger.state.current {target} (EVM.modulus-1)) ==
      [0,0,0,0,0,1,1,1,1,1] &&
    outs.map (fun o => permission o.pending) == [50,20,20,20,20,20,20,0,0,0] &&
    ([1,5].all fun n => (outs[n]?).any fun o => relay o.pending ({getter}) 20) &&
    ((outs[5]?).any fun o => relay o.pending ({added}) {0 if batch else 20}) &&
    {final}
#eval do
  unless check do throw (IO.userError "unexpected indexed proxy series")
""")
    lake_build.run(ROOT, "env", "lean", "--trust=0", str(script), check=True)
    print("Checked ten receipts, both versions and a new method at the gas boundary with a 4096-byte suffix.", flush=True)


def histories(folder, anvil, *, batch=False):
    """Check both packages against their own source and the same migration."""
    new = folder / "Extended.hence"
    first, second = folder / "first", folder / "second"
    if batch:
        old, name = ROOT / "examples/fixed/Token.hence", "limit"
        new.write_text(old.read_text()
                       .replace("state supply:", "state counter: UInt\n  state supply:")
                       .replace("supply = initial", "counter = 0\n    supply = initial")
                       .replace("external view totalSupply", "external view count() = counter\n  external view totalSupply"))
    else:
        old, name = ROOT / "examples/auto/Limits.hence", "quota"
        new.write_bytes(old.read_bytes().rsplit(b"}", 1)[0] +
                        b"  external view mirrored(user: Member, peer: Member) = quota(peer, user)\n}\n")
    for source, dest in ((old, first), (new, second)):
        run(folder, "build", source, dest, "--engine", "auto", "--trust", "native", contains="Verified ")
    if batch:
        assert json.loads((first / "plan.json").read_bytes())["slots"] == {"supply": 0}
        assert json.loads((second / "plan.json").read_bytes())["slots"] == {"counter": 0, "supply": 1}
    code, proof, args = request(folder, old, new, name, 303, native=True)
    run(folder, *args, "--package", first, success=False, contains="packages require capacity")
    args[args.index("--capacity")+1] = str(2**95-2)
    run(folder, *args, "--package", second, success=False, contains="source mismatch")
    run(folder, *args, "--new-package", first, success=False, contains="source mismatch")
    if batch:
        plan = second / "plan.json"
        saved = plan.read_bytes()
        altered = json.loads(saved)
        altered["slots"]["supply"] = altered["slots"]["counter"]
        try:
            plan.write_text(json.dumps(altered, indent=2, sort_keys=True) + "\n")
            run(folder, *args, "--new-package", second, success=False, contains="distinct slot")
        finally:
            plan.write_bytes(saved)
    run(folder, *args, "--package", first, "--out", first / "proof.lean", success=False,
        contains="outside the input packages")
    assert not code.exists() and not proof.exists()
    args.extend(("--package", first, "--new-package", second))
    import auto_proxy
    admin, sender, nonce = 303, 301, 128
    if anvil:
        from auto_tune import sandbox
        with sandbox() as (rpc, *_):
            who, _, creator = rpc.call("eth_accounts")[-3:]
            admin, sender = int(who, 16), int(creator, 16)
            nonce = int(rpc.call("eth_getTransactionCount", creator, "latest"), 16)
    proxy, placement = auto_proxy.derive(admin, sender, nonce)
    init = folder / "proxy.init.hex"
    i = args.index("--migration-proxy")
    args[i:i+4] = ["--migration-create", hex(admin), hex(sender), str(nonce)]
    run(folder, *args, "--migration-init", first / "init.hex", success=False, contains="outside the input packages")
    args.extend(("--migration-init", init))
    reversed_args = args.copy()
    reversed_args[args.index("--package") + 1] = second
    reversed_args[args.index("--new-package") + 1] = first
    run(folder, *reversed_args, success=False, contains="source mismatch")
    result = run(folder, *args, contains="Verified proxy upgrade()")
    assert "Verified all three constructors" in result
    extra = 40 if batch else 46
    assert f"Length lookup adds {extra} gas" in result
    line = "Verified consecutive CREATE addresses " + " ".join(f"0x{x:040x}" for x in (*proxy[1:], placement[2]))
    assert line in result
    assert result.count("direct deployment, runtime and storage history") == 2
    assert "both runtime histories connected" in result
    assert "Verified proxy forwarding" in result
    assert "Verified all finite direct proxy call histories" in result
    report = json.loads((folder / f"{name}.lean.trust.json").read_bytes())
    for prefix in ("EarlierPackage", "LaterPackage", "IndexedUpgrade"):
        assert any(row["name"].startswith("Hence." + prefix + ".") for row in report["additional"])
    # Forwarding requires the suffix facts of both real runtimes. A receipt
    # covering only storage histories would silently omit them.
    joint = {row["name"] for row in report["additional"]}
    for scope, package in (("EarlierPackage", first), ("LaterPackage", second)):
        facts = json.loads((package / "trust.json").read_bytes())["additional"]
        expected = {row["name"].replace("Hence.Generated.", f"Hence.{scope}.", 1)
                    for row in facts if row["name"].startswith("Hence.Generated.tailBody")}
        assert expected and expected <= joint, expected - joint
    checked = run(folder, *args, "--check", contains="Verified existing indexed migration")
    assert "Verified proxy forwarding" in checked and line in checked
    assert "Verified all finite direct proxy call histories" in checked
    proxy_series(folder, first, second, code, proxy, placement[2], batch=batch)
    if anvil:
        forwarding(new, first, second, code, init, proxy, placement, batch=batch)
    before = first / "AutoProof.lean"
    marker = folder / "ran"
    before.write_bytes(before.read_bytes() + f'#eval IO.FS.writeFile "{marker}" ""\n'.encode())
    run(folder, *args, "--check", success=False, contains="proof differs")
    assert not marker.exists()
    print("Checked both deployment histories and rejected mismatched and edited packages.", flush=True)


def execute(folder):
    """Fixture starts from an initialized proxy, including a full index."""
    from auto_tune import sandbox
    with sandbox() as (rpc, *_):
        admin, other = rpc.call("eth_accounts")[:2]
        code = token(folder, int(admin, 16))
        address = "0x" + "0011" * 10
        rpc.call("anvil_setCode", address, "0x" + code)
        maximum, last = 2**256-1, 2**160-1

        def slot(i, owner):
            return (2**95 + i) * 2**160 + owner

        def snapshot():
            return {k: int(rpc.call("eth_getStorageAt", address, f"0x{k:064x}", "latest"), 16)
                    for k in start}

        def tx(sender=admin, gas=200000, value=0, tail="", *, ok=False):
            rec = rpc.send({"from": sender, "to": address, "data": "0xd55ec697" + tail,
                            "gas": hex(gas), "value": hex(value)})
            assert rec["status"] == hex(int(ok)) and not rec["logs"]
            return int(rec["gasUsed"], 16)

        start = {0: 100, 1: 0, maximum: 0, 2**160: 17, 2**160 + last: 83,
                 2**255-1: 2, 2**240: 1, 2**240 + last: 2}
        for i in range(5):
            for owner in (0, 1, last):
                start[slot(i, owner)] = 0
        start.update({slot(1, 0): maximum, slot(1, last): 11, slot(2, 0): 23, slot(2, last): 37})
        for k, v in start.items():
            if v:
                rpc.call("anvil_setStorageAt", address, f"0x{k:064x}", f"0x{v:064x}")
        assert snapshot() == start
        tx(sender=other)
        tx(value=1)
        assert snapshot() == start
        assert tx(gas=55000) == 55000 and snapshot() == start
        paid = tx(tail="aabb", ok=True)
        after = start | {0: 0, 1: 100, maximum: 1}
        assert snapshot() == after
        tx()
        assert snapshot() == after
        print(f"Cancun proxy used {paid} tx gas. Checked wrong caller, value, rollback, commit and replay.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--anvil", action="store_true")
    parser.add_argument("--batch", action="store_true", help="check both indexed Token versions with arguments")
    parser.add_argument("--packages", action="store_true", help="also build, verify and replay both implementation packages")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        controls(folder)
        if args.anvil:
            execute(folder)
        else:
            token(folder, 303)
        if args.packages or args.batch:
            combined_imports()
        if args.packages:
            histories(folder, args.anvil)
        if args.batch:
            batch = folder / "batch"
            batch.mkdir()
            histories(batch, args.anvil, batch=True)
