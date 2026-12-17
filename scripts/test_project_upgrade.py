"""Check project upgrade policy, optionally replay SharePool with an additional getter."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import verify_project_upgrade as up

ROOT = up.views.fixed.ROOT
POOL = ROOT / "examples/fixed/Pool.json"
NEXT = POOL.with_name("PoolV2.json")
PROXY = [f"0x{x:040x}" for x in (77, 601, 602)]


def alternate(directory):
    spec = {key: str(NEXT.parent / value) for key, value in json.loads(NEXT.read_bytes()).items()}
    path = directory / NEXT.name
    path.write_text(json.dumps(spec))
    return path


def reserved_inputs(folder):
    """Use two distinct provider layouts and consume one reserved scalar."""
    spec = {key: str(POOL.parent / value) for key, value in json.loads(POOL.read_bytes()).items()}
    source = Path(spec["client"]).read_text()
    spec["client"] = "SharePool.lean"
    spec["providers"] = dict(coinX=str(POOL.parent / "Token.lean"),
                             coinY=str(ROOT / "tests/FixedCredits.lean"))
    assert source.count("  invariant ") == source.count("  view totalShares") == 1
    old = source.replace("  invariant ", "  reserve 2\n  invariant ")
    new = old.replace("  reserve 2", "  state fee : Nat\n  reserve 1").replace(
        "  view totalShares", "  view currentFee() : uint256 => s.fee\n  view totalShares")
    result = []
    for version, program in zip(up.upgrade.VERSIONS, (old, new), strict=True):
        directory = folder / version
        directory.mkdir()
        (directory / spec["client"]).write_text(program)
        manifest = directory / POOL.name
        manifest.write_text(json.dumps(spec))
        result.append(manifest)
    return result


class TestTransition(unittest.TestCase):
    def test_example(self):
        old = up.project.read(POOL)
        new = up.project.read(NEXT)
        getter = "  view totalSupply() : uint256 => s.supply\n"
        self.assertEqual(new.paths[0].read_text().count(getter), 1)
        self.assertEqual(new.paths[0].read_text().replace(getter, ""), old.paths[0].read_text())
        self.assertEqual(old.paths[1:], new.paths[1:])
        self.assertEqual(old.roles, new.roles)
        self.assertEqual(old.rules, new.rules)
        self.assertEqual(old.requests, new.requests)
        self.assertEqual(old.peer_requests, new.peer_requests)

    def test_reserved(self):
        with TemporaryDirectory() as directory:
            manifests = reserved_inputs(Path(directory))
            old, new = (up.read(path, (), "native") for path in manifests)
            self.assertEqual(old[0].indices, [1, 2])
            self.assertIn("  reserve 2\n", old[1][0])
            self.assertIn("  state fee : Nat\n  reserve 1\n", new[1][0])
            self.assertEqual(up.compatible(old, new), old[0].requests)
            self.assertEqual(up.books.combined_scope([old[0], new[0]]), old[0].peer_requests)

    def test_generate_once(self):
        first, second = (up.read(path, (), "native") for path in (POOL, NEXT))
        guided = POOL.with_name("MarketGuided.json")
        plan = up.project.read(guided)
        programs = [p.read_text() for p in plan.paths]
        observed = (plan, programs)

        def compile_image(*args, **kwargs):
            if "workload" in kwargs:
                kwargs["workload"]({})
            return {"runtime.hex": "00"}

        with patch.object(up.views, "generate_package", side_effect=compile_image) as compile_one, \
                patch.object(up.views, "build_modules") as build:
            old, new = up.project.generate_many([first, second], "native")
            build.assert_called_once()
            self.assertEqual(compile_one.call_count, 3)
            self.assertIs(old.items[1], new.items[1])
            self.assertIsNot(old.items[0], new.items[0])

            compile_one.reset_mock()
            second[0].profiles["providers"] = dict(mixed_jumps=True)
            up.project.generate_many([first, second], "native")
            self.assertEqual(compile_one.call_count, 4)

            compile_one.reset_mock()
            other = up.project.read(guided)
            other.history.requests[1] = other.history.requests[1][:-3]
            a, b, c = up.project.generate_many([observed, observed, (other, programs)], "native")
            self.assertEqual(compile_one.call_count, 3)
            self.assertEqual(a.forecasts, b.forecasts)
            self.assertEqual(a.forecasts[1]["expected_calls"], 43)
            self.assertEqual(c.forecasts[1]["expected_calls"], 42)
            self.assertIsNot(a.items[1], c.items[1])

    def test_roles(self):
        old = up.read(POOL, (), "native")
        with TemporaryDirectory() as folder:
            path = alternate(Path(folder))
            new = up.read(path, (), "native")
            rows = up.compatible(old, new)
            self.assertEqual(rows, list(dict.fromkeys(old[0].requests)))
            new[0].requests.append((42, 0, bytes.fromhex("18160ddd")))
            self.assertEqual(up.compatible(old, new), rows + [(42, 0, bytes.fromhex("18160ddd"))])
            new[0].indices[1] = 2
            with self.assertRaisesRegex(ValueError, "provider assignment"):
                up.compatible(old, new)
            new[0].indices[1] = 1
            new[1][1] += "\n-- changed provider\n"
            with self.assertRaisesRegex(ValueError, "provider contracts"):
                up.compatible(old, new)
            rules = Path(folder) / "other.rules"
            rules.write_text((POOL.parent / "SharePool.rules").read_text().replace("997", "998"))
            path.write_text(json.dumps(json.loads(path.read_bytes()) | {"rules": str(rules)}))
            with self.assertRaisesRegex(ValueError, "flow rules"):
                up.compatible(old, up.read(path, (), "native"))

    def test_shared_provider_scope(self):
        old, new = (up.project.read(path) for path in (POOL, NEXT))
        rows = old.peer_requests
        old.peer_requests, new.peer_requests = rows[:2], rows[1:4]
        old.checks["extra"] = dict(peer_requests=rows[4:6])
        new.checks["more"] = dict(peer_requests=rows[5:])
        self.assertEqual(up.books.combined_scope([old, new]), list(dict.fromkeys(
            rows[:2] + rows[4:6] + rows[1:4] + rows[5:])))
        old.peer_requests = new.peer_requests = None
        old.checks.clear()
        new.checks.clear()
        self.assertEqual(up.books.combined_scope([old, new]), [])

    def test_token_accounts(self):
        plan = up.project.read(POOL)
        plan.indices[:] = [2, 1]
        interface = [dict(name=name, type="function") for name in ("balanceOf", "transfer", "transferFrom")]
        specs = [("Provider1", "Provider1DSL.A", [], [95, 92], "Total"),
                 ("Provider2", "Provider2DSL.B", [], [95, 53, 96, 224, 28], "Total")]
        for trust in (None, "native", "cvc5", "z3"):
            with self.subTest(trust=trust):
                spec, proof = up.books.generate(plan, specs, [interface, interface], plan.peer_requests, [1], trust)
                self.assertIn("Asset.ThroughUpgrade true EarlierPeers.creation1", spec)
                self.assertIn("Asset.ThroughUpgrade false EarlierPeers.creation2", spec)
                self.assertIn("Provider1.certified.service matches1\n", proof)
                self.assertIn("Provider2.certified.service matches0 (fun _ => by rfl)", proof)
                self.assertIn("service0.weaken (fun _ _ _ _ _ h => .inr (h))", proof)
                self.assertIn("service1.weaken (fun _ _ _ _ _ h => .inl h)", proof)
                self.assertEqual(proof.count("PairHistory.LocalAt.branch"), 2)
                self.assertEqual(proof.count("Asset.throughUpgrade"), 2)
        specs[1][3][:] = specs[0][3]
        with self.assertRaisesRegex(ValueError, "ambiguous provider models"):
            up.books.generate(plan, specs, [interface, interface], plan.peer_requests, [1], "native")

    def test_visit_providers(self):
        plan = up.project.read(POOL)
        client = ("client", "Pool")
        groups = [[client], [client]]
        specs = [("Provider1", "Provider1DSL.Token", [], [95, 53, 96, 224, 28], "Total")]
        interface = [dict(name=name, type="function") for name in ("balanceOf", "transfer", "transferFrom")]
        for scoped in (False, True):
            with self.subTest(scoped=scoped):
                mixed = up.Mixed("", groups, [plan, plan], "native", scoped=scoped)
                mixed.accounts(specs, [interface], [1])
                *_, term = mixed.provider_histories("deploys", ["left", "right"], "native_decide", "a", "b")
                self.assertEqual(mixed.proof.count("theorem leaf1 : World.Execution.Coverage.localOnly "
                                                   "EarlierPeers.runtime1 = true"), 1)
                self.assertEqual(term.count(" leaf1 (by rfl)"), 2)
                self.assertEqual(term.count("clearImage1"), 2)
                self.assertIn("(x := left.addr)", term)
                self.assertIn("(x := right.addr)", term)
                mixed.proxy = up.ProviderProxy(PROXY, "native")
                mixed.proxy.wrapper = [1, 2, 3]  # Rendering test only.
                claim, rule = mixed.proxy_history("First", "Next", ["left", "right"], "native_decide")
                self.assertEqual(claim.count("ProjectNetwork.Proxy.via "), 2)
                self.assertIn("[(1, left.addr), (1, right.addr), (2, proxyConfig.first), (3, proxyConfig.second)]", claim)
                self.assertEqual(rule.count("ProjectNetwork.Proxy.viaRule "), 2)
                self.assertEqual(rule.count("clearImage1"), 2)

                mixed.proxy = up.GuardedProxy(PROXY, "native")
                mixed.proxy.wrapper = [1, 2, 3]
                claim, rule = mixed.proxy_history("First", "Next", ["left", "right"], "native_decide")
                self.assertEqual(claim.count("ProjectNetwork.Guarded.via "), 2)
                self.assertIn("Guarded.Blocked proxyConfig.gatedRuntime", claim)
                self.assertIn("PairProxy.GuardedProject", claim)
                self.assertIn("ProjectSymbolic.GuardedNetwork", claim)
                self.assertEqual(claim.count("ProjectNetwork.providerResult "), 2)
                self.assertEqual(rule.count("ProjectNetwork.providerRule "), 2)
                self.assertIn("PairProxy.GuardedMixed.project", rule)
                self.assertIn("fixedEarlier, routesEarlier, fixedLater, routesLater", rule)
                self.assertNotIn("proxyConfig.runtime", claim)
                self.assertEqual(rule.count("Guarded.protects proxyConfig"), 2)

    def test_guard_requires_roles(self):
        with self.assertRaisesRegex(ValueError, "requires --proxy-config"):
            up.verify(None, None, None, None, gated_proxy=True)
        self.assertNotEqual(up.GuardedProxy(PROXY, "native").proxy, up.ProviderProxy(PROXY, "native").proxy)

    def test_proxy_config(self):
        with self.assertRaisesRegex(ValueError, "distinct"):
            up.ProviderProxy([PROXY[0], PROXY[1], PROXY[1]], "native")
        with self.assertRaisesRegex(ValueError, "ordinary 20-byte address"):
            up.ProviderProxy([*PROXY[:2], f"0x{1:040x}"], "native")
        self.assertEqual(up.ProviderProxy(PROXY, "native").config, "⟨77,601,602,true⟩")

    def test_trusted_inputs(self):
        with TemporaryDirectory() as folder:
            root = Path(folder)
            project = root / "project"
            project.mkdir()
            path = alternate(root)
            alias = root / "alias"
            alias.symlink_to(project)
            path.write_text(json.dumps(json.loads(path.read_bytes()) | {"rules": "alias/rules"}))
            with self.assertRaisesRegex(ValueError, "outside the candidate"):
                up.read(path, (project,), "native")
            with self.assertRaisesRegex(ValueError, "outside both"):
                up.verify(POOL, project, POOL, project, out=alias / "checked.lean")
            for key in ("file", "gas"):
                path.write_text(json.dumps({"history": {"replay": [{key: "alias/history"}]}}))
                with self.assertRaisesRegex(ValueError, "outside the candidate"):
                    up.read(path, (project,), "native")

    def test_binding(self):
        with TemporaryDirectory() as folder:
            roots = [Path(folder) / name for name in up.upgrade.VERSIONS]
            groups = []
            for root in roots:
                items = []
                for key in ("client", "provider1"):
                    target = root / key
                    target.mkdir(parents=True)
                    files = dict.fromkeys(("creation.hex", "runtime.hex"), "1234\n")
                    items.append(("", "", files))
                    for name, value in files.items():
                        (target / name).write_text(value)
                groups.append(items)
            up.bind_images(roots, groups)
            for root, items in zip(roots, groups, strict=True):
                for i, key in enumerate(("client", "provider1")):
                    for name in ("runtime.hex", "creation.hex"):
                        (root / key / name).write_text("1235\n")
                        with self.assertRaisesRegex(ValueError, "does not match"):
                            up.bind_images(roots, groups)
                        (root / key / name).write_text(items[i][2][name])
            # Both generated and linked images changed in v2. A client-only
            # replacement must still reject this provider change.
            (roots[1] / "provider1/runtime.hex").write_text("1235\n")
            groups[1][1][2]["runtime.hex"] = "1235\n"
            with self.assertRaisesRegex(ValueError, "differs from independent"):
                up.bind_images(roots, groups)


def check_roles(proof):
    # Exercise the actual Lean equality without rerunning bytecode replay.
    head, rest = proof.split("namespace LaterPeers\n", 1)
    later = rest.split("end LaterPeers", 1)[0] + "end LaterPeers\n"
    assert later.count('"coinX", s.coinX') == later.count('"coinY", s.coinY') == 1
    swapped = later.replace('"coinX", s.coinX', '"coinX", s.coinY').replace('"coinY", s.coinY', '"coinY", s.coinX')
    assert swapped.count("[s.coinX, s.coinY]") == 1
    swapped = swapped.replace("[s.coinX, s.coinY]", "[s.coinY, s.coinX]")
    obligation = proof.split("Delivery ∧ ", 1)[1].split("end FormalEVM.Request", 1)[0].strip()
    mutated = head + "namespace LaterPeers\n" + swapped + f"""
example : {obligation} := fun _ => rfl
example : ∀ a, LaterPeers.targets (migrate a) = EarlierPeers.targets a := fun _ => rfl
end FormalEVM.Request
"""
    with unittest.TestCase().assertRaisesRegex(RuntimeError, r"(?i)type mismatch") as raised:
        up.views.fixed._lake("env", "lean", "--trust=0", "--stdin", source=mutated)
    errors = str(raised.exception).lower()
    assert errors.count("error:") == errors.count("error: type mismatch") == 2, errors


def check_missing_reserve(proof):
    # Re-elaborate the genuine DSL and both generated conversions. With no
    # original reservation, adding a scalar would silently shift balances.
    prefix = proof.split("def previous := pair_names ", 1)[0]
    assert prefix.count("  reserve 2\n") == 1
    mutated = prefix.replace("  reserve 2\n", "") + "end FormalEVM.Request\n"
    reason = "the pair layout must retain the same scalar prefix length"
    with unittest.TestCase().assertRaisesRegex(RuntimeError, reason) as raised:
        up.views.fixed._lake("env", "lean", "--trust=0", "--stdin", source=mutated)
    errors = str(raised.exception)
    assert errors.count("error:") == errors.count("error: " + reason) == 2, errors


def check_journals(proof, *, proxy=False, gated=False):
    # Execute the same images as the universal certificate, retaining
    # approvals and balances across either type of upgrade.
    head, marker, _ = proof.partition("set_option maxHeartbeats 16000000 in\ndef Delivery : Prop :=")
    assert marker
    source = head + """
open EVM World World.Execution ServiceReplay
private def author : World.Address := 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266
private def trader : World.Address := 0x70997970c51812dc3a010c7d01b50e0d17dc79c8
private def pool : World.Address := 0x9fe46736679d2d9a65f0992f2272de9f3c7fa6e0
private def deploy (j : World.Execution.State) (addr : World.Address) (init rt data : EVM.Bytes) :
    Option World.Execution.State := do
  let .created code s _ := Creation.run (init ++ data) ⟨0,author,addr,0,3000000,[]⟩ | none
  guard (code == rt)
  return Creation.activate addr code s j.ledger {}
private def tx (addr : World.Address) (name : String) (xs : List Nat) (sender := author) :
    ServiceReplay.Request :=
  let data := write 4 (EVM.methodID name) ++ xs.flatMap (write 32)
  {frame := ⟨addr,addr,sender,0,data,1000000,false⟩, opening := some {}}
"""
    runtime = "proxyConfig.gatedRuntime" if gated else "proxyConfig.runtime"
    source += (PROXY_JOURNALS.replace("proxyConfig.runtime", runtime)
               .replace("-- network inputs", NETWORK_INPUTS if gated else "")) if proxy else """
private def sampled {α : Type} (ds : List (DSL.Fixed.Endpoint α)) (inputs : List PairScope.Request) :=
  let ids := fun names : List String =>
    ds.zipIdx.filterMap fun (d,i) => if names.contains d.header.name then some i else none
  PairScope.collect ds (ids ["allowance"]) (ids ["approve","transferFrom"]) (inputs.map PairScope.probe)
private def journals : Option Bool := do
  let clientKeys := sampled EarlierDSL.SharePool.methods scopeInputs ++ sampled LaterDSL.SharePool.methods scopeInputs
  guard (clientKeys.contains (author.val,trader.val))
  guard ((sampled Provider1DSL.Token.methods peerInputs).contains (author.val,pool.val))
  guard ((sampled Provider2DSL.FixedCredits.methods peerInputs).contains (author.val,pool.val))
  let a ← deploy {ledger := {«state» := {}}} 303 EarlierPeers.creation1 EarlierPeers.runtime1 (write 32 5000)
  let b ← deploy a 404 EarlierPeers.creation2 EarlierPeers.runtime2 (write 32 5000)
  let j ← deploy b pool EarlierInit EarlierImage (write 32 303 ++ write 32 404)
  let net := [pool,303,404].map (fun x => ProjectReplay.peer j ⟨x,j.ledger.code x,none⟩)
  let xs := [tx 303 "approve(address,uint256)" [pool.val,300],
             tx 404 "approve(address,uint256)" [pool.val,500],
             tx pool "seed(uint256,uint256)" [100,200],
             tx pool "approve(address,uint256)" [trader.val,7]]
  guard (ServiceRoots.admission net j xs)
  let (qs,k) ← driveJournal j xs
  guard (qs.all (fun q => q.receipt.exit.success))
  guard (k.ledger.state.current pool 3 == 0 && k.ledger.state.current pool 4 == 0)
  let start := PairHistory.replaceImage pool LaterImage k {}
  let ys := [tx pool "currentFee()" [],
             tx pool "balanceOf(address)" [author.val],
             tx pool "transferFrom(address,address,uint256)" [author.val,trader.val,6] trader,
             tx pool "allowance(address,address)" [author.val,trader.val],
             tx pool "balanceOf(address)" [trader.val],
             tx 303 "allowance(address,address)" [author.val,pool.val],
             tx 404 "allowance(address,address)" [author.val,pool.val]]
  guard (ServiceRoots.admission (net.map (ProjectReplay.ProjectNetwork.snapshot start)) start ys)
  let (rs,z) ← driveJournal start ys
  guard (rs.map (fun q => q.receipt.exit) == [0,100,1,1,6,200,300].map (fun n => .returned (write 32 n)))
  return z.ledger.state.current pool 4 == 0
#guard journals == some true
end FormalEVM.Request
"""
    up.views.fixed._lake("env", "lean", "--trust=0", "--stdin", source=source)


NETWORK_INPUTS = """let allCalls := xs ++ [denied,short,ready] ++ ys
  let peers : List (Nat × World.Address) := [(1,303),(1,404)]
  let check := ProjectReplay.ProjectSymbolic.networkFunding pool peers j
  guard (check allCalls)
  guard (!check [tx proxyConfig.first "totalSupply()" []])
  guard (!check [tx 505 "approve(address,uint256)" [pool.val,3]])
  guard (!check [{approve with frame := {approve.frame with owner := pool}}])
  guard (!check [{seed with opening := none}])
  let (full,last) ← driveJournal j allCalls
  guard (full.length == 16 && (ServiceRoots.selected pool full).length == 10)
  guard (last.ledger.state.current pool Proof.Account.Proxy.tag == 1)"""


PROXY_JOURNALS = """
open ProjectReplay.ProjectNetwork
private def journals : Option Bool := do
  let created ← deploy {ledger := {«state» := {}}} 303 EarlierPeers.creation1 EarlierPeers.runtime1 (write 32 5000)
  let a ← deploy created 404 EarlierPeers.creation1 EarlierPeers.runtime1 (write 32 5000)
  let data := write 32 303 ++ write 32 404
  let b ← deploy a proxyConfig.first EarlierInit EarlierImage data
  let c ← deploy b proxyConfig.second LaterInit LaterImage data
  let j ← deploy c pool proxyInit proxyConfig.runtime data
  let net := [pool,303,404,proxyConfig.first,proxyConfig.second].map
    (fun x => ProjectReplay.peer j ⟨x,j.ledger.code x,none⟩)
  let approve := tx 303 "approve(address,uint256)" [pool.val,300]
  let seed := tx pool "seed(uint256,uint256)" [100,200]
  let allowance := tx 303 "allowance(address,address)" [author.val,pool.val]
  -- The first transfer succeeds and is rolled back when Y's allowance is absent.
  let xs := [approve,seed,allowance,tx 404 "approve(address,uint256)" [pool.val,500],seed,
             tx pool "totalSupply()" []]
  guard (ServiceRoots.admission net j xs)
  let (qs,k) ← driveJournal j xs
  let plus := fun n => World.Exit.returned (write 32 n)
  guard (qs[1]?.any fun q => !q.receipt.exit.success &&
    q.receipt.observed.any fun v => v.frame.owner == 303 && v.exit.success)
  guard (qs[2]?.any (fun q => q.receipt.exit == plus 300))
  guard (qs[4]?.any fun q => q.receipt.exit.success &&
    q.receipt.observed.any fun v => v.frame.owner == pool && v.frame.codeAt == proxyConfig.first)
  guard (qs[5]?.any fun q => !q.receipt.exit.success)
  let denied := Proxy.change pool trader {} 100000
  let short := Proxy.change pool proxyConfig.admin {} 100
  let ready := Proxy.change pool proxyConfig.admin {} 100000
  let (no,t) ← driveJournal k [denied,short]
  guard (no.map (fun q => q.receipt.exit) == [.reverted [],.exception])
  guard (t.ledger.state.current pool Proof.Account.Proxy.tag == 0)
  let (yes,start) ← driveJournal t [ready]
  guard (yes.all fun q => q.receipt.exit.success && q.receipt.observed.isEmpty)
  guard (start.ledger.state.current pool Proof.Account.Proxy.tag == 1)
  -- The same temporary transfer is rolled back by an impossible minimum output after upgrade.
  let ys := [tx pool "totalSupply()" [],tx pool "sellX(uint256,uint256)" [10,999999],
             allowance,tx pool "addLiquidity(uint256,uint256,uint256)" [10,10,20],allowance,
             tx 404 "allowance(address,address)" [author.val,pool.val],tx pool "totalSupply()" []]
  guard (ServiceRoots.admission (net.map (snapshot start)) start ys)
  let (rs,z) ← driveJournal start ys
  guard (rs[1]?.any fun q => !q.receipt.exit.success &&
    q.receipt.observed.any fun v => v.frame.owner == 303 && v.frame.data.length == 100 && v.exit.success)
  guard (rs[3]?.any fun q => q.receipt.exit.success &&
    q.receipt.observed.any fun v => v.frame.owner == pool && v.frame.codeAt == proxyConfig.second)
  let outputs := [0,2,4,5,6].filterMap (fun i => rs[i]?.map (fun q => q.receipt.exit))
  guard (outputs == [100,200,190,280,110].map plus)
  guard (z.ledger.state.current pool Proof.Account.Proxy.tag == 1)
  -- network inputs
  let keys := Provider.keys [] 303 Provider1DSL.Token.methods [2] [4,5] qs rs
  return keys.length == 8 && keys.all (· == (author.val,pool.val)) &&
    PairScope.check (fun key => LP.limit key.1 key.2) keys
#guard journals == some true
end FormalEVM.Request
"""


def linked(folder, packages, *, reserve=False, proxy=False, gated=False):
    old, new = reserved_inputs(folder) if reserve else (POOL, NEXT)
    if packages:
        first, second = [p.resolve() for p in packages]
    else:
        first, second = folder / "old", folder / "new"
        for path, package in [(old, first), (new, second)]:
            up.project.run("build", path, package, "native")
    proof = folder / "Upgrade.lean"
    subprocess.run([sys.executable, "-B", "scripts/verify_project_upgrade.py", old, first,
                    new, second, "--trust", "native", "--out", proof,
                    *(["--proxy-config", *PROXY] if proxy else []),
                    *(["--gated-proxy"] if gated else [])], check=True, cwd=ROOT)
    check_artifacts(folder, proof, first, second, reserve=reserve)
    check_roles(proof.read_text())
    if proxy:
        text = proof.read_text()
        route = "ProjectNetwork.Guarded" if gated else "ProjectNetwork.Proxy"
        check = route if gated else "PairProxy"
        runtime = "proxyConfig.gatedRuntime" if gated else "proxyConfig.runtime"
        assert text.count(f"{route}.viaRule ") == text.count(f"{route}.via ") == 2
        assert f"{check}.checkTemplate proxyConfig proxyInit pE " in text
        if gated:
            assert "Guarded.Blocked proxyConfig.gatedRuntime" in text
            assert "PairProxy.GuardedProject" in text
            assert text.count("ProjectNetwork.providerResult ") == 2
            assert text.count("ProjectSymbolic.providerDomain ") == 2
            assert "ProjectSymbolic.GuardedNetwork" in text
            assert "PairProxy.Delivers.mixedUniversal" in text
            assert "PairProxy.ReadySeries" not in text
            assert text.count("verify_reply_bound") == 2
        assert "(2, proxyConfig.first), (3, proxyConfig.second)" in text
        assert f"ProjectSymbolic.Family proxyInit {runtime} proxyPeers " in text
        check_journals(text, proxy=True, gated=gated)
        print("Proxy passed both rollbacks, authorization, gas, delegated activation and reuse of prior allowances.")
    if reserve:
        check_missing_reserve(proof.read_text())
        check_journals(proof.read_text())
        print("Checked both journals, the new scalar and two provider layouts. Missing reservation was rejected.")
    print("SharePool 13 -> 14 methods checked. Swapped role addresses and altered deliveries were rejected.")


def check_network(text, indices):
    args = text.split("PairHistory.Upgrade ", 1)[1].split("\n#eval", 1)[0]
    assert "ProjectReplay.ProjectSymbolic.Family EarlierInit EarlierImage initialPeers" in text
    assert "ProjectReplay.ProjectNetwork.continuation " + args + ")\n" in text
    assert text.count("ProjectNetwork.through LaterImage ") == len(indices)
    assert text.count("ProjectNetwork.throughRule ") == len(indices)
    families = 3 if "Guarded.viaRule " in text else 2 if "Proxy.viaRule " in text else 1
    for i in set(indices):
        assert text.count(f"theorem leaf{i} : World.Execution.Coverage.localOnly EarlierPeers.runtime{i} ") == 1
        assert text.count(f" leaf{i} (by rfl)") == indices.count(i) * families
    for pos, i in enumerate(indices):
        assert f"peer{pos}.addr EarlierPeers.creation{i} EarlierPeers.runtime{i} plan{i} " in text
        assert f"(i := {i}) (x := peer{pos}.addr) upgradedCoverage Provider{i}.certified " in text
    return args


def check_artifacts(folder, proof, first, second, *, reserve):
    text = proof.read_text()
    audit = json.loads(proof.with_suffix(".lean.trust.json").read_bytes())
    assert audit["policy"] == "native" and audit["theorem"] == "FormalEVM.Request.delivered"
    assert audit["sourceProofSHA256"] == sha256(proof.read_bytes()).hexdigest()
    assert {a["provider"] for a in audit["additional"]} == {"native_decide"}
    for name in ("PairHistory.Migration", "PairHistory.Upgrade", "PairScope.Both", "Timed.KeepsBehavior",
                 "ReservedTransition ∧", "EarlierPeers.assigned (projectState b) = LaterPeers.assigned b",
                 "PairHistory.Reserved Earlier.slots", "PairHistory.Reserved Later.slots",
                 "Later.scalarSlots (migrate a) = Earlier.scalarSlots a",
                 "Later.accountBase (migrate a) = Earlier.accountBase a",
                 "Asset.MixedUpgrade", "Remote.Services Remote.quiet", "Timed.KeepsABI",
                 "TokenAccounts ∧", "Asset.ThroughUpgrade true EarlierPeers.creation1 EarlierPeers.runtime1",
                 "PairScope.VisitScope _root_.Provider1DSL.Token.methods rd1 wr1 peerInputs",
                 "Remote.Services P EarlierPeers.roles EarlierPeers.images",
                 "EarlierPeers.assigned a = LaterPeers.assigned (migrate a)",
                 "theorem delivered : ProjectDelivery"):
        assert name in text, name
    replacement = list(bytes.fromhex((second / "client/runtime.hex").read_text()))
    assert f"def replacement : Bytes := {replacement}\n" in text
    if reserve:
        assert "Asset.ThroughUpgrade true EarlierPeers.creation2 EarlierPeers.runtime2" in text
        assert "PairScope.VisitScope _root_.Provider2DSL.FixedCredits.methods rd2 wr2 peerInputs" in text
    indices = [1, 2] if reserve else [1, 1]
    providers = [f"provider{i}" for i in sorted(set(indices))]
    assert text.count("Asset.throughUpgrade ") == len(providers)
    # One set of existential plan, router and endpoint witnesses for all histories.
    args = check_network(text, indices)
    assert ("Asset.MixedUpgrade " + args + "\n      EarlierPeers.targets LaterPeers.targets "
            "EarlierPeers.roles EarlierPeers.images scopeInputs ∧") in text
    for package, count in ((first, 13), (second, 14)):
        abi = json.loads((package / "client/abi.json").read_bytes())
        names = [e["name"] for e in abi if e["type"] == "function"]
        getter = "currentFee" if reserve else "totalSupply"
        assert len(names) == count and (getter in names) == (count == 14)
        linked_text = (package / "Linked.lean").read_text()
        for key in ("client", *providers):
            for part in ("creation", "runtime"):
                raw = (package / key / (part + ".hex")).read_text()
                literal = str(list(bytes.fromhex(raw)))
                assert literal in text and literal in linked_text
    clone = folder / "mutated"
    shutil.copytree(second, clone)
    images = [f"{provider}/{image}.hex" for provider in providers for image in ("creation", "runtime")]
    for path in ("client/runtime.hex", *images, "Linked.lean", "Linked.lean.trust.json", "project.json"):
        target = clone / path
        target.write_bytes(target.read_bytes() + b"00")
        with unittest.TestCase().assertRaisesRegex(ValueError, "differs from independent"):
            up.compare(second, clone)
        shutil.copyfile(second / path, target)


def multiple_tokens(folder, *, scoped=True):
    """Different bytecode, layout and ABI order, using the direct-entry optimization."""
    sources = []
    for source in (POOL, NEXT):
        spec = {key: str(POOL.parent / value) for key, value in json.loads(source.read_bytes()).items()}
        spec["providers"] = dict(coinX=str(POOL.parent / "Token.lean"),
                                 coinY=str(ROOT / "tests/FixedCredits.lean"))
        spec["optimization"] = dict(providers=dict(directEntry=True))
        if not scoped:
            del spec["clientScope"], spec["peerScope"]
        path = folder / source.name
        path.write_text(json.dumps(spec))
        sources.append(up.read(path, (), "native"))
    requests = up.compatible(*sources)
    assert bool(requests) == scoped
    modules = up.upgrade.dependencies(sources[0][1][0], True, scoped) + up.Mixed.modules
    generated = up.project.generate_many(sources, "native", extra_modules=modules)
    plans = [plan for plan, _ in sources]
    groups = [result.items for result in generated]
    proof, report = up.migration(plans, groups, "native", requests)
    assert report["theorem"] == "FormalEVM.Request.delivered"
    check_network(proof, [1, 2])
    if not scoped:
        assert all(tag not in proof for tag in ("PairScope.Both", "TokenAccounts", "Asset.MixedUpgrade"))
        print("Upgrade replay passed without client or token request lists.")
        return
    assert proof.count("Asset.ThroughUpgrade false") == proof.count("Asset.throughUpgrade ") == 2
    assert proof.count("PairHistory.LocalAt.branch") == 2
    assert "Provider2DSL.FixedCredits.methods" in proof
    print("Upgrade replay passed with two distinct direct-entry providers and both allowance domains.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true")
    parser.add_argument("--reserve", action="store_true", help="test a reserved scalar and two provider images")
    parser.add_argument("--multiple-tokens", action="store_true", help="additional direct-entry migration replay")
    parser.add_argument("--unscoped", action="store_true", help="check migration without request lists")
    parser.add_argument("--gated-proxy", action="store_true", help="run the proxy scenario with the entry gate")
    parser.add_argument("--proxy", action="store_true", help="check real proxy activation and nested rollbacks")
    parser.add_argument("--packages", nargs=2, type=Path, metavar=("OLD", "NEW"))
    args = parser.parse_args()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestTransition)
    if not unittest.TextTestRunner().run(suite).wasSuccessful():
        raise SystemExit(1)
    args.proxy |= args.gated_proxy
    if args.proxy and args.reserve:
        parser.error("--proxy uses the default SharePool versions")
    if args.linked or args.packages or args.reserve or args.proxy:
        with TemporaryDirectory() as tmp:
            linked(Path(tmp), args.packages, reserve=args.reserve, proxy=args.proxy, gated=args.gated_proxy)
    if args.multiple_tokens:
        with TemporaryDirectory() as tmp:
            multiple_tokens(Path(tmp))
    if args.unscoped:
        with TemporaryDirectory() as tmp:
            multiple_tokens(Path(tmp), scoped=False)
