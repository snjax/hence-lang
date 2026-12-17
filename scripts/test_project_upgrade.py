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


def alternate(directory):
    spec = {key: str(NEXT.parent / value) for key, value in json.loads(NEXT.read_bytes()).items()}
    path = directory / NEXT.name
    path.write_text(json.dumps(spec))
    return path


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


def linked(folder, packages):
    if packages:
        first, second = [p.resolve() for p in packages]
    else:
        first, second = folder / "old", folder / "new"
        for path, package in [(POOL, first), (NEXT, second)]:
            up.project.run("build", path, package, "native")
    proof = folder / "Upgrade.lean"
    subprocess.run([sys.executable, "-B", "scripts/verify_project_upgrade.py", POOL, first,
                    NEXT, second, "--trust", "native", "--out", proof], check=True, cwd=ROOT)
    check_artifacts(folder, proof, first, second)
    check_roles(proof.read_text())
    print("SharePool 13 -> 14 methods checked. Swapped role addresses and altered deliveries were rejected.")


def check_network(text, indices):
    args = text.split("PairHistory.Upgrade ", 1)[1].split("\n#eval", 1)[0]
    assert "ProjectReplay.ProjectSymbolic.Family EarlierInit EarlierImage initialPeers" in text
    assert "ProjectReplay.ProjectNetwork.continuation " + args + ")\n" in text
    assert text.count("ProjectNetwork.through LaterImage ") == len(indices)
    assert text.count("ProjectNetwork.throughRule ") == len(indices)
    for pos, i in enumerate(indices):
        assert f"peer{pos}.addr EarlierPeers.creation{i} EarlierPeers.runtime{i} plan{i} " in text
        assert f"(i := {i}) (x := peer{pos}.addr) upgradedCoverage Provider{i}.certified " in text
    return args


def check_artifacts(folder, proof, first, second):
    text = proof.read_text()
    audit = json.loads(proof.with_suffix(".lean.trust.json").read_bytes())
    assert audit["policy"] == "native" and audit["theorem"] == "FormalEVM.Request.delivered"
    assert audit["sourceProofSHA256"] == sha256(proof.read_bytes()).hexdigest()
    assert {a["provider"] for a in audit["additional"]} == {"native_decide"}
    for name in ("PairHistory.Migration", "PairHistory.Upgrade", "PairScope.Both", "Timed.KeepsBehavior",
                 "Asset.MixedUpgrade", "Remote.Services Remote.quiet", "Timed.KeepsABI",
                 "TokenAccounts ∧", "Asset.ThroughUpgrade true EarlierPeers.creation1 EarlierPeers.runtime1",
                 "PairScope.VisitScope _root_.Provider1DSL.Token.methods rd1 wr1 peerInputs",
                 "Remote.Services P EarlierPeers.roles EarlierPeers.images",
                 "EarlierPeers.assigned a = LaterPeers.assigned (migrate a)",
                 "theorem delivered : ProjectDelivery"):
        assert name in text, name
    replacement = list(bytes.fromhex((second / "client/runtime.hex").read_text()))
    assert f"def replacement : Bytes := {replacement}\n" in text
    assert text.count("Asset.throughUpgrade ") == 1
    # One set of existential plan, router and endpoint witnesses for all histories.
    args = check_network(text, [1, 1])
    assert ("Asset.MixedUpgrade " + args + "\n      EarlierPeers.targets LaterPeers.targets "
            "EarlierPeers.roles EarlierPeers.images scopeInputs ∧") in text
    for package, count in ((first, 13), (second, 14)):
        abi = json.loads((package / "client/abi.json").read_bytes())
        names = [e["name"] for e in abi if e["type"] == "function"]
        assert len(names) == count and ("totalSupply" in names) == (count == 14)
        linked_text = (package / "Linked.lean").read_text()
        for key in ("client", "provider1"):
            for part in ("creation", "runtime"):
                raw = (package / key / (part + ".hex")).read_text()
                literal = str(list(bytes.fromhex(raw)))
                assert literal in text and literal in linked_text
    clone = folder / "mutated"
    shutil.copytree(second, clone)
    for path in ("client/runtime.hex", "provider1/creation.hex", "provider1/runtime.hex",
                 "Linked.lean", "Linked.lean.trust.json", "project.json"):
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
    parser.add_argument("--multiple-tokens", action="store_true", help="additional direct-entry migration replay")
    parser.add_argument("--unscoped", action="store_true", help="check migration without request lists")
    parser.add_argument("--packages", nargs=2, type=Path, metavar=("OLD", "NEW"))
    args = parser.parse_args()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestTransition)
    if not unittest.TextTestRunner().run(suite).wasSuccessful():
        raise SystemExit(1)
    if args.linked or args.packages:
        with TemporaryDirectory() as tmp:
            linked(Path(tmp), args.packages)
    if args.multiple_tokens:
        with TemporaryDirectory() as tmp:
            multiple_tokens(Path(tmp))
    if args.unscoped:
        with TemporaryDirectory() as tmp:
            multiple_tokens(Path(tmp), scoped=False)
