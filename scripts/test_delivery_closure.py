"""Check delivery types, owners, ABI roots and statement inventory controls."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

import delivery_closure as closure
import verify


# These prove indexed table transport through the proxy. They do not
# instantiate the scalar Auto deployment or peer-call profiles.
INDEXED_UPGRADES = {"upgrade-indexed", "upgrade-indexed-runtime", "upgrade-indexed-launch",
                    "upgrade-indexed-batch", "upgrade-indexed-batch-launch",
                    "upgrade-indexed-series", "upgrade-indexed-batch-series"}


def elaborate(base, name, text):
    path = base / (name + ".lean")
    path.write_text(text)
    return subprocess.run(["lean", "--trust=0", f"--root={base}", "-o",
                           base / (name + ".olean"), path], cwd=verify.ROOT,
                          capture_output=True, env=verify.environment(base), text=True)


class Inventories(unittest.TestCase):
    def test_profile_counts(self):
        count = len(closure.policies()[1])
        guide = (closure.TRUSTED / "README.md").read_text()
        evidence = (closure.TRUSTED.parent / "design/legacy-evidence.md").read_text()
        self.assertIn(f"{count} verifier profiles", " ".join(guide.split()))
        self.assertIn(f"{count} delivery and property profiles", " ".join(evidence.split()))
        table = guide.split("| Family | Profiles | Scope |", 1)[1].split("\n\n", 1)[0]
        self.assertEqual(count, sum(int(row.split("|")[2]) for row in table.splitlines()[2:]))

    def test_exact_reports(self):
        groups, profiles = closure.policies()
        self.assertTrue({"auto-Batch", "property-model", "market", "three", "upgrade-ProxyRights"} <= profiles.keys())
        for profile in profiles:
            with self.subTest(profile=profile):
                roots = closure.policy(profile)
                self.assertEqual(len(roots), 2)
                self.assertTrue(all(roots.values()))
                rows = [closure.PREFIX + json.dumps([k, sorted(v)]) + "\n" for k, v in roots.items()]
                good = "".join(rows)
                closure.validate("unrelated output\n" + good, profile)
                for bad in ("", rows[0], rows[1], good + rows[1],
                            good.replace("exportABI", "delivered"), good.replace("Hence.DSL.", "Hence.New.", 1),
                            good.replace(', [', ', ["Hence.Surprise", ', 1),
                            good + closure.PREFIX + '["bogus"]'):
                    with self.assertRaises(ValueError):
                        closure.validate(bad, profile)
        self.assertNotIn("Hence.EVM.Machine", groups["property-model"])
        self.assertIn("Hence.EVM.Machine", groups["property-Deploy"])
        self.assertEqual(groups["library-routing"] - groups["library"], {"Hence.Proof.LibraryHash"})

    def test_source_properties(self):
        for profile in ("property-model", "property-ratio", "property-binary", "property-factory", "issuance"):
            roots = closure.policy(profile)
            for modules in roots.values():
                self.assertFalse(any(m.startswith(("Hence.EVM.", "Hence.World.", "Hence.IR."))
                                     for m in modules), profile)
        groups, _ = closure.policies()
        self.assertEqual(groups["three-create"], groups["three-history-requests"])
        self.assertTrue({"Hence.IR.Auto.Batch.ProjectInputs", "Hence.ThreePool.Launch"}
                        <= groups["three-history"])
        self.assertEqual(groups["book-local"], groups["book-local-stored"])
        self.assertNotEqual(closure.policy("book-local"), closure.policy("book-local-stored"))

    def test_network_settlement(self):
        groups, profiles = closure.policies()
        required = {"Hence.IR.Auto.JournalRollback", "Hence.IR.Auto.Rollback"}
        for profile in ("book", "market", "market-factory-requests-cover", "three-history-cover"):
            self.assertIn(profile, profiles)
            self.assertLessEqual(required, groups[profile])
        self.assertTrue(required.isdisjoint(groups["property-model"]))
        for profile in profiles:
            roots = closure.policy(profile)
            for claim, modules in roots.items():
                if "Hence.IR.Auto.ServiceAuto" not in modules:
                    continue
                with self.subTest(profile=profile, claim=claim):
                    self.assertLessEqual(required, modules)
                    changed = {**roots, claim: modules - {"Hence.IR.Auto.JournalRollback"}}
                    log = "".join(closure.PREFIX + json.dumps([k, sorted(v)]) + "\n"
                                  for k, v in changed.items())
                    with self.assertRaisesRegex(ValueError, "inventory mismatch"):
                        closure.validate(log, profile)

    def test_market_route_prefixes(self):
        # NetworkHistories carries AfterPrefixesAt. InputAudit also checks
        # concrete route inputs. Neither changes the ABI or entry-only claim.
        prefix = "Hence.Market.RouteInputProgress"
        check = "Hence.Market.Route.InputProgress"
        for profile in closure.policies()[1]:
            if not profile.startswith("market") or profile.startswith("market-factory"):
                continue
            roots = closure.policy(profile)
            for claim, modules in roots.items():
                with self.subTest(profile=profile, claim=claim):
                    network = claim == "Hence.Request.Required" and not profile.startswith("market-entry")
                    self.assertEqual(prefix in modules, network)
                    self.assertEqual(check in modules, network and profile.endswith("-cover"))
                    for module in (prefix, check):
                        changed = {**roots, claim: modules ^ {module}}
                        log = "".join(closure.PREFIX + json.dumps([k, sorted(v)]) + "\n"
                                      for k, v in changed.items())
                        with self.assertRaisesRegex(ValueError, "inventory mismatch"):
                            closure.validate(log, profile)

    def test_market_input_audit(self):
        groups, _ = closure.policies()
        claim = "Hence.Request.Required"
        # NetworkHistories requires inPlan even without a supplied replay.
        for profile in ("market", "market-model"):
            self.assertIn("Hence.IR.Auto.ServiceAdmits", closure.policy(profile)[claim])
        for suffix in ("", "-compare", "-requests", "-compare-requests"):
            base = "market-replay-model" + suffix
            profile = base + "-cover"
            roots = closure.policy(profile)
            self.assertIn("Hence.IR.Auto.ServiceAdmits", groups[base])
            for name in ("Hence.Market.InputBook", "Hence.Market.BookFrames", "Hence.IR.Auto.ServiceSchedule"):
                with self.subTest(profile=profile, missing=name):
                    self.assertNotIn(name, groups[base])
                    self.assertIn(name, roots[claim])
                    changed = {**roots, claim: roots[claim] - {name}}
                    log = "".join(closure.PREFIX + json.dumps([k, sorted(v)]) + "\n"
                                  for k, v in changed.items())
                    with self.assertRaisesRegex(ValueError, "inventory mismatch"):
                        closure.validate(log, profile)

    def test_three_pool_row_inventory(self):
        # All pool claims depend on groups and their inferred method rows.
        # The ABI exporter only reads the source interface.
        name = "Hence.IR.Auto.Inference"
        for profile, (_, abi) in closure.policies()[1].items():
            for claim, modules in closure.policy(profile).items():
                required = abi == "abi-three" and claim == "Hence.Request.Required"
                with self.subTest(profile=profile, claim=claim):
                    self.assertEqual(name in modules, required)
                    if required:
                        changed = closure.policy(profile)
                        changed[claim].remove(name)
                        log = "".join(closure.PREFIX + json.dumps([k, sorted(v)]) + "\n"
                                      for k, v in changed.items())
                        with self.assertRaisesRegex(ValueError, "inventory mismatch"):
                            closure.validate(log, profile)

    def test_three_pool_budgets(self):
        groups, _ = closure.policies()
        for name, modules in groups.items():
            if name.startswith("three-"):
                with self.subTest(profile=name):
                    self.assertEqual("Hence.IR.Auto.Batch.JournalSettlement" in modules, name != "three-linked")
                    for side in ("Move", "Read"):
                        self.assertIn(f"Hence.IR.Auto.Batch.{side}Budgets", modules)
                        if name != "three-linked":
                            self.assertIn(f"Hence.ThreePool.{side}Budgets", modules)

    def test_three_pool_input_audit(self):
        groups, _ = closure.policies()
        claim = "Hence.Request.Required"
        name = "Hence.IR.Auto.Batch.JournalInputAudit"
        for base in ("three-history", "three-history-requests", "three-create"):
            profile = base + "-cover"
            roots = closure.policy(profile)
            with self.subTest(profile=profile):
                self.assertNotIn(name, groups[base])
                self.assertEqual(groups[profile], groups[base] | {name, "Hence.IR.Auto.Batch.JournalCoverage"})
                changed = {**roots, claim: roots[claim] - {name}}
                log = "".join(closure.PREFIX + json.dumps([k, sorted(v)]) + "\n"
                              for k, v in changed.items())
                with self.assertRaisesRegex(ValueError, "inventory mismatch"):
                    closure.validate(log, profile)

    def test_book_history(self):
        groups, _ = closure.policies()
        for base in ("book", "book-local"):
            old, new = base + "-stored", base + "-history"
            self.assertEqual(groups[new], groups[old] | {"Hence.IR.Auto.Batch.PairReplay"})
            self.assertEqual(closure.policy(new)["Hence.Request.exportABI"],
                             closure.policy(old)["Hence.Request.exportABI"])
            root = next(iter(closure.policy(new))).split(".")[-1]
            self.assertEqual(closure.CLAIMS[root][1], ("SupplyDelivery", ("StoredSupply", "RequestedHistory")))
            log = "".join(closure.PREFIX + json.dumps([k, sorted(v)]) + "\n" for k, v in closure.policy(old).items())
            with self.assertRaisesRegex(ValueError, "inventory"):
                closure.validate(log, new)

    def test_deployment_uniqueness(self):
        groups, profiles = closure.policies()
        for profile in profiles:
            if profile in INDEXED_UPGRADES:
                self.assertIn("Hence.IR.Auto.Relation.Migration", groups[profile], profile)
                self.assertIn("Hence.IR.Auto.Relation.Runtime", groups[profile], profile)
                self.assertIn("Hence.IR.Auto.RelationSource", groups[profile], profile)
            elif profile.startswith(("auto-", "upgrade-")) or profile in (
                    "property-Parameter", "property-Deploy", "property-Batch", "property-ratio-linked",
                    "property-relation-batch"):
                self.assertIn("Hence.DSL.Determinism", groups[profile], profile)
            elif profile.startswith("property-"):
                self.assertNotIn("Hence.DSL.Determinism", groups[profile], profile)

    def test_pool_suffixes(self):
        groups, profiles = closure.policies()
        for name in profiles:
            if name == "market" or name.startswith("market-"):
                self.assertIn("Hence.IR.GatedServiceTail", groups[name], name)
            if name == "three" or name.startswith("three-"):
                self.assertIn("Hence.IR.FixedTail", groups[name], name)

    def test_bounded_reader_extensions(self):
        groups, _ = closure.policies()
        for profile in ("ProxyReaders", "ProxyFunded", "ProxyRights", "ProxyClients"):
            modules = groups["upgrade-" + profile]
            self.assertLess(groups["upgrade-BoundedSequence"], modules, profile)
            self.assertNotIn("Hence.IR.Auto.MigrationRelay", modules, profile)

    def test_static_readers(self):
        groups, _ = closure.policies()
        profile = "upgrade-StaticReaders"
        delivery, abi = "Hence.Request.Delivery", "Hence.Request.exportABI"
        roots = closure.policy(profile)
        self.assertLess(groups["upgrade-StaticDeployment"], roots[delivery])
        self.assertIn("Hence.IR.Auto.MigrationReader", roots[delivery])
        self.assertNotIn("Hence.IR.Auto.BoundedDeploy", roots[delivery])
        self.assertEqual(roots[abi], groups["abi-readers"] | groups["abi-factory"])
        funded = closure.policy("upgrade-StaticFunded")
        self.assertEqual(funded[abi], roots[abi])
        self.assertEqual(funded[delivery] - roots[delivery],
                         (groups["upgrade-ProxyFunded"] - groups["upgrade-ProxyReaders"]) |
                         {"Hence.IR.Auto.StaticReadersGas"})
        self.assertLess(roots[delivery], funded[delivery])
        log = "".join(closure.PREFIX + json.dumps([k, sorted(v)]) + "\n" for k, v in roots.items())
        with self.assertRaisesRegex(ValueError, "inventory mismatch"):
            closure.validate(log, "upgrade-StaticFunded")
        for other in ("abi-readers", "abi-factory"):
            rows = roots | {abi: groups[other]}
            log = "".join(closure.PREFIX + json.dumps([k, sorted(v)]) + "\n" for k, v in rows.items())
            with self.assertRaisesRegex(ValueError, "inventory mismatch"):
                closure.validate(log, profile)

    def test_peer_suffixes(self):
        groups, _ = closure.policies()
        for name, modules in groups.items():
            if name in INDEXED_UPGRADES:
                self.assertIn("Hence.IR.Auto.MigrationProxy", modules, name)
                self.assertNotIn("Hence.IR.Auto.MigrationRelay", modules, name)
                for required in ("BoundedABI", "BoundedRelay", "ProxyWidths", "MigrationAdmin"):
                    self.assertIn("Hence.IR.Auto." + required, modules, name)
            elif name.startswith("upgrade-") or name in ("view-Linked", "view-Version"):
                self.assertIn("Hence.IR.Auto.Extension", modules, name)

    def test_indexed_budgets(self):
        from auto_relation import request
        from verify_auto import replay_targets
        for batch in (False, True):
            profile = "auto-relation" + ("-batch" if batch else "") + "-gas"
            module = "ConstructorGas" if batch else "CreationGas"
            abi = [{"type": "function", "name": "grant"}]
            if batch:
                abi.append({"type": "constructor", "inputs": [{"type": "uint256"}]})
            def statement(fees, limit):
                return request(b"", b"\x01", b"\x02", abi=json.dumps(abi), batch=batch,
                               fees=fees, creation_limit=limit)
            with self.subTest(profile=profile):
                expected, binding = statement([70916], 96435)
                self.assertIn('IR.Auto.GasSpec d j f [("grant", 70916)]', expected)
                self.assertIn("IR.Auto.Relation.Fulfilled", expected)
                self.assertIn("IR.Auto.Relation.fulfill", binding)
                self.assertIn(f"IR.Auto.{module} [1] code " + ("1 " if batch else "") + "96435", expected)
                targets = replay_targets(expected, "import Hence.IR.Auto.Relation.World")
                for name in ("Relation.Funding", module):
                    root = "Hence.IR.Auto." + name
                    self.assertIn(root, targets)
                    self.assertIn(root, closure.policy(profile)["Hence.Request.Delivery"])
                for fees, limit in ((None, 9), ([1], None), ([1, 2], 9), ([True], 9), ([0], 2**64)):
                    with self.assertRaises(ValueError):
                        statement(fees, limit)

    def test_indexed_histories(self):
        from auto_relation import request
        from verify_auto import replay_targets
        for batch in (False, True):
            profile = "auto-relation" + ("-batch" if batch else "")
            claim = "Factory" if batch else "Plain"
            module = "Hence.IR.Auto.Relation.Lifecycle" + (".Factory" if batch else "")
            with self.subTest(profile=profile):
                expected, binding = request(b"", b"\x01", b"\x02", batch=batch)
                self.assertIn(f"IR.Auto.Relation.Lifecycle.{claim} ", expected)
                self.assertIn(f"IR.Auto.Relation.Lifecycle.{claim.lower()} Generated.verified", binding)
                self.assertIn(module, replay_targets(expected, "import Hence.IR.Auto.Relation.World"))
                roots = closure.policy(profile)
                for missing in (module, "Hence.World.Series", "Hence.Proof.Activate", "Hence.DSL.Property"):
                    self.assertIn(missing, roots["Hence.Request.Delivery"])
                    log = "".join(closure.PREFIX + json.dumps([k, sorted(v - {missing})]) + "\n"
                                  for k, v in roots.items())
                    with self.assertRaisesRegex(ValueError, "inventory mismatch"):
                        closure.validate(log, profile)

    def test_indexed_forwarding(self):
        groups, _ = closure.policies()
        delegated = {"Hence.IR.Auto.Relation.MigrationCalls", "Hence.IR.Auto.ProxyJournal",
                     "Hence.IR.Auto.Extension", "Hence.IR.Auto.Relation.World", "Hence.World.Execution"}
        self.assertFalse(delegated & groups["upgrade-indexed"])
        self.assertLessEqual(delegated, groups["upgrade-indexed-runtime"])
        roots = closure.policy("upgrade-indexed-runtime")
        initial = {"Hence.EVM.CreateAddress", "Hence.IR.Auto.CreationGas", "Hence.IR.Auto.MigrationDeploy",
                   "Hence.IR.Auto.Relation.MigrationDeploy", "Hence.Proof.Account.Proxy.Certified",
                   "Hence.Proof.Activate"}
        self.assertEqual(groups["upgrade-indexed-launch"], groups["upgrade-indexed-series"] | initial)
        log = "".join(closure.PREFIX + json.dumps([k, sorted(v)]) + "\n" for k, v in roots.items())
        with self.assertRaisesRegex(ValueError, "inventory mismatch"):
            closure.validate(log, "upgrade-indexed-launch")
        roots["Hence.Request.Delivery"] = roots["Hence.Request.Delivery"] - delegated
        log = "".join(closure.PREFIX + json.dumps([k, sorted(v)]) + "\n" for k, v in roots.items())
        with self.assertRaisesRegex(ValueError, "inventory mismatch"):
            closure.validate(log, "upgrade-indexed-runtime")

    def test_indexed_series(self):
        groups, _ = closure.policies()
        history = {"Hence.IR.Auto.MigrationHistory", "Hence.IR.Auto.MigrationReaderGas",
                   "Hence.IR.Auto.Relation.MigrationSeries", "Hence.World.Series"}
        for base, single in (("upgrade-indexed", "upgrade-indexed-runtime"),
                             ("upgrade-indexed-batch", "upgrade-indexed-batch")):
            pair = base + "-series"
            self.assertEqual(groups[pair], groups[single] | history)
            self.assertFalse(history & groups[single])
            self.assertLess(groups[pair], groups[base + "-launch"])
            for profile in (pair, base + "-launch"):
                roots = closure.policy(profile)
                for missing in history:
                    with self.subTest(profile=profile, missing=missing):
                        # Preserve the launch and per-call certificates when
                        # testing omission of an individual history dependency.
                        log = "".join(closure.PREFIX + json.dumps([k, sorted(v - {missing})]) + "\n"
                                      for k, v in roots.items())
                        with self.assertRaisesRegex(ValueError, "inventory mismatch"):
                            closure.validate(log, profile)

    def test_indexed_constructor(self):
        groups, _ = closure.policies()
        batch = groups["upgrade-indexed-batch"]
        launch = groups["upgrade-indexed-batch-launch"]
        self.assertLess({"Hence.IR.Auto.Relation.Mixed", "Hence.IR.Auto.Relation.MigrationBatch",
                         "Hence.IR.Auto.Relation.MigrationCalls", "Hence.IR.Auto.Batch.Deploy"}, batch)
        self.assertLess(batch, launch)
        self.assertIn("Hence.IR.Auto.Relation.MigrationBatchDeploy", launch - batch)
        self.assertIn("Hence.EVM.CreateAddress", launch - batch)
        for suffix in ("", "-launch"):
            mode = "upgrade-indexed-batch" + suffix
            roots = closure.policy(mode)
            self.assertEqual(roots["Hence.Request.exportABI"], groups["abi-factory"])
            roots["Hence.Request.Delivery"] = groups["upgrade-indexed-" + ("launch" if suffix else "runtime")]
            log = "".join(closure.PREFIX + json.dumps([k, sorted(v)]) + "\n" for k, v in roots.items())
            with self.assertRaisesRegex(ValueError, "inventory mismatch"):
                closure.validate(log, mode)

    def test_placement_profiles(self):
        groups, _ = closure.policies()
        claim, abi = "Hence.Request.Delivery", "Hence.Request.exportABI"
        for suffix in ("", "-routing"):
            direct = closure.policy("placement" + suffix)
            creation = closure.policy("placement-create" + suffix)
            self.assertEqual(direct[abi], creation[abi])
            self.assertEqual(direct[abi] - groups["abi-binary"], {"Hence.Proof.LibraryPlacement"})
            self.assertLess(groups["library" + suffix], direct[claim])
            self.assertIn("Hence.Proof.LibraryPlacement", direct[claim])
            self.assertEqual("Hence.Proof.LibraryHash" in direct[claim], bool(suffix))
            self.assertLess(direct[claim], creation[claim])
            self.assertIn("Hence.Proof.LibraryHistory", creation[claim] - direct[claim])
            for mode in ("placement", "placement-create"):
                base = closure.policy(mode + suffix)
                law = closure.policy(mode + suffix + "-property")
                self.assertEqual(base[abi], law[abi])
                self.assertEqual(law[claim] - base[claim],
                                 {"Hence.DSL.Property.Binary", "Hence.Proof.LibraryProperty"})
                self.assertLess(base[claim], law[claim])
                log = "".join(closure.PREFIX + json.dumps([k, sorted(v)]) + "\n" for k, v in base.items())
                with self.assertRaisesRegex(ValueError, "inventory mismatch"):
                    closure.validate(log, mode + suffix + "-property")
            log = "".join(closure.PREFIX + json.dumps([k, sorted(v)]) + "\n" for k, v in direct.items())
            with self.assertRaisesRegex(ValueError, "inventory mismatch"):
                closure.validate(log, "placement-create" + suffix)

    def test_static_profiles(self):
        basic, linked, pinned = [closure.policy("static-" + name)
                                 for name in ("Standalone", "Linked", "Pinned")]
        claim, abi = "Hence.Request.Delivery", "Hence.Request.exportABI"
        self.assertLess(basic[claim], linked[claim])
        self.assertEqual(linked[claim], pinned[claim])
        self.assertEqual(basic[abi], linked[abi])
        self.assertLess(linked[abi], pinned[abi])
        self.assertIn("Hence.DSL.Checked", pinned[abi] - linked[abi])
        log = "".join(closure.PREFIX + json.dumps([k, sorted(v)]) + "\n" for k, v in linked.items())
        with self.assertRaisesRegex(ValueError, "inventory mismatch"):
            closure.validate(log, "static-Pinned")

    def test_view_profiles(self):
        plain, linked, version = [closure.policy("view-" + name)
                                  for name in ("Package", "Linked", "Version")]
        claim, abi = "Hence.Request.Delivery", "Hence.Request.exportABI"
        for root in (claim, abi):
            self.assertLess(plain[root], linked[root])
            self.assertLess(linked[root], version[root])
        self.assertIn("Hence.Proof.ViewRouter.Report", plain[abi])
        self.assertIn("Hence.DSL.Source.Json", linked[abi] - plain[abi])
        self.assertEqual(version[abi] - linked[abi], {"Hence.DSL.Source.Factory"})
        self.assertIn("Hence.DSL.Determinism", linked[claim] - plain[claim])
        self.assertIn("Hence.IR.Auto.Version", version[claim] - linked[claim])
        # Reporting a constructor for a fixed peer must fail even when its
        # implementation statement and both root names are otherwise correct.
        mixed = {claim: linked[claim], abi: version[abi]}
        log = "".join(closure.PREFIX + json.dumps([k, sorted(v)]) + "\n" for k, v in mixed.items())
        with self.assertRaisesRegex(ValueError, "inventory mismatch"):
            closure.validate(log, "view-Linked")

    def test_upgrade_abi(self):
        profile = "upgrade-RetainedVersion"
        fixed = closure.policy(profile)
        constructor = closure.policy((profile, "abi-factory"))
        self.assertEqual(fixed["Hence.Request.Delivery"], constructor["Hence.Request.Delivery"])
        self.assertNotEqual(fixed["Hence.Request.exportABI"], constructor["Hence.Request.exportABI"])
        clients = closure.policy("upgrade-ProxyClients")
        self.assertEqual(clients["Hence.Request.exportABI"], closure.policy("upgrade-ProxyReaders")["Hence.Request.exportABI"])
        self.assertEqual(clients["Hence.Request.Delivery"] - closure.policy("upgrade-ProxyRights")["Hence.Request.Delivery"],
                         {"Hence.IR.Auto.MigrationClients", "Hence.Proof.Bundle.Launch"})
        for key in ("unknown", ("auto-Deploy", "abi-factory"), (profile, "abi-market"), ("market-factory", None)):
            with self.assertRaises(ValueError):
                closure.instrument("", key)

    def test_factory(self):
        claim, abi = "Hence.Request.Required", "Hence.Request.exportABI"
        base = closure.policy("market-factory")
        history = closure.policy("market-factory-history")
        self.assertEqual(base[abi], history[abi])
        self.assertLess(closure.policy("market")[abi], base[abi])
        self.assertEqual(history[claim], base[claim] | {"Hence.IR.Auto.Batch.LeafBudget"})
        self.assertNotIn("Hence.IR.Auto.Batch.LeafBudget", base[claim])
        for profile in closure.FACTORY:
            roots = closure.policy(profile)
            for key, name in ((claim, "Hence.Market.FactoryHistory"), (claim, "Hence.IR.Auto.FactoryLink"),
                              (claim, "Hence.IR.Auto.FactoryStart"), (claim, "Hence.IR.Auto.FactorySeries"),
                              (claim, "Hence.Market.Route.InputProgress"), (claim, "Hence.Market.RouteInputProgress"),
                              (claim, "Hence.IR.GatedServiceTail"), (claim, "Hence.Market.BookFrames"),
                              (claim, "Hence.IR.Auto.ServiceAdmits"), (claim, "Hence.IR.Auto.ServiceLocalInputs"),
                              (claim, "Hence.IR.Auto.JournalBudget"),
                              (abi, "Hence.IR.Auto.AtomicFactory"), (abi, "Hence.DSL.Service.Json")):
                with self.subTest(profile=profile, missing=name):
                    self.assertIn(name, roots[key])
                    changed = {**roots, key: roots[key] - {name}}
                    log = "".join(closure.PREFIX + json.dumps([k, sorted(v)]) + "\n"
                                  for k, v in changed.items())
                    with self.assertRaisesRegex(ValueError, "inventory mismatch"):
                        closure.validate(log, profile)

    def test_factory_claim(self):
        # These small definitions and every weaker variant are provable and
        # have identical module sets. Exercise the actual probe without Lake.
        atoms = """Market.ModelDelivery IR.Auto.AtomicFactory.Deployment IR.Auto.AtomicFactory.Installation
          IR.Auto.FactoryEntry.Dispatch IR.Auto.FactoryEntry.Rejects IR.Auto.FactoryEntry.Lookup
          IR.Auto.FactoryEntry.Duplicate IR.Auto.FactoryEntry.ToCreate IR.Auto.FactoryRun.AllCreates
          Registry.Setup.Adapter.Creates""".split()
        defs = "".join(f"def {name} : Prop := True\n" for name in atoms)
        defs += "".join(f"def Request.{name} : Nat := 0\n"
                        for name in ("initFactory", "codeFactory", "boot", "body", "net", "records", "chosen"))
        template = """namespace Hence
""" + defs + """
def DSL.Exchange.Full.program : Nat := 0
def IR.GatedService.TailIndependent (_ _ : Nat) : Prop := True
def IR.Auto.FactoryLink.Refines (_ _ _ _ _ : Nat) : Prop := True
def Market.FactoryHistory.Supports (_ _ _ _ _ _ : Nat) : Prop := True
def Market.FactoryHistory.SupportsStart (_ _ _ _ _ _ : Nat) : Prop := True
def IR.Auto.FactorySeries.Profile.mk (_ _ _ _ _ _ : Nat) := 0
def IR.Auto.AtomicFactory.Network.factory (_ : Nat) := 0
def Market.FactoryHistory.Selected (_ _ _ : Nat) : Prop := True
def Market.FactoryHistory.Covered (_ _ _ : Nat) : Prop := True
def EVM.Deployment.run (_ _ _ _ _ _ : Nat) := 0
def EVM.Deployment.Receipt.created (_ _ _ : Nat) := 0
def IR.Auto.AtomicFactory.checked (_ _ _ _ : Nat) := true
end Hence
namespace Hence.Request
def Required : Prop := 0 = 0 ∧ 0 = 0 ∧ """ + " ∧ ".join(atoms) + """ ∧
  IR.Auto.FactoryLink.Refines net codeFactory boot body 0 ∧ @TAIL@
#eval IO.println ("ABI " ++ (
  "[]"))
end Hence.Request
"""
        support = "Market.FactoryHistory.Supports initFactory net codeFactory boot body 0"
        start = "Market.FactoryHistory.SupportsStart initFactory net codeFactory boot body 0"
        both = support + " ∧ " + start
        complete = both + " ∧ IR.GatedService.TailIndependent body DSL.Exchange.Full.program"
        history = complete + """ ∧
  EVM.Deployment.run initFactory 0 0 0 0 0 = EVM.Deployment.Receipt.created codeFactory 0 0 ∧
  IR.Auto.AtomicFactory.checked net 0 boot records = true"""
        binding = """import Expected
namespace Hence.Request
theorem delivered : Required := by repeat constructor
end Hence.Request
"""
        plain, extended, journal, cover = closure.FACTORY
        args = ("initFactory (IR.Auto.FactorySeries.Profile.mk net codeFactory boot body 0 "
                "(IR.Auto.AtomicFactory.Network.factory net)) chosen")
        selected = complete + " ∧ Market.FactoryHistory.Selected " + args
        covered = selected + " ∧ Market.FactoryHistory.Covered " + args
        wrong = "wrong selected factory journal"
        cases = [(plain, complete, None), (extended, history, None),
                 (journal, selected, None), (cover, covered, None),
                 (journal, complete, wrong), (cover, selected, wrong),
                 (journal, selected.replace("factory net", "factory body"), wrong),
                 (cover, covered.removesuffix("chosen") + "net", wrong),
                 (cover, covered.replace("body 0 (", "body 1 ("), wrong),
                 (plain, complete.replace(support, "True"), "wrong factory support claim"),
                 (plain, complete.replace("boot body", "body boot"), "wrong factory support claim"),
                 (plain, complete.replace(both, support), "wrong factory start claim"),
                 (plain, complete.replace(start, "True"), "wrong factory start claim"),
                 (plain, complete.replace(start, start.replace("body 0", "body 1")), "wrong factory start claim"),
                 (plain, complete.replace("Independent body", "Independent codeFactory"), "wrong exchange tail claim"),
                 (extended, history.replace(complete, both), "wrong factory history claim"),
                 (extended, complete, "wrong factory history claim"),
                 (extended, history.replace("records", "0"), "wrong factory history inputs"),
                 (extended, history.replace("created codeFactory", "created initFactory"),
                  "wrong factory deployment receipt")]
        with TemporaryDirectory() as tmp:
            base = Path(tmp)
            for profile, tail, error in cases:
                with self.subTest(profile=profile, tail=tail):
                    spec = closure.prepare(template.replace("@TAIL@", tail), profile)
                    result = elaborate(base, "Expected", spec)
                    self.assertEqual(result.returncode, 0, result.stdout)
                    self.assertIn("ABI []", result.stdout)
                    result = elaborate(base, "Request", closure.instrument(binding, profile))
                    log = result.stdout + result.stderr
                    if error:
                        self.assertNotEqual(result.returncode, 0, log)
                        self.assertIn(error, log)
                    else:
                        self.assertEqual(result.returncode, 0, log)
                        self.assertEqual(log.count(closure.PREFIX), 2, log)

    def test_protocol_profiles(self):
        profiles = closure.policies()[1]
        selected = {p for p, (name, abi) in profiles.items()
                    if name == "Required" and abi in ("abi-market", "abi-three") and p not in closure.FACTORY}
        self.assertEqual(len(selected), 20)
        for p in selected:
            with self.subTest(profile=p):
                code = closure.instrument("", p)
                self.assertIn("checkParts target `Hence.Request.requiredClauses", code)
                self.assertNotIn("@INPUTS@", code)
                self.assertNotIn("@DELIVERY@", code)
                self.assertEqual("entryCoverage.any" in code, p.endswith("-cover"))
                if p.startswith("market"):
                    self.assertEqual("Market.ModelDelivery" in code, "-model" in p)
                    self.assertEqual("checkParts `Hence.Request.NetworkDelivery" in code, "-replay" in p)
                    self.assertEqual("Book.Selected" in code, "-requests" in p)
                    self.assertEqual("installed Original.trace" in code, "-compare" in p)
                    self.assertEqual("Book.InputAudit" in code, p.endswith("-cover"))
                    if p.endswith("-cover"):
                        inputs = "selected" if "-requests" in p else "workload"
                        self.assertIn("Book.InputAudit serviceRoots plan creator tokenSites launched " + inputs, code)
                else:
                    self.assertIn("DSL.ThreePool.PublicRealized publicSource", code)
                    self.assertEqual("Participants.InputAudit" in code, p.endswith("-cover"))
                    history = p not in ("three", "three-linked")
                    self.assertEqual("ThreePool.Launch.Supports boot body init1 init2" in code, history)
                    self.assertEqual("ThreePool.Launch.check launchInputs = true" in code, history)
                    self.assertEqual(code.count("JournalReplay.Participants.Closed "), 2 if history else 0)
                    for side in ("Read", "Move"):
                        self.assertEqual(side + "Forecast.Supported" in code, p != "three")
                        self.assertEqual(side + "Forecast.After" in code, history)
                        self.assertEqual(side + "Forecast.FundedAfter" in code, history)

    def test_protocol_claims(self):
        # Same theorem type, modules and declarations in every case.
        # Two different image constants even have the same value.
        template = """namespace Hence
def Market.ModelDelivery (_ _ _ _ _ : Nat) : Prop := True
def Market.NetworkHistories (_ : Nat) : Prop := True
def DSL.Exchange.Full.program : Nat := 0
def IR.GatedService.TailIndependent (_ _ : Nat) : Prop := True
namespace Request
def shares := 1
def base := 2
def actions := 3
def boot := 4
def body := 4
def Required : Prop :=
  Market.ModelDelivery shares base actions boot body ∧
  @HISTORY@ ∧
  IR.GatedService.TailIndependent body DSL.Exchange.Full.program
def exportABI : IO Unit := pure ()
end Request
end Hence
"""
        binding = """import Expected
namespace Hence.Request
theorem delivered : Required := by
  simp [Required, Market.ModelDelivery, Market.NetworkHistories, IR.GatedService.TailIndependent]
end Hence.Request
"""
        with TemporaryDirectory() as tmp:
            base = Path(tmp)
            for history, valid in [("Market.NetworkHistories body", True),
                                   ("(False → Market.NetworkHistories body)", False),
                                   ("Market.NetworkHistories boot", False)]:
                with self.subTest(history=history):
                    spec = elaborate(base, "Expected", template.replace("@HISTORY@", history))
                    self.assertEqual(spec.returncode, 0, spec.stdout + spec.stderr)
                    result = elaborate(base, "Request", closure.instrument(binding, "market-model"))
                    log = result.stdout + result.stderr
                    if valid:
                        self.assertEqual(result.returncode, 0, log)
                        self.assertEqual(log.count(closure.PREFIX), 2, log)
                    else:
                        self.assertNotEqual(result.returncode, 0, log)
                        self.assertIn("missing unconditional claim", log)

    def test_checked_type(self):
        # The extra premise does not add any module to the statement closure.
        # Check the type directly, even when a kernel-checked theorem exists.
        with TemporaryDirectory() as tmp:
            base = Path(tmp)
            module = """namespace Hence.Request
def Delivery : Prop := True
def LocalDelivery : Prop := True
def SupplyDelivery : Prop := True
def StoredSupply : Prop := True
def RequestedHistory : Prop := True
def exportABI : IO Unit := IO.println "ABI []"
end Hence.Request
"""
            result = elaborate(base, "Expected", module)
            self.assertEqual(result.returncode, 0, result.stdout)
            for statement, ok in (("theorem delivered : Delivery := True.intro", True),
                                  ("theorem delivered (h : Delivery) : Delivery := h", False),
                                  ("theorem delivered : True := True.intro", False),
                                  ("def delivered : Delivery := True.intro", False)):
                binding = f"import Expected\nnamespace Hence.Request\n{statement}\nend Hence.Request\n"
                result = elaborate(base, "Request", closure.instrument(binding, "auto-Deploy"))
                log = result.stdout + result.stderr
                if ok:
                    self.assertEqual(result.returncode, 0, log)
                    self.assertEqual(log.count(closure.PREFIX), 2, log)
                    with self.assertRaisesRegex(ValueError, "mismatch"):
                        closure.validate(log, "auto-Deploy")
                else:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("wrong delivery type or owner", log)

            # These goals have identical module sets and are all provable.
            stored = "(Delivery ∧ LocalDelivery) ∧ SupplyDelivery ∧ StoredSupply"
            statements = [("stored", stored, True),
                          ("stored", "Delivery ∧ LocalDelivery", False),
                          ("stored", "(LocalDelivery ∧ Delivery) ∧ SupplyDelivery ∧ StoredSupply", False),
                          ("history", stored + " ∧ RequestedHistory", True),
                          ("history", stored, False),
                          ("history", stored.replace("StoredSupply", "RequestedHistory ∧ StoredSupply"), False)]
            for suffix, goal, ok in statements:
                binding = f"""import Expected
namespace Hence.Request
theorem delivered : {goal} := by
  simp [Delivery, LocalDelivery, SupplyDelivery, StoredSupply, RequestedHistory]
end Hence.Request
"""
                result = elaborate(base, "Request", closure.instrument(binding, "book-local-" + suffix))
                log = result.stdout + result.stderr
                self.assertEqual(result.returncode == 0, ok, log)
                if not ok:
                    self.assertIn("wrong delivery type or owner", log)


if __name__ == "__main__":
    unittest.main()
