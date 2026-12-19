"""Fast link-variants tests. Set HENCE_LIQUIDITY_PACKAGE and HENCE_TOKEN_PACKAGE for Lean replay."""
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import fixed_pair_link as link


BASE = Path(__file__).resolve().parents[1] / "examples/fixed"
MARKET, TOKEN = BASE / "LiquidityMarket.lean", BASE / "Token.lean"
RULES, SCOPE = BASE / "LiquidityMarket.peers.rules", BASE / "LiquidityToken.scope.json"
FIELDS = ["coinX", "coinY", "shares"]


def inputs():
    """Small generation fixtures, without a live package or Lean compiler."""
    def item(source, methods, runtime):
        abi = [dict(type="function", name=name, inputs=[dict(type="uint256")] * count,
                    stateMutability="nonpayable", outputs=[]) for name, count in methods]
        files = {"Certificate.lean": "import Expected\n", "abi.json": json.dumps(abi),
                 "runtime.hex": runtime, "creation.hex": "00"}
        if source == MARKET:
            files["assumptions.json"] = '{"calls":[{}]}'
        return source.read_text(), source.stem, files

    return [item(MARKET, [("seed", 2), ("addLiquidity", 3), ("removeLiquidity", 3),
                          ("sellX", 2), ("sellY", 2)], "5f5c"),
            item(TOKEN, [("balanceOf", 1), ("transfer", 2), ("transferFrom", 3),
                         ("totalSupply", 0)], "5f3560e01c")]


class Variants(unittest.TestCase):
    def test_independent_full_statements(self):
        rows = link.fixed_pair_scope.read(SCOPE)
        options = [{}, dict(peer_requests=rows[:1]),
                   dict(peer_requests=rows, rules=link.read_rules(RULES, FIELDS))]
        for trust in (None, "native", "z3", "cvc5"):
            with self.subTest(trust=trust):
                args = (inputs(), FIELDS, [1, 1, 1], trust, ())
                plan = link.assemble_variants(*args, iter(options))
                _, spec, proof, _, _ = plan.base
                self.assertIn("def BaseDelivery", spec)
                self.assertIn("theorem routed", proof)
                self.assertNotIn("peerInputs", spec)
                for option, (source, (statement, evidence, binding)) in zip(options, plan.variants, strict=True):
                    self.assertEqual(source, "".join(link.assemble(*args, **option)[1:4]))
                    self.assertNotIn("import Certificate", statement)
                    self.assertNotIn("BaseDelivery", source)
                    self.assertIn("def Delivery", statement)
                    self.assertIn("Batch.PairCertificate", statement)
                    self.assertIn("ProjectSymbolic.Family init0 image0", statement)
                    self.assertIn("ProjectSymbolic.StaticAdmission init0 image0", statement)
                    self.assertIn("ProjectSymbolic.Automatic init0 image0", statement)
                    self.assertEqual(statement.count("ProjectSymbolic.providerDomain "), 3)
                    self.assertEqual(evidence.count("ProjectSymbolic.providerKeys"), 3)
                    self.assertIn("ProjectSymbolic.staticAdmission Client.paired fixed routed supplied", evidence)
                    self.assertIn("List.all_nil, leaf1", evidence)
                    self.assertIn("[peer0, peer1, peer2] rootDeploy", statement)
                    self.assertIn("ProjectSymbolic.family Client.paired.installed", evidence)
                    self.assertEqual(evidence.count("ProjectSymbolic.active valid selectedRoles"), 3)
                    self.assertIn("Batch.PairHistory.WithServices", statement)
                    self.assertEqual("PairScope.VisitScope" in statement, "peer_requests" in option)
                    self.assertEqual("Asset.MixedTripleHistory" in statement, "rules" in option)
                    self.assertIn("theorem verified : Delivery", evidence)
                    self.assertIn("theorem delivered : Delivery := PairLink.verified", binding)

    def test_scoped_ledger_keeps_conditional_history(self):
        # The peer scope is a specialization. Even when only one pair
        # is covered, a caller may discharge separation for a larger set.
        args = (inputs(), FIELDS, [1, 1, 1], "native", ())
        rules = link.read_rules(RULES, FIELDS)
        _, plain, *_ = link.assemble(*args, rules=rules)
        self.assertNotIn("GeneralSettlement", plain)
        _, scoped, proof, *_ = link.assemble(*args, rules=rules,
                                             peer_requests=link.fixed_pair_scope.read(SCOPE)[:1])
        general, delivery = scoped.split("def GeneralSettlement ", 1)[1].split("def Delivery", 1)
        self.assertIn("GeneralSettlement p0 rd0 wr0 Provider1.condition r1 gs1 rd1 wr1", delivery)
        self.assertIn("Batch.PairScope.VisitScope ", delivery)
        self.assertIn("Asset.scopedProvider init1 image1", scoped)
        self.assertIn("def provider1General (r w : List Nat) := Asset.provider init1 image1", scoped)
        self.assertIn("Asset.mixedScopedProvider init1 image1", scoped)
        self.assertIn("Asset.mixedProvider init1 image1", scoped)
        self.assertIn("Asset.mixedCheckStock ", proof)
        self.assertIn("Asset.mixedScopedCheckStock ", proof)
        self.assertNotIn("peerInputs", general)
        plain = plain.split("def Delivery", 1)[1]
        for clause in ("History", "MixedHistory", "TripleHistory", "MixedTripleHistory",
                       "CheckedStock", "MixedCheckedStock", "Complete", "MixedComplete"):
            def rows(text):
                return [line.strip().removesuffix(" ∧") for line in text.splitlines()
                        if line.strip().startswith(f"Batch.Asset.{clause} ")]
            self.assertTrue(rows(plain))
            self.assertEqual(rows(delivery), rows(plain))
            self.assertEqual(rows(general.replace("1General ", "1 ").replace("safe1", "Provider1.condition")),
                             rows(plain))

    def test_fresh_replay_and_independent_trust(self):
        plan = link.assemble_variants(inputs(), FIELDS, [1, 1, 1], "native", (), [{}, {}])
        with TemporaryDirectory() as tmp, patch.object(link.auto_trust, "replay") as replay:
            root = Path(tmp)
            (root / "Certificate.olean").write_bytes(b"not a trusted module")
            with self.assertRaisesRegex(ValueError, "missing variant trust"):
                plan.check(root)
            replay.assert_called_once()
            jobs = replay.call_args.kwargs["extensions"]
            self.assertEqual(replay.call_args.args[1].parent, root)
            self.assertEqual(len(jobs), 2)
            self.assertIsNot(jobs[0][-1], jobs[1][-1])
            for name, expected, proof, request, audit in jobs:
                self.assertIn("import Expected", expected)
                self.assertIn(f"import {name}Expected\nimport Certificate", proof)
                self.assertIn(f"import {name}Certificate", request)
                self.assertIn("collectAxioms `Hence.Request.delivered", request)
                with self.assertRaisesRegex(ValueError, "unapproved assumption"):
                    audit.collect({"Other.fact"}, "", 'HENCE_AXIOM {"name":"Other.fact","claim":"False"}')

    def test_invalid_outputs_or_late_package_failure_publish_nothing(self):
        peers = [(f, TOKEN, "provider") for f in FIELDS]
        with TemporaryDirectory() as tmp, patch.object(link.views, "join") as join:
            path = Path(tmp) / "proof.lean"
            for outputs in ([], [path, path], [path, path / "nested"],
                            [path, path.with_name("proof.lean.trust.json")]):
                with self.assertRaises(ValueError):
                    link.link_variants(MARKET, "client", peers, [link.Variant(p) for p in outputs], trust="native")
            join.assert_not_called()

            def reject(packages, trust, out, modules, replay, **kwargs):
                self.assertEqual(len(packages), 2)
                replay(inputs(), trust)
                raise ValueError("standalone receipt changed")
            join.side_effect = reject
            with patch.object(link.VariantPlan, "check", return_value=[("proof", None)] * 2):
                with self.assertRaisesRegex(ValueError, "receipt changed"):
                    link.link_variants(MARKET, "client", peers,
                                       [link.Variant(path), link.Variant(path.with_name("other"))])
            self.assertEqual(list(Path(tmp).iterdir()), [])

    def test_late_output_collision_preserves_other_writer(self):
        with TemporaryDirectory() as tmp:
            first, second = (Path(tmp) / name for name in ("first", "second"))
            second.write_text("other writer")
            variants = [link.Variant(first), link.Variant(second)]
            with self.assertRaises(FileExistsError):
                link._publish_variants(variants, [("proof", {"additional": []}) for _ in variants])
            self.assertEqual(list(Path(tmp).iterdir()), [second])
            self.assertEqual(second.read_text(), "other writer")

    @unittest.skipUnless(os.getenv("HENCE_LIQUIDITY_PACKAGE") and os.getenv("HENCE_TOKEN_PACKAGE"),
                         "requires native LiquidityMarket and Token packages")
    def test_two_live_scopes_and_invalid_rate(self):
        market, token = (Path(os.environ[k]) for k in ("HENCE_LIQUIDITY_PACKAGE", "HENCE_TOKEN_PACKAGE"))
        args = (MARKET, market, [(field, TOKEN, token) for field in FIELDS])
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            trades, subset = root / "trades.rules", root / "subset.json"
            trades.write_text(RULES.read_text().split("liquidity seed", 1)[0])
            subset.write_text(json.dumps(json.loads(SCOPE.read_text())[1:]))
            variants = [link.Variant(root / "all", peer_scope=SCOPE, flow_rules=RULES),
                        link.Variant(root / "trades", peer_scope=subset, flow_rules=trades)]
            link.link_variants(*args, variants, trust="native")
            for i, row in enumerate(variants):
                single = root / f"single{i}"
                link.link(*args, single, "native", (), peer_scope=row.peer_scope, flow_rules=row.flow_rules)
                for suffix in ("", ".trust.json"):
                    self.assertEqual(single.with_suffix(suffix).read_bytes(), row.out.with_suffix(suffix).read_bytes())
            trades.write_text(trades.read_text().replace("997 1000", "996 1000", 1))
            outputs = [link.Variant(root / "rejected" / row.out.name, peer_scope=row.peer_scope,
                                    flow_rules=row.flow_rules) for row in variants]
            with self.assertRaisesRegex(SystemExit, "could not verify observed product sellX coinX coinY 996"):
                link.link_variants(*args, outputs, trust="native")
            self.assertFalse((root / "rejected").exists())


if __name__ == "__main__":
    unittest.main()
