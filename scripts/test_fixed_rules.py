"""Exercise rule batching, a rejected last clause, and the one-proof interface."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import fem
import fixed_roles
import fixed_rules
from fixed_property import fixed

ROOT = fixed.ROOT
EXAMPLES = ROOT / "examples/fixed"


class Rules(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.folder = Path(tmp.name)
        self.doc = self.folder / "Count.rules"
        self.out = self.folder / "CountProof.lean"

    def test_parse(self):
        for text in ("", "# comment", "unknown x", "nondecreasing", "post increase",
                     "post ! n == 1", "sends sellX token.eval(1);", "constant x\nnondecreasing x",
                     "constant x\npost sellX x == x\npost sellX x == x # repeated",
                     "nondecreasing x/2", "post increase total := 0"):
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, "Count.rules"):
                self.doc.write_text(text)
                fixed_rules.read(self.doc)

    def test_invalid_roles(self):
        header = "token a\ntoken b\n"
        for clause in ("token", "token a", "token x y", "token s.address", "distinct a",
                       "distinct a b c", "distinct a a", "distinct a x", "distinct a b\ndistinct b a",
                       "product sell a b 997", "product sell a b 997 1000 extra", "product sell a b 3 2",
                       "product sell a b 0 0", "product sell a b -1 1", "product sell b b 1 1",
                       "product sell a x 1 1", "product sell a b 1 1\nproduct sell b a 1 1",
                       "funded extra", "funded\nfunded"):
            with self.subTest(clause=clause), self.assertRaisesRegex(ValueError, "Count.rules"):
                self.doc.write_text(header + clause)
                fixed_rules.read(self.doc)
        for clause in ("funded", "distinct a b", "product sell a b 1 1", "liquidity remove burn a b c n"):
            with self.subTest(clause=clause), self.assertRaisesRegex(ValueError, "require token"):
                self.doc.write_text("constant total\n" + clause)
                fixed_rules.read(self.doc)

    def test_liquidity_validation(self):
        header = "token x\ntoken y\ntoken lp\n"
        first = "liquidity add join x y lp issued"
        for clause in (first + " extra", first.rsplit(" ", 1)[0], "liquidity mint join x y lp issued",
                       "liquidity add join x x lp issued", "liquidity add join x y unknown issued",
                       "liquidity remove exit x y lp x", "liquidity remove exit x y lp s.issued",
                       "liquidity add _ x y lp issued", "liquidity add join x y lp _",
                       "liquidity add join x y issued[msg.sender] issued",
                       "liquidity add join x y lp[msg.sender] issued",
                       "liquidity add join x y local[msg.self] issued",
                       "liquidity add join x z local[msg.sender] issued",
                       "liquidity add join x x local[msg.sender] issued",
                       "liquidity add join x y [msg.sender] issued",
                       "liquidity seed start x y lp issued",
                       first + "\n" + first, first + "\nproduct join x y 1 1"):
            with self.subTest(clause=clause), self.assertRaisesRegex(ValueError, "Count.rules"):
                self.doc.write_text(header + clause)
                fixed_rules.read(self.doc)

    def test_liquidity_abi(self):
        from test_fixed_product_roles import item, method, TOKEN
        fields = ("x", "y", "lp")
        rows = (("add", "join", *fields, "issued"), ("remove", "exit", *fields, "issued"))
        args = ["uint256"] * 3
        add = method("join", *args)
        remove = method("exit", *args)
        for methods in ((add,), (remove, remove, add), (add, method("exit", *args, view=True)),
                        (add, method("exit", *args[:2])), (add, method("exit", "address", *args[1:])),
                        (add, dict(remove, outputs=[dict(type="bool")]))):
            with self.subTest(methods=methods), self.assertRaisesRegex(ValueError, "liquidity"):
                fixed_roles.obligation(item(*methods), fields, TOKEN, None, liquidity=rows)
        with self.assertRaisesRegex(ValueError, "interleaved"):
            fixed_roles.obligation(item(add, remove, reads=False), fields, TOKEN, None, liquidity=rows)
        imports, spec, proof, _ = fixed_roles.obligation(item(remove, add), fields, TOKEN, None, liquidity=rows)
        self.assertIn("import FormalEVM.IR.Auto.Batch.RoleLiquidity", imports)
        self.assertEqual(spec.count("Timed.LiquidityHistory [96, 2] [96, 1] pc "), 2)
        self.assertIn('Routing.methods[2] "join" .add ', spec)
        self.assertIn('Routing.methods[1] "exit" .remove ', spec)
        self.assertEqual(proof.count("verify_liquidity _root_.Routing.methods"), 2)
        self.assertEqual(proof.count("certified.liquidityHistory"), 2)
        self.assertIn("could not verify liquidity remove exit x y lp issued", proof)

    def test_local_shares(self):
        from test_fixed_product_roles import item, method, TOKEN
        rules = fixed_rules.read(EXAMPLES / "PoolShares.rules")
        self.assertEqual(rules.tokens, ("coinX", "coinY"))
        self.assertEqual(rules.distinct, (rules.tokens,))
        fields = (*rules.tokens, "shares[msg.sender]", "supply")
        self.assertEqual(rules.liquidity, (("seed", "seed", *fields),
                                           ("add", "addLiquidity", *fields),
                                           ("remove", "removeLiquidity", *fields)))
        methods = [method(row[1], *(["uint256"] * (2 if row[0] == "seed" else 3)))
                   for row in reversed(rules.liquidity)]
        for bad in (method("seed", "uint256", "uint256", "uint256"),
                    dict(methods[-1], outputs=[dict(type="uint256")])):
            with self.subTest(seed=bad), self.assertRaisesRegex(ValueError, "liquidity expects external seed"):
                fixed_roles.obligation(item(*methods[:-1], bad), rules.tokens, TOKEN, None,
                                       liquidity=rules.liquidity)
        imports, spec, proof, _ = fixed_roles.obligation(item(*methods), rules.tokens, TOKEN, None,
                                                         liquidity=rules.liquidity)
        self.assertIn("import FormalEVM.IR.Auto.Batch.RoleShares", imports)
        self.assertIn("import FormalEVM.IR.Auto.Batch.RoleSeed", imports)
        self.assertIn("Timed.SeedHistory [96, 2] [96, 1] pc ", spec)
        self.assertIn('Routing.methods[3] "seed" _root_.Routing.State.coinX ', spec)
        self.assertIn("verify_seed _root_.Routing.methods", proof)
        self.assertIn("certified.seedHistory", proof)
        self.assertEqual(spec.count("Timed.SharesHistory [96, 2] [96, 1] pc "), 2)
        self.assertEqual(spec.count("Routing.State.shares _root_.Routing.State.supply"), 3)
        self.assertIn('Routing.methods[2] "addLiquidity" .add ', spec)
        self.assertIn('Routing.methods[1] "removeLiquidity" .remove ', spec)
        self.assertEqual(proof.count("verify_shares _root_.Routing.methods"), 2)
        self.assertEqual(proof.count("certified.sharesHistory"), 2)

    def test_paired_economics(self):
        import fixed_pair_roles
        from test_fixed_product_roles import item, method, TOKEN
        rules = fixed_rules.read(EXAMPLES / "SharePool.rules")
        self.assertEqual(rules.tokens, ("coinX", "coinY"))
        self.assertEqual(rules.distinct, (rules.tokens,))
        self.assertEqual(len(rules.products), 2)
        self.assertEqual(len(rules.liquidity), 3)
        methods = [method(row[1], *(["uint256"] * (2 if row[0] == "seed" else 3)))
                   for row in reversed(rules.liquidity)]
        methods += [method(row[0], "uint256", "uint256") for row in reversed(rules.products)]
        _, name, files = item(*methods)
        imports, spec, proof, _ = fixed_pair_roles.obligation(
            name, files, "native", rules.tokens, TOKEN, False, distinct=rules.distinct,
            products=rules.products, liquidity=rules.liquidity)
        self.assertIn("import FormalEVM.IR.Auto.Batch.PairProduct", imports)
        self.assertIn("import FormalEVM.IR.Auto.Batch.PairLiquidity", imports)
        self.assertIn("def clientBoot : Bytes := [96, 2]", spec)
        self.assertIn("def clientRuntime : Bytes := [96, 1]", spec)
        for key, count in (("Product", 2), ("Shares", 2), ("Seed", 1)):
            self.assertEqual(spec.count(f"Batch.PairHistory.{key}History clientBoot clientRuntime p "), count)
            self.assertEqual(proof.count(f"FixedRequest.certified.{key.lower()}History"), count)
        for index, (method_name, field) in enumerate((
                ("removeLiquidity", ".remove"), ("addLiquidity", ".add"),
                ("seed", "_root_.Routing.State.coinX"), ("sellY", "_root_.Routing.State.coinY"),
                ("sellX", "_root_.Routing.State.coinX")), 1):
            self.assertIn(f'Routing.methods[{index}] "{method_name}" {field}', spec)
        self.assertEqual(spec.count(" 997 1000 ∧"), 2)
        self.assertEqual(proof.count("verify_product _root_.Routing.methods"), 2)
        self.assertIn("FixedRequest.certified.dialogueSeries fixed routed providers catalog", proof)
        self.assertNotIn("def funded ", spec)
        with self.assertRaisesRegex(ValueError, "gas schedule"):
            fixed_pair_roles.obligation(name, files, "native", rules.tokens, TOKEN, False, table=[])
        table = [(["quote(uint256)"], [12000]), (["sellX(uint256,uint256)"], [51234])]
        imports, spec, proof, _ = fixed_pair_roles.obligation(
            name, files, "native", rules.tokens, TOKEN, False,
            products=rules.products, liquidity=rules.liquidity, table=table)
        self.assertIn("import FormalEVM.IR.Auto.Batch.Funded", imports)
        self.assertIn("funded clientRuntime router FixedRequest.condition ∧", spec)
        self.assertIn("= some [12000]", spec)
        self.assertIn("= some [51234]", spec)
        self.assertIn("theorem schedule : funded FixedRequest.code FixedRequest.router FixedRequest.Safe", proof)
        self.assertIn("FixedRequest.readSemantics", proof)
        self.assertIn("FixedRequest.moveSemantics", proof)
        self.assertIn("providers, schedule,", proof)

    def test_markets(self):
        for name in ("QuotedMarket", "LiquidityMarket"):
            with self.subTest(name=name):
                rules = fixed_rules.read(EXAMPLES / f"{name}.rules")
                tokens = ("coinX", "coinY")
                pairs = (tokens,)
                liquidity = ()
                if name == "LiquidityMarket":
                    tokens += ("shares",)
                    pairs += (("coinX", "shares"), ("coinY", "shares"))
                    liquidity = (("add", "addLiquidity", *tokens, "supply"),
                                 ("remove", "removeLiquidity", *tokens, "supply"))
                self.assertEqual(rules.liquidity, liquidity)
                self.assertEqual(rules.tokens, tokens)
                self.assertEqual(rules.distinct, pairs)
                self.assertEqual(rules.products, (("sellX", "coinX", "coinY", "997", "1000"),
                                                  ("sellY", "coinY", "coinX", "997", "1000")))
                self.assertTrue(rules.funded)

    def test_seed_without_reads(self):
        from test_fixed_product_roles import item, method, TOKEN
        rules = fixed_rules.read(ROOT / "tests/FixedSeedOnly.rules")
        client = item(method("initial", "uint256", "uint256"), reads=False)
        imports, spec, proof, _ = fixed_roles.obligation(client, rules.tokens, TOKEN, None,
                                                        liquidity=rules.liquidity)
        self.assertIn("import FormalEVM.IR.Auto.Batch.RoleSeed", imports)
        self.assertNotIn("import FormalEVM.IR.Auto.Batch.RoleShares", imports)
        for claim in ("BoundTokenEffects", "DialogueHistory", "SeedHistory"):
            self.assertIn("Timed." + claim, spec)
        self.assertIn("verify_dialogues _root_.Routing.methods", proof)
        self.assertIn("verify_seed _root_.Routing.methods", proof)

    @unittest.skipUnless("--lean" in sys.argv, "requires Lean")
    def test_seed_certify(self):
        source = ROOT / "tests/FixedSeedOnly.lean"
        self.doc.write_text(source.with_suffix(".rules").read_text())
        args = ("certify", source, self.out, "--engine", "fixed", "--trust", "native")
        good = self.cli(*args)
        self.assertEqual(good.returncode, 0, good.stdout)
        proof = (self.out / "RoleLink.lean").read_text()
        claim = proof.split("def RoleDelivery : Prop :=", 1)[1].split("#eval", 1)[0]
        self.assertIn("Timed.BoundTokenEffects", claim)
        self.assertIn("Timed.SeedHistory", claim)
        self.assertIn('methods[0] "initial" _root_.FixedSeedOnly.State.first', claim)
        self.assertIn("Timed.DeployedApart", claim)
        self.assertIn("funded ", claim)

    def test_document(self):
        source = EXAMPLES / "Product.lean"
        rules = fixed_rules.read(source.with_suffix(".rules"))
        self.assertEqual((rules.order, rules.query), ("nondecreasing", "x*y"))
        spec, proof, request = rules.assemble(source, "z3", None)
        self.assertIn("def Delivery : Prop := Measure ∧ Post1 ∧ Post2 ∧ Sends1 ∧ Sends2", spec)
        self.assertIn("⟨deliveredMeasure, deliveredPost1, deliveredPost2, deliveredSends1, deliveredSends2⟩", request)
        self.assertEqual(proof.count("theorem checked"), 5)
        self.assertEqual(request.count("#print axioms delivered"), 1)
        self.assertEqual(spec.count("#eval IO.println"), 1)
        self.assertNotIn("IR.Auto", spec)
        self.assertNotIn("Certified", request)
        for name, expr in (*rules.posts, *rules.sends):
            self.assertIn(f'"{name}" from "{expr}"', spec)

    def cli(self, *args):
        return subprocess.run([sys.executable, "-B", "scripts/fem.py", *args, "--rules", self.doc],
                              cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    def test_ambiguous(self):
        source = EXAMPLES / "Count.lean"
        self.doc.write_text("nondecreasing total")
        for flags in (("prove", source),
                      ("prove", source, "--engine", "fixed", "--constant", "total"),
                      ("certify", source, self.out, "--engine", "fixed", "--post", "increase", "total == 0")):
            p = self.cli(*flags)
            self.assertNotEqual(p.returncode, 0, p.stdout)
            self.assertIn("--rules", p.stdout)
            self.assertFalse(self.out.exists())

    def test_compile_all_clauses(self):
        argv = ["fem", "certify", str(EXAMPLES / "Product.lean"), str(self.out), "--engine", "fixed",
                "--rules", str(self.doc)]
        model = (EXAMPLES / "Product.rules").read_text()
        for extra, roles in ((["--link-token"], ""), ([], (EXAMPLES / "QuotedMarket.rules").read_text()),
                             ([], (EXAMPLES / "LiquidityMarket.rules").read_text())):
            self.doc.write_text(model + "\n" + roles)
            rules = fixed_rules.read(self.doc)
            with patch.object(sys, "argv", argv + extra), patch("fixed_certify.certify") as certify:
                fem.main()
            certify.assert_called_once()
            args, opts = certify.call_args
            self.assertEqual(args[2], rules.query)
            self.assertEqual(opts["link_token"], bool(extra))
            self.assertEqual(opts["order"], rules.order)
            self.assertEqual(opts["funded"], rules.funded)
            for key in ("posts", "sends", "tokens", "products", "distinct", "liquidity"):
                self.assertEqual(tuple(opts[key]), getattr(rules, key))

    def test_reject_partial_document(self):
        self.doc.write_text("constant total\ndistinct a b\nfunded\ntoken a\ntoken b # after reference")
        source = EXAMPLES / "Count.lean"
        rules = fixed_rules.read(self.doc)
        self.assertEqual(rules.query, "total")
        self.assertEqual(rules.tokens, ("a", "b"))
        with self.assertRaisesRegex(ValueError, "require certify"):
            rules.assemble(source, None, None)
        for flags in ((), ("--package", self.folder / "unbuilt")):
            p = self.cli("prove", source, "--engine", "fixed", "--out", self.out, *flags)
            self.assertNotEqual(p.returncode, 0, p.stdout)
            self.assertIn("require certify", p.stdout)
            self.assertFalse(self.out.exists())
        for flags in (("--token", "third"), ("--link-token",), ("--distinct", "a", "b"),
                      ("--product", "swap", "a", "b", "1", "1"), ("--funded",), ("--rules", self.doc)):
            with self.subTest(flags=flags):
                p = self.cli("certify", source, self.out, "--engine", "fixed", *flags)
                self.assertNotEqual(p.returncode, 0, p.stdout)
                self.assertIn("--rules", p.stdout)
                self.assertFalse(self.out.exists())

    def test_preflight_only_schedules_extra_checks(self):
        import fixed_rule_probe as probe
        from test_fixed_infer_product import Product, swap
        from test_fixed_product_roles import method
        # A different spelling of the same valid rate is a disagreement
        # with the untrusted hint, not grounds to reject the rule.
        abi = [method("swap", "uint256", "uint256")]
        plan = (None, None, None, None, abi, [], [], [swap()])
        result = plan, (Product.slots, None)
        for fee, extra in (("73", False), ("073", True), ("72", True)):
            rule = ("swap", "asset", "cash", fee, "80")
            request = probe.RuleProbe(("asset", "cash"), (rule,), ())
            with (patch.object(probe.views, "propose", return_value=result) as propose,
                  patch.object(probe.views.fixed, "_lake", return_value="") as lean):
                self.assertIs(request.load("source", "Fund"), plan)
                propose.assert_called_once_with("source", "Fund", flow_names=True)
                self.assertEqual(lean.call_count, int(extra))
                if extra:
                    self.assertIn("verify_product _root_.Fund.methods", lean.call_args.kwargs["source"])
                    self.assertIn(f"asset cash {int(fee)} 80", lean.call_args.kwargs["source"])

    @unittest.skipUnless("--roles" in sys.argv, "requires Lean role replay")
    def test_paired_replay(self):
        source = EXAMPLES / "SharePool.lean"
        text = source.with_suffix(".rules").read_text()
        scope = ROOT / "bench/results/share_pool_compilers/strict/requests.json"
        opts = ("--engine", "fixed", "--trust", "native", "--expected-calls", "100", "--pair-scope", scope)
        for before, after, message in (
                ("sellX coinX coinY 997", "sellX coinX coinY 995", "--product sellX coinX coinY 995 1000"),
                ("removeLiquidity coinX coinY", "removeLiquidity coinY coinX",
                 "liquidity remove removeLiquidity coinY coinX shares[msg.sender] supply")):
            with self.subTest(before=before):
                self.assertEqual(text.count(before), 1)
                self.doc.write_text(text.replace(before, after))
                bad = self.cli("certify", source, self.out, *opts, "--allow-constructor-suffix")
                self.assertNotEqual(bad.returncode, 0, bad.stdout)
                self.assertIn("rule preflight failed before bytecode generation", bad.stdout)
                self.assertIn("could not verify " + message, bad.stdout)
                self.assertFalse(self.out.exists())
        self.doc.write_text(text + "\nfunded\n")
        good = self.cli("certify", source, self.out, *opts)
        self.assertEqual(good.returncode, 0, good.stdout)
        proof = (self.out / "RoleLink.lean").read_text()
        statement = proof.split("def RoleDelivery : Prop :=", 1)[1].split("#eval", 1)[0]
        for kind, count in (("ProductHistory", 2), ("SeedHistory", 1), ("SharesHistory", 2),
                            ("DialogueSeries", 1), ("WithRoles", 1)):
            self.assertEqual(statement.count("Batch.PairHistory." + kind + " "), count)
        self.assertIn("funded clientRuntime router FixedRequest.condition ∧", statement)
        self.assertIn("Batch.PairScope.Covered ", statement)
        subprocess.run([sys.executable, "-B", "scripts/verify_pair_bundle.py", source, self.out,
                        *opts, "--rules", self.doc], cwd=ROOT, check=True)
        if os.environ.get("FIXED_ANVIL") == "1":
            subprocess.run([sys.executable, "-B", "scripts/test_share_pool_funding.py", self.out],
                           cwd=ROOT, check=True)

    @unittest.skipUnless("--roles" in sys.argv, "requires Lean role replay")
    def test_linked(self):
        source = EXAMPLES / "QuotedMarket.lean"
        text = source.with_suffix(".rules").read_text()
        args = ("certify", source, self.out, "--engine", "fixed", "--trust", "native", "--expected-calls", "100")
        self.doc.write_text(text.replace("sellY coinY coinX 997", "sellY coinY coinX 998"))
        bad = self.cli(*args)
        self.assertNotEqual(bad.returncode, 0, bad.stdout)
        self.assertIn("rule preflight failed before bytecode generation", bad.stdout)
        self.assertIn("could not verify --product sellY coinY coinX 998 1000", bad.stdout)
        self.assertFalse(self.out.exists())
        # A syntactically different, valid fee reaches both preflight and the
        # complete bytecode audit. A Python hint cannot veto a valid rate.
        self.doc.write_text(text.replace("997 1000", "0997 1000"))
        good = self.cli(*args)
        self.assertEqual(good.returncode, 0, good.stdout)
        proof = (self.out / "RoleLink.lean").read_text()
        statement = proof.split("def RoleDelivery : Prop :=", 1)[1].split("#eval", 1)[0]
        self.assertEqual(statement.count("Timed.ProductHistory "), 2)
        self.assertIn("Timed.DeployedApart ", statement)
        self.assertIn("Timed.DialogueHistory ", statement)
        self.assertIn("funded ", statement)

    def check(self, text, name="Count", policy=None):
        self.doc.write_text(text)
        return self.cli("prove", EXAMPLES / f"{name}.lean", "--engine", "fixed", "--out", self.out,
                        *(["--trust", policy] if policy else []))

    @unittest.skipUnless("--lean" in sys.argv, "requires Lean")
    def test_lean(self):
        prefix = "nondecreasing total\npost increase result.total == total + args.n\n"
        bad = self.check(prefix + "post increase result.total == total")
        self.assertNotEqual(bad.returncode, 0, bad.stdout)
        self.assertIn("omega could not prove", bad.stdout)
        self.assertFalse(self.out.exists())
        good = self.check(prefix)
        self.assertEqual(good.returncode, 0, good.stdout)
        self.assertIn("theorem delivered : Delivery := ⟨deliveredMeasure, deliveredPost1⟩", self.out.read_text())

    @unittest.skipUnless("--solver" in sys.argv, "requires solver")
    def test_solver(self):
        text = (EXAMPLES / "Product.rules").read_text()
        broken = text.replace("coinX.transfer(msg.sender", "coinY.transfer(msg.sender")
        self.assertNotEqual(text, broken)
        bad = self.check(broken, "Product", policy)
        self.assertNotEqual(bad.returncode, 0, bad.stdout)
        self.assertFalse(self.out.exists())
        sidecar = self.out.with_suffix(".lean.trust.json")
        self.assertFalse(sidecar.exists())
        good = self.check(text, "Product", policy)
        self.assertEqual(good.returncode, 0, good.stdout)
        report = json.loads(sidecar.read_text())
        self.assertEqual(report["theorem"], "FormalEVM.Request.delivered")
        self.assertTrue(any(row["provider"] == policy for row in report["additional"]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--roles", action="store_true")
    parser.add_argument("--solver", choices=("z3", "cvc5"))
    policy = parser.parse_args().solver
    unittest.main(argv=[sys.argv[0]])
