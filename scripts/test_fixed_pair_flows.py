"""Check link-roles rule generation and replay the five DSL tactics without rebuilding packages."""
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import fem
import fixed_pair_link as link
import lake_build

BASE = lake_build.ROOT / "examples/fixed"
POOL, TOKEN, RULES = (BASE / name for name in ("SharePool.lean", "Token.lean", "SharePool.rules"))
MARKET = BASE / "LiquidityMarket.lean"
TRIPLE = BASE / "LiquidityMarket.peers.rules"
CLIENT = "_root_.ClientDSL.SharePool"
COMMAND = ["fem", "link-roles", POOL, "pool", "--peer", "coinX", TOKEN, "token",
           "--peer", "coinY", TOKEN, "token", "--pair-scope", BASE / "SharePool.scope.json",
           "--peer-scope", BASE / "Token.scope.json", "--trust", "native"]
LEAN = ("env", "lean", "--trust=0", "--stdin")


def cli(*args):
    with patch.object(sys, "argv", list(map(str, [*COMMAND, *args]))):
        fem.main()


class Documents(unittest.TestCase):
    def test_distinct_hypotheses(self):
        self.assertEqual(link.domains(["x", "y"], [], scalar=False, scoped=False),
                         (".manual false", "(domain := .manual) (xy := false)", "True.intro True.intro"))
        self.assertEqual(link.domains(["x", "y", "lp"], [("lp", "x"), ("y", "lp")],
                                      scalar=False, scoped=True),
                         ("(.scoped clientInputs) false true true",
                          "(domain := (.scoped clientInputs)) (xy := false) (xz := true) (yz := true)",
                          "scope0 True.intro (fun req args a h => (apart0 req args a h).symm) apart1"))

    def test_provider_entry_modes(self):
        # Generation only. Full bytecode replay lives in test_fixed_direct_links.
        def item(source, runtime):
            files = {"creation.hex": "00", "runtime.hex": runtime, "abi.json": "[]",
                     "Certificate.lean": "import Expected\n"}
            if source == POOL:
                files["assumptions.json"] = '{"calls":[{}]}'
            return source.read_text(), source.stem, files

        client = item(POOL, "5f5c")
        guarded = item(TOKEN, "5f5c")
        direct = item(TOKEN, "5f3560e01c")
        for providers in ([guarded], [direct], [guarded, direct], [direct, guarded]):
            indices = [1, len(providers)]
            _, expected, proof, *_ = link.assemble(
                [client, *providers], ["coinX", "coinY"], indices, "native", [])
            statement = expected.split("def Delivery : Prop :=", 1)[1].split("#eval", 1)[0]
            self.assertIn("Batch.PairHistory.WithServices init0", statement)
            self.assertNotIn("Batch.PairHistory.FromActivation init0", statement)
            for i, provider in enumerate(providers, 1):
                local = provider == direct
                self.assertEqual(f"Batch.PairHistory.FromActivation init{i}" in statement, local)
                self.assertEqual(f"Batch.PairHistory.FromHistory init{i}" in statement, not local)
                self.assertEqual(f"PairHistory.RespondsAt false image{i}" in statement, local)
                self.assertEqual(f"Provider{i}.certified.localTotal" in proof, local)
        with self.assertRaisesRegex(ValueError, "direct entry requires a local pair profile"):
            link.assemble([item(POOL, "5f3560e01c"), guarded], ["coinX", "coinY"], [1, 1], "native", [])

    def test_inference_conflicts(self):
        with patch.object(link.views, "join") as join:
            for args in (("--flow-rules", RULES, "--infer-flows"), ("--infer-flows", "--flow-rules", RULES)):
                with self.subTest(args=args), redirect_stderr(StringIO()) as stderr:
                    with self.assertRaises(SystemExit):
                        cli(*args)
                    self.assertIn("--infer-flows", stderr.getvalue())
                    self.assertIn("--flow-rules", stderr.getvalue())
            with redirect_stderr(StringIO()) as stderr:
                with self.assertRaises(SystemExit):
                    cli("--infer-flows", "--token", "third")
                self.assertIn("--infer-flows requires mixed-table --peer links", stderr.getvalue())
            join.assert_not_called()

    def test_rejected_before_package_replay(self):
        original = RULES.read_text()
        cases = [
            (original + "\nfunded", "only accepts token"),
            (original + "\npost seed supply == result.supply", "only accepts token"),
            (original + "\ntoken third", "one token declaration for each --peer"),
            ("token coinX\ntoken coinY\n", "needs a product or liquidity"),
            (original.replace("997 1000", "1001 1000", 1), "0 <= FEE <= SCALE"),
            (original.replace("liquidity add", "liquidity deposit"), "expects seed, add or remove"),
            (original.replace("product sellY", "product sellX"), "unique method name"),
            (original + "\nother rule", "expected a measure"),
        ]
        with TemporaryDirectory() as tmp, patch.object(link.views, "join") as join:
            path = Path(tmp) / "invalid.rules"
            for text, error in cases:
                path.write_text(text)
                with self.subTest(error=error), redirect_stderr(StringIO()) as stderr:
                    with self.assertRaises(SystemExit):
                        cli("--flow-rules", path)
                    self.assertIn(error, stderr.getvalue())
            with redirect_stderr(StringIO()) as stderr, self.assertRaises(SystemExit):
                cli("--flow-rules", RULES, "--flow-rules", RULES)
            self.assertIn("specify --flow-rules only once", stderr.getvalue())
            join.assert_not_called()


class PairFlows(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        modules = (*link.dependencies(True), "IR.Auto.Batch.QuoteCoverage", *link.views.MIXED, *link.views.MODULES,
                   *link.views.address_modules(POOL.read_text()), "DSL.Fixed.Peer", "DSL.Fixed.CheckedMax",
                   "DSL.Fixed.Balances")
        lake_build.build(*(f"FormalEVM.{name}" for name in dict.fromkeys(modules)))
        # Get method order, argument widths and outputs from the trusted DSL.
        def abi(path):
            src = link.views.prelude(path) + "\n#eval IO.println FormalEVM.FixedRequest.abi.json.compress\n"
            return link.views.fixed._lake(*LEAN, source=src).splitlines()[-1]
        cls.abi, cls.token, cls.market = abi(POOL), abi(TOKEN), abi(MARKET)

    def generate(self, *args):
        # Replace only package loading and whole-image replay. The CLI, rule
        # parser, joint declaration and individual Lean tactics are exercised.
        def join(inputs, trust, out, modules, replay, *, direct_providers):
            self.assertTrue(direct_providers)
            self.assertIn("IR.Auto.Batch.PairFlow", modules)
            self.assertEqual([path for path, _ in inputs], [POOL, TOKEN])
            files = {"creation.hex": "00", "runtime.hex": "00", "Certificate.lean": "import Expected\n"}
            client = files | {"abi.json": self.abi, "assumptions.json": '{"calls":[{}]}'}
            replay([(POOL.read_text(), "SharePool", client),
                    (TOKEN.read_text(), "Token", files | {"abi.json": self.token})], trust)

        with patch.object(link.views, "join", join), patch.object(link.auto_trust, "check") as check, \
                redirect_stdout(StringIO()):
            cli(*args)
        check.assert_called_once()
        files, _, expected, *_ = check.call_args.args
        return expected, files["Certificate.lean"]

    def replay_rules(self, expected, proof, errors=()):
        # Only source declarations and generated rule proofs reach Lean.
        source = expected.split("namespace FormalEVM.Client\n", 1)[0]
        source += "\nnamespace FormalEVM.PairLink\nopen EVM IR.Auto IR.Auto.Batch IR.Auto.FrameProof DSL.Fixed\n"
        source += "set_option maxRecDepth 64000\nset_option maxHeartbeats 16000000\n"
        source += proof[proof.index("theorem ordered :"):proof.index("theorem supplied :")]
        proc = lake_build.run(lake_build.ROOT, *LEAN, input=source+"end FormalEVM.PairLink\n",
                              capture_output=True, text=True)
        log = proc.stdout + proc.stderr
        self.assertEqual(proc.returncode, int(bool(errors)), log)
        self.assertEqual(log.count("error:"), len(errors), log)
        for error in errors:
            self.assertIn(error, log)

    def test_provider_effects(self):
        expected, proof = self.generate("--flow-rules", RULES)
        source = expected.split("namespace FormalEVM.Request\n", 1)[0]
        source += "\nnamespace FormalEVM.PairLink\nopen EVM IR.Auto IR.Auto.Batch IR.Auto.FrameProof DSL.Fixed\n"
        source += "set_option maxHeartbeats 2000000\n"
        source += proof[proof.index("theorem asset1 :"):proof.index("theorem ordered :")]
        source += "end FormalEVM.PairLink\n"
        for value in ("s.balances owner", "s.supply"):
            program = source.replace("=> s.balances owner", "=> " + value)
            proc = lake_build.run(lake_build.ROOT, *LEAN, input=program, capture_output=True, text=True)
            self.assertEqual(proc.returncode, int(value == "s.supply"), proc.stdout + proc.stderr)
            if proc.returncode:
                self.assertIn("could not verify token balances", proc.stdout + proc.stderr)
        missing = [r for r in json.loads(self.token) if r.get("name") != "transferFrom"]
        with self.assertRaisesRegex(ValueError, "expected one transferFrom"):
            link.asset(1, "Token", missing)

    def test_delivery_and_tactics(self):
        expected, proof = self.generate("--flow-rules", RULES)
        statement = expected.split("def Delivery : Prop :=", 1)[1].split("#eval", 1)[0]
        self.assertIn(f"Batch.PairScope.Covered {CLIENT}.methods rd0 wr0 clientInputs", statement)
        self.assertIn("Batch.PairScope.VisitScope _root_.Provider1DSL.Token.methods rd1 wr1 peerInputs", statement)
        self.assertIn(f"Timed.DeployedApart init0 image0 p0 {CLIENT}.init {CLIENT}.State.coinX {CLIENT}.State.coinY",
                      statement)
        self.assertEqual(statement.count("Batch.PairHistory.Flow "), 5)
        self.assertEqual(statement.count("Batch.Asset.History "), 5)
        self.assertEqual(statement.count("Batch.Asset.MixedHistory "), 5)
        self.assertEqual(statement.count("(.scoped clientInputs) true"), 10)
        self.assertIn("Asset.exchange scope0 apart0", proof)
        self.assertIn("Asset.exchange scope0 (fun req args a h => (apart0 req args a h).symm)", proof)
        self.assertEqual(statement.count("(Asset.Exchange 997 1000)"), 4)
        self.assertEqual(statement.count("Asset.FromUser (Asset.SeedResult"), 2)
        self.assertEqual(statement.count("Asset.FromUser (Asset.SharesResult"), 4)
        self.assertIn("GeneralSettlement p0 rd0 wr0 Provider1.condition r1 gs1 rd1 wr1", statement)
        general = expected.split("def GeneralSettlement ", 1)[1].split("def Delivery", 1)[0]
        self.assertEqual(general.count("Batch.Asset.History "), 5)
        self.assertEqual(general.count("Batch.Asset.MixedHistory "), 5)
        self.assertEqual(general.count(".manual true"), 10)
        self.assertNotIn("clientInputs", general)
        self.assertNotIn("peerInputs", general)
        self.assertIn("Asset.provider init1 image1", expected)
        self.assertIn("Asset.mixedProvider init1 image1", expected)
        self.assertEqual(proof.count("Asset.history (header :="), 10)
        self.assertEqual(proof.count("Asset.mixedHistory (header :="), 10)
        self.assertEqual(proof.count("mixed1General mixed1General"), 5)
        self.assertEqual(proof.count("audit1General audit1General"), 5)
        self.assertEqual(proof.count("mixed1 mixed1"), 5)
        self.assertEqual(proof.count("fixed routed supplied services mixed1 mixed1"), 5)
        self.assertIn("Asset.mixedScopedProvider init1 image1", expected)
        self.assertIn("Asset.mixedScopedAudit ", proof)
        self.assertEqual(proof.count("audit1 audit1"), 5)
        self.assertIn("Batch.Asset.Settles Provider1.accountBase _root_.Provider1DSL.Token.methods", statement)
        self.assertIn("Batch.Asset.Physical Provider1.accountBase Provider1.slots "
                      "(Provider1.scalarSlots ({} : _root_.Provider1DSL.Token.State)).length", statement)
        self.assertIn("Batch.Asset.Matches Provider1.accountBase true image1 Provider1.slots", statement)
        self.assertIn("Batch.Asset.Complete (provider1 rd1 wr1)", statement)
        self.assertIn("Asset.scopedProvider init1 image1 _root_.Provider1DSL.Token.methods", expected)
        self.assertIn("Asset.scopedAudit (book := Provider1.accountBase)", proof)
        self.assertIn("tracked1) scope1", proof)
        self.assertIn("Asset.net (safe := Provider1.Safe)", proof)
        state = CLIENT + ".State"
        xy = f"{state}.coinX {state}.coinY"
        shares = f"{xy} {state}.shares {state}.supply"
        for index, method, arity, law, name in (
            (11, "sellX", 2, f"ExchangeFlow {xy} 997 1000", "product0"),
            (12, "sellY", 2, f"ExchangeFlow {state}.coinY {state}.coinX 997 1000", "product1"),
            (6, "seed", 2, f"SeedFlow {shares}", "liquidity0"),
            (7, "addLiquidity", 3, f"SharesFlow .add {shares}", "liquidity1"),
            (8, "removeLiquidity", 3, f"SharesFlow .remove {shares}", "liquidity2"),
        ):
            types = ", ".join([".scalar .uint"] * arity)
            header = f'⟨"{method}",[{types}],[],false⟩'
            self.assertIn(f"Batch.PairHistory.Flow {CLIENT}.methods Client.slots Client.pairBase "
                          f"{CLIENT}.methods[{index}] {header} (Timed.{law})", statement)
            self.assertIn(f"Client.certified.flow (flow := Timed.{law}) ordered (List.getElem_mem _) (by rfl) {name}",
                          proof)
        self.replay_rules(expected, proof)

    def test_inferred_coverage(self):
        # Explicit distinctness in the opposite order must not be duplicated.
        expected, proof = self.generate("--infer-flows", "--distinct", "coinY", "coinX")
        statement = expected.split("def Delivery : Prop :=", 1)[1].split("#eval", 1)[0]
        self.assertIn("import FormalEVM.IR.Auto.Batch.FlowCoverage", expected)
        self.assertIn(f"Batch.PairHistory.CompleteFlows {CLIENT}.methods Client.slots Client.pairBase gs0",
                      statement)
        self.assertIn(f"Batch.PairHistory.CompleteQuotes {CLIENT}.methods Client.slots Client.pairBase gs0",
                      statement)
        self.assertEqual(proof.count("Client.certified.quoted ordered"), 2)
        self.assertIn('⟨"quoteX", "sellX",', statement)
        self.assertIn('⟨"quoteY", "sellY",', statement)
        self.assertEqual(statement.count("Timed.DeployedApart "), 1)
        self.assertEqual(statement.count("Batch.Asset.MixedHistory "), 5)
        self.assertEqual(proof.count("], rfl, Client.certified.flow (flow :="), 5)
        self.assertIn("Batch.PairScope.Covered ", statement)
        self.assertIn("Batch.PairScope.VisitScope ", statement)

    def test_quote_price_follows_exchange(self):
        expected, proof = self.generate("--infer-flows")
        self.replay_rules(expected, proof)
        # Both views now overstate a quote. Keep the original exchange price,
        # reserve directions, valid ABI and all proof terms unchanged.
        call = "    price(first, reserve, n)"
        self.assertEqual(expected.count(call), 1)
        changed = expected.replace(call, "    let net ← checked (n * 998)\n"
                                         "    let dy ← checked (net * reserve / (first * 1000 + net))\n"
                                         "    return dy")
        self.replay_rules(changed, proof, ["could not verify quoteX against sellX at 997/1000",
                                          "could not verify quoteY against sellY at 997/1000"])

    def test_wrong_fee_and_side(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "changed.rules"
            path.write_text(RULES.read_text().replace("997 1000", "996 1000", 1)
                            .replace("liquidity add addLiquidity", "liquidity remove addLiquidity"))
            expected, proof = self.generate("--flow-rules", path)
        self.replay_rules(expected, proof, ("could not verify observed product sellX coinX coinY 996 1000",
                                            "could not verify liquidity remove addLiquidity"))

    def test_external_inventory(self):
        # The order of declarations, providers and legs need not coincide.
        fields = ["shares", "coinY", "coinX"]
        client = {"creation.hex": "00", "runtime.hex": "5f5c", "Certificate.lean": "import Expected\n",
                  "abi.json": self.market, "assumptions.json": '{"calls":[{}]}'}
        items = [(MARKET.read_text(), MARKET.stem, client)]
        for image in ("5f5c01", "5f5c02", "5f5c03"):
            files = {"creation.hex": "00", "runtime.hex": image, "abi.json": self.token,
                     "Certificate.lean": "import Expected\n"}
            items.append((TOKEN.read_text(), TOKEN.stem, files))
        _, expected, proof, *_ = link.assemble(items, fields, [1, 2, 3], "native", [],
                                                rules=link.read_rules(TRIPLE, fields))
        statement = expected.split("def Delivery : Prop :=", 1)[1].split("#eval", 1)[0]
        self.assertIn("PairCertificate.scalar certified", proof)
        self.assertIn("rd0 = [] ∧", statement)
        self.assertIn("wr0 = [] ∧", statement)
        self.assertEqual(statement.count("Batch.Asset.History "), 2)
        self.assertEqual(statement.count("Batch.Asset.TripleHistory "), 3)
        self.assertEqual(statement.count("Batch.Asset.MixedHistory "), 2)
        self.assertEqual(statement.count("Batch.Asset.MixedTripleHistory "), 3)
        self.assertEqual(statement.count(".scalar true true true"), 6)
        self.assertEqual(proof.count("mixed3 mixed2 mixed1"), 3)
        self.assertEqual(proof.count("fixed routed supplied services mixed3 mixed2 mixed1"), 3)
        self.assertEqual(proof.count("Asset.mixedAudit "), 3)
        self.assertIn("Asset.inventory ⟨rfl, rfl⟩ apart0 apart1 apart2", proof)
        self.assertEqual(statement.count("Asset.InventoryResult "), 2)
        self.assertEqual(statement.count("Batch.Asset.SupplyReceipt "), 1)
        self.assertIn("Batch.Asset.SupplyReceipt Provider1.accountBase Provider1.condition", statement)
        self.assertEqual(statement.count("Batch.Asset.CheckedStock "), 1)
        self.assertIn("Batch.Asset.CheckedStock (provider1 rd1 wr1)", statement)
        self.assertEqual(statement.count("Batch.Asset.MixedCheckedStock "), 1)
        self.assertIn("Batch.Asset.MixedCheckedStock (mixedProvider1 rd1 wr1 Provider1.condition)", statement)
        self.assertIn("Asset.mixedCheckStock ", proof)
        self.assertIn("Asset.checkStock ", proof)
        self.assertIn("none (Asset.physical", proof)
        self.assertIn("supply1.settles Provider1.certified.routed", proof)
        self.assertNotIn("theorem supply3", proof)
        missing = [r for r in json.loads(self.token) if r.get("name") != "totalSupply"]
        with self.assertRaisesRegex(ValueError, "expected one totalSupply"):
            link.supply(1, "Token", missing)
        self.assertEqual(statement.count("Asset.LiquidityResult "), 4)
        self.assertEqual(statement.count("(provider3 rd3 wr3) (provider2 rd2 wr2) (provider1 rd1 wr1)"), 3)
        self.assertEqual(proof.count("audit3 audit2 audit1"), 3)
        self.assertIn("audit2 audit3", proof)
        self.assertNotIn("scopedProvider", expected)
        self.replay_rules(expected, proof)
        # A traditional built-in token rule must not accept the external inventory option.
        import fixed_rules
        with self.assertRaisesRegex(ValueError, "seed requires local shares"):
            fixed_rules.read(TRIPLE)


if __name__ == "__main__":
    unittest.main()
