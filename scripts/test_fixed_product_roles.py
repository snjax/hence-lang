"""Check the CLI and the exact product, deployment and funding obligations without invoking Lean."""
import contextlib
import io
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import hence_alpha as hence
import fixed_roles as roles

FIELDS = ["alpha", "beta"]
RULE = ("left", "alpha", "beta", "997", "1000")
OTHER = ("right", "beta", "alpha", "1", "1")
TOKEN = ([9], [10])
MODULE = "IR.Auto.Batch.RoleProduct"


def method(name, *types, view=False):
    return dict(type="function", name=name, stateMutability="view" if view else "nonpayable",
                inputs=[{"type": t} for t in types], outputs=[])


def item(*methods, reads=True):
    abi = [dict(type="constructor"), method("rate", view=True), *methods,
           dict(type="event", name="left")]
    files = {"abi.json": json.dumps(abi), "runtime.hex": "6001", "creation.hex": "6002",
             "Certificate.lean": "import Expected\n",
             "assumptions.json": json.dumps({"calls": [{"reads": [0, 1, 3] if reads else []}]})}
    return "", "Routing", files


LEFT = method("left", "uint256", "uint256")
CLIENT = item(method("right", "uint256", "uint256"), LEFT)


class ProductRoles(unittest.TestCase):
    def test_imports_in_standalone_and_scoped_proofs(self):
        import fixed_certify
        extra = "import Hence.IR.Auto.Remote.Sequence.RoundUp\n"
        base = "import Expected\n"
        body = "namespace Hence.FixedRequest\nend Hence.FixedRequest\n"
        program, name, files = CLIENT
        for header in (base, extra + base, base + extra):
            with self.subTest(header=header):
                files = files | {"Expected.lean": "def a := 1\n", "Certificate.lean": header + body}
                job, source = fixed_certify.extension("Post1", "", "def b := a\n", "", "", files,
                                                       None, "FixedModel")
                self.assertEqual(job[1], base + "def b := a\n")
                self.assertEqual(source, header.replace(base, "") + "def a := 1\ndef b := a\n" + body)
                imports, _, proofs, *_ = roles.scope([(program, name, files)], ["Client"], ())
                self.assertEqual(extra.strip() in imports, extra in header)
                self.assertEqual(proofs, [body.replace("FixedRequest", "Client")])

    def test_cli(self):
        # Keep CLI parsing, scope, delivery and witness generation real.
        # Only replace the package loader and Lean checker.
        def join(inputs, trust, out, modules, replay, **kwargs):
            self.assertIn(MODULE, modules)
            replay([CLIENT], trust)

        args = ["hence", "link-roles", "contract", "package", "--token", "alpha", "--token", "beta",
                "--product", *RULE, "--product", *OTHER]
        with patch.object(sys, "argv", args), patch.object(roles, "join", join), \
                patch.object(roles.auto_trust, "check") as checker, contextlib.redirect_stdout(io.StringIO()):
            hence.main()
        (files, _, expected, *_), _ = checker.call_args
        proof = files["Certificate.lean"]
        self.assertIn("import Hence." + MODULE, expected)
        self.assertIn("Timed.DialogueHistory", expected)
        self.assertEqual(expected.count("Timed.ProductHistory "), 2)
        self.assertEqual(proof.count("Timed.ProductRule "), 2)
        c = "_root_.ClientDSL.Routing"
        for i, (method, src, dst, fee, scale) in enumerate([RULE, OTHER]):
            endpoint = f"{c}.methods[{2-i}]"
            params = f"{c}.State.{src} {c}.State.{dst} {fee} {scale}"
            self.assertIn(f"Timed.ProductHistory [96, 2] [96, 1] pc {c}.init targets images "
                          f'{c}.methods {endpoint} "{method}" {params}', expected)
            self.assertIn(f"theorem product{i} : Timed.ProductRule Client.code Client.router {c}.methods\n"
                          f"    Client.groups Client.slots Client.events targets images {endpoint} {params} := by\n"
                          f"  first\n  | verify_product {c}.methods with targets images", proof)
            self.assertIn(f"Client.certified.productHistory fixed routed providers catalog ordered (by rfl) product{i}",
                          proof)

    def test_certify_reuses_base(self):
        # A role proof must use the same DSL and base certificate as the
        # package, even if another extension is requested concurrently.
        with TemporaryDirectory() as tmp:
            source, out = Path(tmp) / "Routing.lean", Path(tmp) / "certified"
            source.write_text(CLIENT[0])
            files = CLIENT[2] | {"Expected.lean": "base statement", "Request.lean": "base binding"}
            args = ["hence", "certify", str(source), str(out), "--engine", "fixed", "--trust", "native",
                    "--post", "left", "alpha == result.alpha", "--token", FIELDS[0], "--token", FIELDS[1],
                    "--distinct", *FIELDS, "--product", *RULE, "--product", *OTHER]
            with (patch.object(sys, "argv", args), patch.object(roles.views, "build_modules"),
                  patch.object(roles.views, "generate_package", return_value=files) as generate,
                  patch.object(roles.auto_trust, "check", side_effect=RuntimeError("audit failed")) as checker,
                  contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit)):
                hence.main()
            generate.assert_called_once()
            checker.assert_called_once()
            self.assertIs(checker.call_args.args[0], files)
            jobs = checker.call_args.kwargs["extensions"]
            self.assertEqual([job[0] for job in jobs], ["Post1", "RoleLink"])
            _, spec, proof, request, audit = jobs[1]
            self.assertIn("import Expected\n", spec)
            self.assertNotIn("import Certificate", spec)
            self.assertIn("import Certificate\n", proof)
            self.assertNotIn("namespace Hence.FixedRequest", proof)
            self.assertIn("FixedRequest.certified.productHistory", proof)
            self.assertIn("RoleDelivery := RoleLink.verified", request)
            self.assertEqual(audit.namespaces, {"RoleLink", "FixedRequest"})
            self.assertFalse(out.exists())

    def test_certify_invalid_options(self):
        for options, error in ((["--product", *RULE], "--product"), (["--distinct", *FIELDS], "--distinct"),
                               (["--token", "alpha", "--link-token"], "--link-token"),
                               (["--token", "alpha", "--runtime", "bad.hex"], "--runtime"),
                               (["--token", "alpha", "--product", *RULE], "--product")):
            args = ["hence", "certify", "Routing.lean", "invalid-output", "--engine", "fixed", *options]
            with (self.subTest(options=options), patch.object(sys, "argv", args),
                  contextlib.redirect_stderr(io.StringIO()) as log, self.assertRaises(SystemExit)):
                hence.main()
            self.assertIn(error, log.getvalue())

    def test_optional(self):
        _, spec, proof, *_ = roles.assemble([CLIENT], FIELDS, TOKEN, None)
        self.assertIn("Timed.DialogueHistory", spec)
        self.assertNotIn(MODULE, spec)
        self.assertNotIn("Product", spec + proof)
        zero = (*RULE[:3], 0, 1000)
        _, spec, *_ = roles.assemble([CLIENT], FIELDS, TOKEN, None, products=[zero])
        self.assertIn("State.beta 0 1000", spec)

    def test_invalid_abi(self):
        for methods in ((), (dict(type="function", name="left"),), (LEFT, LEFT), (LEFT, method("left")), (method("left", "uint256"),),
                        (method("left", "address", "uint256"),), (method("left", "uint256", "bytes32"),),
                        (dict(LEFT, outputs=[{"type": "uint256"}]),),
                        (dict(LEFT, stateMutability="view"),), (method("left", "uint256", "uint256", "uint256"),)):
            with self.subTest(methods=methods), self.assertRaisesRegex(ValueError, "--product"):
                roles.assemble([item(*methods)], FIELDS, TOKEN, None, products=[RULE])

    def test_invalid_options(self):
        for field, value in ((0, 'a"'), (0, "a.b"), (0, ""), (1, "z"), (2, "alpha"),
                             (3, -1), (3, 1001), (4, 0), (4, "-1"), (3, "1.2"), (3, "1-1")):
            row = list(RULE)
            row[field] = value
            with self.subTest(row=row), self.assertRaisesRegex(ValueError, "--product"):
                roles.assemble([CLIENT], FIELDS, TOKEN, None, products=[row])
        with self.assertRaisesRegex(ValueError, "unique"):
            roles.assemble([CLIENT], FIELDS, TOKEN, None, products=[RULE, ("left", *OTHER[1:])])
        with self.assertRaisesRegex(ValueError, "interleaved"):
            roles.assemble([item(LEFT, reads=False)], FIELDS, TOKEN, None, products=[RULE])
        for items, fields, token, books in (([CLIENT, CLIENT], FIELDS, TOKEN, []),
                                           ([CLIENT], FIELDS, TOKEN, [("book", {})]),
                                           ([CLIENT], FIELDS, None, []), ([CLIENT], ["alpha"], TOKEN, []),
                                           ([CLIENT], FIELDS * 2, TOKEN, [])):
            with self.subTest(fields=fields, books=books), self.assertRaises(ValueError):
                roles.assemble(items, fields, token, None, accounts=books, products=[RULE])


class FundedRoles(unittest.TestCase):
    args = ["hence", "link-roles", "contract", "package"]
    output = ('HENCE_READ [["rate()"],[8192]]\n'
              'HENCE_MOVE [["right(uint256,uint256)","left(uint256,uint256)"],[100001,100002]]\n')
    data = {"staticcalls": [{"name": "rate"}], "calls": [
        {"name": name, "reads": [0, 1, 3]} for name in ("right", "left")]}

    def test_cli(self):
        def join(inputs, trust, out, modules, replay, **kwargs):
            self.assertIn("IR.Auto.Batch.Funded", modules)
            source, name, files = CLIENT
            files = files | {"Certificate.lean": "import Expected\ntheorem readSemantics : True := True.intro\n",
                             "assumptions.json": json.dumps(self.data)}
            replay([(source, name, files)], trust)

        args = self.args + ["--token", "alpha", "--token", "beta", "--product", *RULE,
                            "--distinct", *FIELDS, "--funded"]
        with (patch.object(sys, "argv", args), patch.object(roles, "join", join),
              patch.object(roles.views.fixed, "_lake", return_value=self.output) as proposal,
              patch.object(roles.auto_trust, "check") as checker, contextlib.redirect_stdout(io.StringIO()) as out):
            hence.main()
        self.assertIn("infer_call_groups _root_.Routing.methods using slots", proposal.call_args.kwargs["source"])
        (files, _, expected, *_), _ = checker.call_args
        self.assertIn("import Hence.IR.Auto.Batch.Funded", expected)
        self.assertIn("infer_call_groups _root_.ClientDSL.Routing.methods using Client.slots", expected)
        self.assertIn("= some [100001, 100002]", expected)
        self.assertIn("= some [8192]", expected)
        delivery = expected.split("def Delivery : Prop :=")[-1]
        for claim in ("funded [96, 1] rc ic", "Timed.DeployedApart", "Timed.DialogueHistory", "Timed.ProductHistory"):
            self.assertIn(claim, delivery)
        proof, witness = files["Certificate.lean"].split("theorem verified : Delivery :=")
        self.assertIn("theorem schedule : funded Client.code Client.router Client.Safe", proof)
        for step in ("read", "move"):
            self.assertIn(f"Timed.Calls.{step}Schedule", proof)
            self.assertIn(f"Client.{step}Semantics", proof)
        self.assertIn("verify_sequence_paths", proof)
        self.assertIn(", schedule,", witness)
        self.assertIn("rate() 8192", out.getvalue())
        self.assertIn("left(uint256,uint256) 100002", out.getvalue())

    def test_optional(self):
        _, expected, proof, *_ = roles.assemble([CLIENT], FIELDS, TOKEN, None)
        self.assertNotIn("Batch.Funded", expected)
        self.assertNotIn("funded", expected + proof)

    def test_reject_non_token_roles(self):
        for extra in ([], ["--token", "alpha", "--peer", "oracle", "Oracle.lean", "p"],
                      ["--token", "alpha", "--account", "book", "Book.lean", "b"]):
            with (self.subTest(extra=extra), patch.object(sys, "argv", self.args + ["--funded", *extra]),
                  patch.object(roles, "join") as join, contextlib.redirect_stderr(io.StringIO()) as error,
                  self.assertRaises(SystemExit) as raised):
                hence.main()
            self.assertNotEqual(raised.exception.code, 0)
            self.assertIn("--funded", error.getvalue())
            join.assert_not_called()

    def test_incomplete_schedule(self):
        for costs in ("null", "[100001]", "[0,100002]"):
            with self.subTest(costs=costs), self.assertRaisesRegex(ValueError, "complete frame gas"):
                roles.fuel.parse(self.output.replace("[100001,100002]", costs), self.data)
        with self.assertRaisesRegex(ValueError, "inferred client methods"):
            roles.fuel.parse(self.output, self.data | {"calls": self.data["calls"][::-1]})

    def test_legacy(self):
        named = "theorem readSemantics : True := True.intro\ntheorem remotes : True := True.intro\n"
        renewed = CLIENT[2] | {"Certificate.lean": named}
        old = renewed | {"Certificate.lean": roles.views.inline_semantics(named)}
        with patch.object(roles.views, "generate_package", return_value=renewed):
            self.assertEqual(roles.fuel.named_package(None, None, None, "", old), renewed)
            with self.assertRaisesRegex(ValueError, "legacy"):
                roles.fuel.named_package(None, None, None, "", old | {"runtime.hex": "6002"})


class DistinctRoles(unittest.TestCase):
    module = "IR.Auto.Batch.Apart"
    client = "_root_.ClientDSL.Routing"

    def test_cli_mixed(self):
        # No token-only restriction. Clause order follows the user's pairs,
        # independently of how providers are sorted during linking.
        peer = {k: v for k, v in CLIENT[2].items() if k != "assumptions.json"}
        book = {**peer, "Expected.lean": "\nnamespace Hence.Request\n", "Request.lean": ""}
        client = ("", "Routing", {**peer, "assumptions.json": "{}"})
        pairs = [("asset", "oracle"), ("oracle", "book"), ("book", "asset")]

        def join(inputs, trust, out, modules, replay, **kwargs):
            self.assertIn(self.module, modules)
            replay([client, ("", "Oracle", peer)], trust)

        args = ["hence", "link-roles", "contract", "package", "--token", "asset",
                "--account", "book", "Book.lean", "b", "--peer", "oracle", "Oracle.lean", "p"]
        for pair in pairs:
            args.extend(["--distinct", *pair])
        with (patch.object(sys, "argv", args), patch.object(roles, "join", join),
              patch.object(roles.account_package, "run", return_value=book),
              patch.object(roles.auto_trust, "check") as checker, contextlib.redirect_stdout(io.StringIO())):
            hence.main()
        (files, _, expected, *_), _ = checker.call_args
        self.assertIn(f"import Hence.{self.module}", expected)
        delivery = expected.split("def Delivery : Prop :=")[-1]
        c = self.client
        claims = [f"Timed.DeployedApart [96, 2] [96, 1] pc {c}.init {c}.State.{a} {c}.State.{b}"
                  for a, b in pairs]
        self.assertIn(" ∧\n    ".join(claims), delivery)
        self.assertEqual(delivery.count("Timed.DeployedApart "), len(pairs))
        proof = files["Certificate.lean"].split("theorem verified : Delivery :=")[-1]
        self.assertEqual(proof.count(f"Client.certified.deployedApart (by verify_apart {c}.init)"), len(pairs))

    def test_product_optional(self):
        args = ([CLIENT], FIELDS, TOKEN, None)
        rules = [RULE, OTHER]
        _, old, proof, *_ = roles.assemble(*args, products=rules)
        self.assertNotIn(self.module, old)
        self.assertNotIn("DeployedApart", old)
        self.assertNotIn("verify_apart", proof)
        _, spec, body, *_ = roles.assemble(*args, products=rules, distinct=[FIELDS])
        self.assertEqual(spec.count("Timed.ProductHistory "), 2)
        self.assertEqual(spec.count("Timed.DeployedApart "), 1)
        self.assertIn("verify_apart", body)

    def test_invalid_pairs(self):
        for pairs in ([("alpha", "alpha")], [("alpha", "unknown")], [("alpha.beta", "alpha")],
                      [("beta", "_")], [FIELDS, FIELDS], [FIELDS, FIELDS[::-1]], [("alpha",)]):
            with self.subTest(pairs=pairs), self.assertRaisesRegex(ValueError, "--distinct"):
                roles.assemble([CLIENT], FIELDS, TOKEN, None, distinct=pairs)
        for tail in (["alpha"], ["alpha", "missing"], ["beta", "beta"]):
            args = ["hence", "link-roles", "source", "pkg", "--token", "alpha", "--token", "beta",
                    "--distinct", *tail]
            with (self.subTest(tail=tail), patch.object(sys, "argv", args), patch.object(roles, "join") as join,
                  contextlib.redirect_stderr(io.StringIO()) as error, self.assertRaises(SystemExit) as raised):
                hence.main()
            self.assertNotEqual(raised.exception.code, 0)
            self.assertIn("--distinct", error.getvalue())
            join.assert_not_called()


if __name__ == "__main__":
    unittest.main()
