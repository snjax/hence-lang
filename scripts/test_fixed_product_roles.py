"""Check the CLI and the exact product and deployment obligations without invoking Lean."""
import contextlib
import io
import json
import sys
import unittest
from unittest.mock import patch

import fem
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
    def test_cli(self):
        # Keep CLI parsing, scope, delivery and witness generation real.
        # Only replace the package loader and Lean checker.
        def join(inputs, trust, out, modules, replay, **kwargs):
            self.assertIn(MODULE, modules)
            replay([CLIENT], trust)

        args = ["fem", "link-roles", "contract", "package", "--token", "alpha", "--token", "beta",
                "--product", *RULE, "--product", *OTHER]
        with patch.object(sys, "argv", args), patch.object(roles, "join", join), \
                patch.object(roles.auto_trust, "check") as checker, contextlib.redirect_stdout(io.StringIO()):
            fem.main()
        (files, _, expected, *_), _ = checker.call_args
        proof = files["Certificate.lean"]
        self.assertIn("import FormalEVM." + MODULE, expected)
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
                          f"  verify_product {c}.methods with targets images", proof)
            self.assertIn(f"Client.certified.productHistory fixed routed providers catalog ordered (by rfl) product{i}",
                          proof)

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


class DistinctRoles(unittest.TestCase):
    module = "IR.Auto.Batch.Apart"
    client = "_root_.ClientDSL.Routing"

    def test_cli_mixed(self):
        # No token-only restriction. Clause order follows the user's pairs,
        # independently of how providers are sorted during linking.
        peer = {k: v for k, v in CLIENT[2].items() if k != "assumptions.json"}
        book = {**peer, "Expected.lean": "\nnamespace FormalEVM.Request\n", "Request.lean": ""}
        client = ("", "Routing", {**peer, "assumptions.json": "{}"})
        pairs = [("asset", "oracle"), ("oracle", "book"), ("book", "asset")]

        def join(inputs, trust, out, modules, replay, **kwargs):
            self.assertIn(self.module, modules)
            replay([client, ("", "Oracle", peer)], trust)

        args = ["fem", "link-roles", "contract", "package", "--token", "asset",
                "--account", "book", "Book.lean", "b", "--peer", "oracle", "Oracle.lean", "p"]
        for pair in pairs:
            args.extend(["--distinct", *pair])
        with (patch.object(sys, "argv", args), patch.object(roles, "join", join),
              patch.object(roles.account_package, "run", return_value=book),
              patch.object(roles.auto_trust, "check") as checker, contextlib.redirect_stdout(io.StringIO())):
            fem.main()
        (files, _, expected, *_), _ = checker.call_args
        self.assertIn(f"import FormalEVM.{self.module}", expected)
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
            args = ["fem", "link-roles", "source", "pkg", "--token", "alpha", "--token", "beta",
                    "--distinct", *tail]
            with (self.subTest(tail=tail), patch.object(sys, "argv", args), patch.object(roles, "join") as join,
                  contextlib.redirect_stderr(io.StringIO()) as error, self.assertRaises(SystemExit) as raised):
                fem.main()
            self.assertNotEqual(raised.exception.code, 0)
            self.assertIn("--distinct", error.getvalue())
            join.assert_not_called()


if __name__ == "__main__":
    unittest.main()
