"""Check trust accounting independently of Lean elaboration and package contents."""
import hashlib
import json
import unittest

from auto_trust import Audit
from solver_query import solve


class Trust(unittest.TestCase):
    name = "FormalEVM.Generated.arithmetic0_42._fem_z3_1_6"
    native = "FormalEVM.Generated.arm0._native.native_decide.ax_1_1"

    def query(self, solver="z3", name=None, query="(assert false)"):
        return "FEM_QUERY " + json.dumps(dict(name=name or self.name, solver=solver, query=query))

    @staticmethod
    def facts(*names):
        return "\n".join("FEM_AXIOM " + json.dumps(dict(name=name, claim="fact")) for name in names)

    def test_receipts(self):
        audit = Audit("z3")
        used = {self.name, self.native, "propext"}
        unused = self.query(name="FormalEVM.Generated.unused._fem_z3_1_6")
        audit.collect(used, self.query() + "\n" + unused, self.facts(*used))
        self.assertEqual(audit.report["standard"], ["propext"])
        solver, native = audit.report["additional"]
        self.assertEqual(solver["sha256"], hashlib.sha256(b"(assert false)").hexdigest())
        self.assertEqual(native["provider"], "native_decide")

    def test_wrong_policy(self):
        for policy, log in (("native", self.query()), ("cvc5", self.query()),
                            ("z3", self.query("cvc5")), ("z3", ""), ("z3", self.query(query=""))):
            with self.subTest(policy=policy, log=log), self.assertRaises(ValueError):
                Audit(policy).collect({self.name}, log, self.facts(self.name))

    def test_invalid_name(self):
        for name in ("sorryAx", "choice", self.native + "x", self.name + ".extra", self.name[:-4],
                     "FormalEVM.Generated.any._fem_z3unrelated"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "unapproved"):
                Audit("z3").collect({name}, self.query(name=name), self.facts(name))

    def test_scope(self):
        name = self.native.replace("Generated", "ModelCertificate")
        with self.assertRaisesRegex(ValueError, "unapproved"):
            Audit("native").collect({name}, "", self.facts(name))
        Audit("native", ("ModelCertificate",)).collect({name}, "", self.facts(name))

    def test_inconsistent(self):
        with self.assertRaisesRegex(ValueError, "inconsistent"):
            Audit("z3").collect({self.name}, self.query(), "")
        with self.assertRaisesRegex(ValueError, "conflicting"):
            Audit("z3").collect({self.name}, self.query() + "\n" + self.query(query="(assert true)"),
                                self.facts(self.name))

    def test_command_subset(self):
        for q in ("", "(check-sat)", "(assert true)(push)", "(assert true) (reset)",
                  "(declare-const x Int)", "()", "(assert true", "(assert true) extra",
                  '(include "foreign")', "(assert true)" * 13000):
            for provider in ("z3", "cvc5"):
                with self.subTest(provider=provider, query=q[:30]), self.assertRaises(ValueError):
                    solve(provider, q)


if __name__ == "__main__":
    unittest.main()
