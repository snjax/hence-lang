"""Check trust accounting independently of Lean elaboration and package contents."""
import hashlib
import json
import unittest

from auto_trust import Audit
from solver_query import solve


class Trust(unittest.TestCase):
    name = "Hence.Generated.arithmetic0_42._hence_z3_1_6"
    native = "Hence.Generated.arm0._native.native_decide.ax_1_1"

    def query(self, solver="z3", name=None, query="(assert false)"):
        return "HENCE_QUERY " + json.dumps(dict(name=name or self.name, solver=solver, query=query))

    @staticmethod
    def facts(*names):
        return "\n".join("HENCE_AXIOM " + json.dumps(dict(name=name, claim="fact")) for name in names)

    def test_receipts(self):
        audit = Audit("z3")
        used = {self.name, self.native, "propext"}
        unused = self.query(name="Hence.Generated.unused._hence_z3_1_6")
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

    def test_uniqueness_queries(self):
        for owner, method, provider in (("Generated", "0", "z3"), ("Earlier", "Init", "cvc5"),
                                        ("Later", "12", "z3")):
            name = f"Hence.{owner}.UniqueState.solved{method}._hence_{provider}_1_1"
            with self.subTest(name=name):
                logged = self.query(provider, name)
                audit = Audit(provider, (owner,))
                audit.collect({name}, logged, self.facts(name))
                row, = audit.report["additional"]
                self.assertEqual((row["name"], row["provider"]), (name, provider))
                self.assertEqual(row["sha256"], hashlib.sha256(row["query"].encode()).hexdigest())
                other = "cvc5" if provider == "z3" else "z3"
                for policy, record in (("native", logged), (other, logged), (provider, ""),
                                       (provider, self.query(other, name)),
                                       (provider, self.query(provider, name, ""))):
                    with self.assertRaises(ValueError):
                        Audit(policy, (owner,)).collect({name}, record, self.facts(name))

    def test_uniqueness_scope(self):
        for owner in ("Generated.Other.solved1", "Generated.UniqueState.determined",
                      "Generated.UniqueState.solved1.extra", "AutoUpgrade.UniqueState.solved1"):
            name = f"Hence.{owner}._hence_z3_1_1"
            with self.subTest(owner=owner), self.assertRaisesRegex(ValueError, "unapproved"):
                Audit("z3", ("Generated", "AutoUpgrade")).collect(
                    {name}, self.query(name=name), self.facts(name))
        name = "Hence.Generated.UniqueState.solved0._native.native_decide.ax_1_1"
        with self.assertRaisesRegex(ValueError, "unapproved"):
            Audit("native").collect({name}, "", self.facts(name))
        name = "Hence.Earlier.UniqueState.solved0._hence_z3_1_1"
        with self.assertRaisesRegex(ValueError, "unapproved"):
            Audit("z3").collect({name}, self.query(name=name), self.facts(name))

    def test_invalid_name(self):
        for name in ("sorryAx", "choice", self.native + "x", self.name + ".extra", self.name[:-4],
                     "Hence.Generated.any._hence_z3unrelated"):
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
