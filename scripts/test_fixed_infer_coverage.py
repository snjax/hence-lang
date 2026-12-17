"""Challenge CompleteFlows against an unchanged generated client and provider."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_project as project


def probes(expected, proof):
    # Mutate the *output* of the generator, after its uniqueness checks.
    # Reuse the actual bytecode certificate's groups and the generated proofs
    # for each row. In particular a duplicate carries a valid proof for itself.
    head, body = expected.split("    Batch.PairHistory.CompleteFlows ")
    prefix, table = body.split(" gs0 [\n      ")
    rules = table.split("]\n#eval", 1)[0].split(",\n      ")
    witnesses = proof.split("\n    ⟨⟨_root_.")[-1].split(",\n      True.intro⟩⟩")[0]
    terms = ("⟨_root_." + witnesses).split(",\n      ")
    assert len(rules) == len(terms) and len(rules) >= 2
    assert '"sellX"' in rules[-2] and '"sellY"' in rules[-1]
    assert "product0" in terms[-2] and "product1" in terms[-1]
    assert "Batch.PairCertificate" in head

    def check(rows, evidence, *, reject=True):
        goal = f"Batch.PairHistory.CompleteFlows {prefix} Client.groups [{', '.join(rows)}]"
        witness = "⟨" + ", ".join([*evidence, "True.intro"]) + "⟩"
        if not reject:
            return f"example : {goal} := {witness}\n"
        # Elaborate each statement outside fail_if_success. A malformed goal
        # or a missing definition must break the test, not count as a refusal.
        return f"""example : {goal} ∨ True := by
  fail_if_success (left; exact {witness})
  exact Or.inr True.intro
"""

    changed = rules[-1].replace(" 997 1000", " 998 1000")
    assert changed != rules[-1]
    return (project.link.PROOF_HEAD + "\n"
            + check(rules, terms, reject=False)
            + check(rules[:-1], terms[:-1])
            + check(rules + rules[-1:], terms + terms[-1:])
            + check(rules[:-1] + rules[-2:-1], terms[:-1] + terms[-2:-1])
            + check([*rules[:-1], changed], terms)
            + "end FormalEVM.PairLink\n")


def main():
    examples = project.views.fixed.ROOT / "examples/fixed"
    with TemporaryDirectory() as folder:
        manifest = Path(folder) / "project.json"
        manifest.write_text(json.dumps({"client": str(examples / "DistinctMarket.lean"),
                                         "providers": str(examples / "Token.lean"),
                                         "rules": {"infer": True}}))
        plan = project.read(manifest)
    generated, = project.generate_many([(plan, [p.read_text() for p in plan.paths])], "native")
    _, expected, proof, binding, _ = project.link.assemble(
        generated.items, plan.rules.tokens, plan.indices, "native", [], rules=plan.rules)
    source = expected + proof + binding + probes(expected, proof)
    project.views.fixed._lake("env", "lean", "--trust=0", "--stdin", source=source)
    print("CompleteFlows accepted inferred rules and rejected omission, extra row, duplicate and changed fee")


if __name__ == "__main__":
    main()
