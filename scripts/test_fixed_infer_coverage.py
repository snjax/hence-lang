"""Check generated flow coverage and an independent rate pin across a DSL edit."""

from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_project as project
from test_fixed_pair_flows import PairFlows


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


def check_rate(plan, generated, *, changed):
    args = generated.items, plan.rules.tokens, plan.indices, "native", []
    _, expected, proof, binding, _ = project.link.assemble(*args, rules=plan.rules)
    # Check the full inferred delivery, including both concrete bytecode images.
    source = expected + proof + binding
    if not changed:
        source += probes(expected, proof)
    project.views.fixed._lake("env", "lean", "--trust=0", "--stdin", source=source)

    # Same packages, independent --flow-rules. Replay only the generated DSL
    # obligations here. A generic Lean failure must not pass the negative test.
    _, expected, proof, _, _ = project.link.assemble(*args, **plan.checks["pinned"])
    errors = ("could not verify observed product sellX coinX coinY 997 1000",
              "could not verify observed product sellY coinY coinX 997 1000") if changed else ()
    PairFlows().replay_rules(expected, proof, errors)


def main():
    examples = project.views.fixed.ROOT / "examples/fixed"
    with TemporaryDirectory() as folder:
        manifest = Path(folder) / "project.json"
        pinned = Path(folder) / "DistinctMarket.rules"
        pinned.write_text("""token coinX
token coinY
distinct coinX coinY
product sellX coinX coinY 997 1000
product sellY coinY coinX 997 1000
""")
        original = examples / "DistinctMarket.lean"
        edited = Path(folder) / original.name
        source = original.read_text()
        assert source.count("received * 997") == 1
        edited.write_text(source.replace("received * 997", "received * 998"))

        def read(client):
            manifest.write_text(json.dumps({
                "client": str(client), "providers": str(examples / "Token.lean"),
                "rules": {"infer": True}, "checks": {"pinned": {"rules": pinned.name}},
            }))
            return project.read(manifest)

        old, new = read(original), read(edited)
        assert old.checks == new.checks
        assert old.rules == replace(old.checks["pinned"]["rules"], complete_flows=True)
        products = (("sellX", "coinX", "coinY", "998", "1000"), ("sellY", "coinY", "coinX", "998", "1000"))
        assert new.rules == replace(old.rules, products=products)
        report = project.obligations(new.rules, new.requests, new.peer_requests)
        assert report["product"] == products and report["flowCoverage"] == "all sequence methods"
        # One image per distinct input. The unchanged Token (including supply)
        # is shared by the two clients and by both roles.
        before, after = project.generate_many(
            [(plan, [p.read_text() for p in plan.paths]) for plan in (old, new)], "native")
    assert before.items[1:] == after.items[1:]
    assert before.items[0][2]["abi.json"] == after.items[0][2]["abi.json"]
    assert before.items[0][2]["runtime.hex"] != after.items[0][2]["runtime.hex"]
    with ThreadPoolExecutor(max_workers=min(2, project.views.workers())) as pool:
        baseline = pool.submit(check_rate, old, before, changed=False)
        updated = pool.submit(check_rate, new, after, changed=True)
        baseline.result()
        updated.result()
    print("CompleteFlows accepted inferred rules and rejected omission, extra row, duplicate and changed fee")
    print("Inferred rules:", json.dumps(report, sort_keys=True))
    print("Pinned 997/1000 accepted the original and rejected sellX and sellY at 998/1000")


if __name__ == "__main__":
    main()
