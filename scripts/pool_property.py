"""Prove a pool property from source and optionally transfer it to a verified deployment."""
import re
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_trust
from check import check_axioms
from pool_project import lp, resolve
import pool_project
from stable_proof import MODEL, specialize_model

ROOTS = ("SourceClaim.noRoundTrip", "DSL.Examples.Stable.Priced.extrema")


def claim(plan, linked):
    pool, a, b, c = plan.addresses
    params = dict(SOURCE=lp.literal(plan.source), LINKS=lp.literal(plan.addresses), POOL=pool, A=a, B=b, C=c,
                  TRANSLATION="by rw [sameSource]; exact Hence.Stable.requested.2.1" if linked else
                  "⟨by decide +kernel⟩",
                  IDENTITY="""set_option pp.maxSteps 128 in
private theorem sameSource : source = Stable.projectSource := by
  unfold source Stable.projectSource
  with_reducible rfl
""" if linked else "")
    template = (lp.ROOT / "scripts/PoolRoundTrip.lean.in").read_text()
    if linked:
        # The deployment has already proved the exact translation. Lean checks
        # the type again against the independently supplied literal source.
        template = ("import StableLink\nimport Hence.DSL.TokenFlow\n" + template +
                    (lp.ROOT / "scripts/PoolFlowLift.lean.in").read_text())
    return re.sub(r"@([A-Z_]+)@", lambda m: str(params[m[1]]), template)


def certificate(plan):
    if not (plan.full and plan.stable):
        raise ValueError("--no-round-trip requires a full Stable .hence contract with a deployment block")
    sections = {}
    imports = dict.fromkeys(("Hence.DSL.PoolSource", "Hence.DSL.TokenFlow"))

    def include(module):
        if module in sections or module in imports:
            return
        if not module.startswith(MODEL):
            if not module.startswith("Hence.DSL."):
                raise ValueError("unexpected dependency in model proof: " + module)
            imports[module] = None
            return
        path = lp.ROOT / (module.replace(".", "/") + ".lean")
        text = specialize_model(module, path.read_text(), plan.link)
        text = re.sub(r"^import (Hence[\w.]+)$", lambda m: include(m[1]) or "", text, flags=re.M)
        sections[module] = text.strip()

    include(MODEL + "Extrema")
    include(MODEL + "Cycle")
    parser, _ = (lp.ROOT / "scripts/PoolPlan.lean").read_text().split("-- CLI\n")
    header = "\n".join("import " + name for name in imports)
    return list(imports), "\n\n".join((header, *sections.values(), parser, claim(plan, False)))


def check_lean(folder, proof, roots):
    with TemporaryDirectory(dir=lp.WORK) as tmp:
        path = Path(tmp).resolve() / "PoolProof.lean"
        path.write_text(proof)
        report = lp.run(folder, "env", "lean", "--trust=0", str(path))
    check_axioms(report, roots)
    return report


def prove(source, out, package=None, *, check=False):
    output = auto_trust.ProofOutput(out, None, check, "property")
    plan = resolve(source)
    modules, proof = certificate(plan)
    output.compare(proof)
    lp.run(lp.ROOT, "build", *modules)
    if package is None:
        report = check_lean(lp.ROOT, proof, ROOTS)
    else:
        reports = []

        def transfer(folder):
            roots = (*ROOTS, "SourceClaim.lift", "SourceClaim.deployed")
            reports.append(check_lean(folder, claim(plan, True), roots))

        pool_project.prove(plan, package.absolute(), check=True, after_replay=transfer)
        report, = reports
        # Replay the standalone model separately from the deployment lift.
        if out is not None:
            check_lean(lp.ROOT, proof, ROOTS)
        print("Verified the aggregate bound on every interval of Exchange receipts under Stable.applicable.")
    output.finish(proof, None)
    print("Proved for the specified pool after seeding. Across any nonempty sequence of committed")
    print("swaps, traders in aggregate lose at least one base unit of some token.")
    print(report, end="")
