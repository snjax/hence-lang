"""Prove a property against one approved pool specification without assembling an image."""
import re
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_trust
from check import check_axioms
from pool_project import lp, resolve
from stable_proof import MODEL, specialize_model

ROOTS = ("SourceClaim.noRoundTrip", "DSL.Examples.Stable.Priced.extrema")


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
    pool, a, b, c = plan.addresses
    params = dict(SOURCE=lp.literal(plan.source), LINKS=lp.literal(plan.addresses), POOL=pool, A=a, B=b, C=c)
    parser, _ = (lp.ROOT / "scripts/PoolPlan.lean").read_text().split("-- CLI\n")
    template = (lp.ROOT / "scripts/PoolRoundTrip.lean.in").read_text()
    claim = re.sub(r"@([A-Z_]+)@", lambda m: str(params[m[1]]), template)
    header = "\n".join("import " + name for name in imports)
    return list(imports), "\n\n".join((header, *sections.values(), parser, claim))


def prove(source, out):
    auto_trust.check_output(out, None)
    plan = resolve(source)
    modules, proof = certificate(plan)
    lp.run(lp.ROOT, "build", *modules)
    with TemporaryDirectory(dir=lp.WORK) as tmp:
        path = Path(tmp) / "PoolProof.lean"
        path.write_text(proof)
        report = lp.run(lp.ROOT, "env", "lean", "--trust=0", str(path))
    check_axioms(report, ROOTS)
    auto_trust.publish(out, proof, None)
    print("Proved for the specified pool after seeding. Across any nonempty sequence of committed")
    print("swaps, traders in aggregate lose at least one base unit of some token.")
    print(report, end="")
