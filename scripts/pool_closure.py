"""Check statement dependencies in a locally regenerated pool deployment."""
from pathlib import Path
from tempfile import TemporaryDirectory

from link_proof import ROOT, run


def validate(output, roots, policy, profile="Stable"):
    lines = output.splitlines()
    seen = [s[5:] for s in lines if s.startswith("ROOT ")]
    if not seen or sorted(seen) != sorted(roots):
        raise ValueError(f"{profile} theorem inventory differs from the audited roots")
    definitions = [s.split(" ", 2) for s in lines if s.startswith("DEF ")]
    modules = sorted({module for _, module, name in definitions})
    if not modules or modules != policy:
        change = sorted(set(modules) ^ set(policy))
        raise ValueError(f"{profile} statement dependencies changed: {change}")
    return len(modules), len(definitions)


def check(folder, roots, profile="Stable"):
    """Run after replay in a private project. Neither source nor manifest supplies Lean code."""
    if profile not in ("V1", "Liquidity", "Stable"):
        raise ValueError("unknown pool statement profile")
    trusted = ROOT / "trusted"
    header = (trusted / f"{profile}Closure.lean.in").read_bytes()
    traversal = (trusted / "PoolClosure.lean.in").read_bytes()
    policy = (trusted / f"{profile.lower()}-roots.txt").read_text().splitlines()
    with TemporaryDirectory() as tmp:
        probe = Path(tmp).resolve() / "PoolClosure.lean"
        probe.write_bytes(header + b"\n" + traversal)
        output = run(folder, "env", "lean", "--trust=0", str(probe))
    modules, definitions = validate(output, roots, policy, profile)
    print(f"Checked {modules} {profile} statement modules ({definitions} definitions)")
