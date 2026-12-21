"""Check the definition dependencies of a locally regenerated Stable deployment."""
from pathlib import Path
from tempfile import TemporaryDirectory

from link_proof import ROOT, run


def validate(output, roots, policy):
    lines = output.splitlines()
    seen = [s[5:] for s in lines if s.startswith("ROOT ")]
    if not seen or sorted(seen) != sorted(roots):
        raise ValueError("Stable theorem inventory differs from the audited roots")
    definitions = [s.split(" ", 2) for s in lines if s.startswith("DEF ")]
    modules = sorted({module for _, module, name in definitions})
    if not modules or modules != policy:
        change = sorted(set(modules) ^ set(policy))
        raise ValueError(f"Stable statement dependencies changed: {change}")
    return len(modules), len(definitions)


def check(folder, roots):
    """Run only inside a private project after Lean replay. No user inputs are code."""
    trusted = ROOT / "trusted"
    with TemporaryDirectory(dir=folder / ".lake") as tmp:
        probe = Path(tmp).resolve() / "StableClosure.lean"
        probe.write_bytes((trusted / "StableClosure.lean.in").read_bytes())
        output = run(folder, "env", "lean", "--trust=0", str(probe))
    policy = (trusted / "stable-roots.txt").read_text().splitlines()
    modules, definitions = validate(output, roots, policy)
    print(f"Checked {modules} Stable statement modules ({definitions} definitions)")
