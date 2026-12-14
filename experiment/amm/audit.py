"""Check transitive axiom dependencies of each public AMM theorem with Lean."""
from pathlib import Path
import re
import subprocess
import sys

scope = {"--ir": "ir", "--full": "full", "--rounding": "rounding"}.get(
    sys.argv[1] if len(sys.argv) > 1 else "", "amm")
paths = sorted(Path(scope).glob("*.lean"))
if scope == "amm":
    paths += [Path("UniswapV1.lean"), Path("Curve3Pool.lean")]
names = []
for file in paths:
    ns = []
    for line in file.read_text().splitlines():
        if line.startswith("namespace "):
            ns.append(line.split()[1])
        elif line.startswith("end "):
            assert ns.pop() == line.split()[1], (file, line)
        elif match := re.match(r"^(?:@\[[^]]+\] )?theorem ([\w'.]+)", line):
            names.append(".".join(ns + [match[1]]))
    assert not ns, (file, ns)
assert len(names) == len(set(names)) > 0
src = Path(f".work/{scope}-audit.lean")
src.write_text("".join(f"import {'.'.join(p.with_suffix('').parts)}\n" for p in paths) +
               "".join(f"#print axioms {n}\n" for n in names))
log = Path(f".work/{scope}-audit.log")
with log.open("w") as out:
    subprocess.run(["lean", "-j2", "-s", "65536", str(src)], stdout=out, stderr=subprocess.STDOUT, check=True)
allowed = {"propext", "Classical.choice", "Quot.sound"}
found = set()
used = set()
for name, deps in re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log.read_text()):
    found.add(name)
    axioms = {x.strip() for x in deps.split(",") if x.strip()}
    if axioms - allowed:
        raise SystemExit(f"Unexpected axioms in {name}: {axioms - allowed}")
    used.update(axioms)
if set(names) != found:
    raise SystemExit(f"Missing or unexpected declarations: {found ^ set(names)}")
print(f"Checked axiom dependencies of {len(found)} public theorems. Used {', '.join(sorted(used))}.")
