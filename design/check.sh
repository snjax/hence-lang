#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
export LEAN_PATH="$tmp"
for mod in Traces Quota QuotaProperties QuotaLayout QuotaProof Check; do
  lean --trust=0 -DwarningAsError=true -o "$tmp/$mod.olean" "$mod.lean" | tee "$tmp/$mod.log"
done
python3 - "$tmp/Check.log" <<'PY'
from pathlib import Path
import re
import sys

expected = set(re.findall(r"^#print axioms (\S+)$", Path("Check.lean").read_text(), re.M))
log = Path(sys.argv[1]).read_text()
found = set()
for name, deps in re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log):
    found.add(name)
    extra = {s.strip() for s in deps.split(",") if s.strip()} - {"propext", "Quot.sound", "Classical.choice"}
    if extra:
        sys.exit(f"Unexpected axiom dependencies in {name} {extra}")
if not expected or expected != found:
    sys.exit(f"Missing or unexpected statements {expected ^ found}")
print(f"Checked {len(expected)} statements in the storage example.")
PY
