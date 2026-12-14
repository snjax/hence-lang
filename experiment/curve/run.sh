#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
scratch="$(mktemp -d "${TMPDIR:-/tmp}/curve-verify.XXXXXXXX")"
trap 'rm -r -- "$scratch"' EXIT
export UV_CACHE_DIR="${UV_CACHE_DIR:-$scratch/cache}"
export UV_PYTHON_INSTALL_DIR="${UV_PYTHON_INSTALL_DIR:-$scratch/python}"
export PYTHONDONTWRITEBYTECODE=1
uv venv --python 3.8.20 "$scratch/venv"
uv pip install --python "$scratch/venv" -r requirements.txt
export PATH="$scratch/venv/bin:$PATH"
mkdir -p "$scratch"/{generated,curve}
cp ../generated/curve.json "$scratch/generated/"
cp bench.py build.py ./*.vy "$scratch/curve/"
python "$scratch/curve/build.py"
python "$scratch/curve/bench.py"
for f in ./*.hex ./*.json; do
  cmp "$f" "$scratch/curve/$f"
done
echo 'All bytecode, observations and measurements reproduced'
cd ..
lean -j 2 curve/Lowering.lean
# Negative control in isolation. Change GT to LT in the first checked ADD.
cp curve/Lowering.lean "$scratch/curve/"
python - "$scratch/curve/runtime.hex" <<'PY'
from pathlib import Path
import sys
path = Path(sys.argv[1])
code = path.read_text()
at = 2 + 2 * (304 + 4)
assert code[at:at+2] == '11'
path.write_text(code[:at] + '10' + code[at+2:])
PY
if lean -j 2 "$scratch/curve/Lowering.lean" >"$scratch/mutation.log" 2>&1; then
  echo 'Unexpected success after changing ADD overflow predicate' >&2
  exit 1
fi
grep -q 'run addCode' "$scratch/mutation.log"
grep -q 'is not definitionally equal to target' "$scratch/mutation.log"
echo 'Negative control passed. Lean rejected the altered ADD check at PC 308'
