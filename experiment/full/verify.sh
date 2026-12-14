#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
case "${1-}" in
  '') ./ir/verify.sh ;;
  --reuse-ir)
    for src in Curve3Pool.lean UniswapV1.lean Surface.lean amm/*.lean ir/*.lean; do
      [[ -s ${src%.lean}.olean && ! $src -nt ${src%.lean}.olean ]] || {
        echo "Stale $src. Run ./full/verify.sh without --reuse-ir."
        exit 1
      }
    done
    for n in uniswap curve; do
      for x in creation runtime; do cmp "ir/$n.$x.hex" "dispatch/$n.$x.hex"; done
    done
    python3 ir/bench.py uniswap ;;
  *) echo "Usage: ./full/verify.sh [--reuse-ir]" >&2; exit 2 ;;
esac
export LEAN_PATH=".:$(cat .work/leanpath)"
py=.work/ir-venv/bin/python
"$py" full/build.py --bench
"$py" full/observe.py
"$py" full/search.py
check() {
  local module
  for module in "$@"; do
    echo "Checking full/$module"
    lean -j2 -s 65536 -o "full/$module.olean" "full/$module.lean" || return 1
  done
}
check Interface Total History V1 Dispatch &
v1=$!
check Spec Wide Precision Guard Bounds Program
check Acceptance CurveProtocol Payout Settlement Return Quote &
math=$!
check Bytes Artifact
check Relative &
relative=$!
check Reject
wait "$relative"
wait "$v1"
wait "$math"
check Constructor Init &
init=$!
check Link Path Examples Error Budget Search Reachable SearchVM SearchEntry SearchLoop SearchProof Solution Ideal
wait "$init"
python3 amm/audit.py --full
echo 'All listed proofs, local executions and gas measurements passed.'
echo 'Coverage and assumptions are documented in full/README.md.'

