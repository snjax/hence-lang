#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_PATH=".:$(cat .work/leanpath)"
export PYTHONDONTWRITEBYTECODE=1
if [[ ! -e dispatch/Classification.olean || ! -e Surface.olean ]]; then
  echo 'Run ./verify.sh --amm from experiment to build the base proofs first.' >&2
  exit 1
fi
if [[ "${1:-}" == --smt ]]; then
  if [[ ! -x .work/amm-smt/bin/python ]]; then
    uv venv --python 3.12 .work/amm-smt
  fi
  uv pip install --python .work/amm-smt/bin/python z3-solver==5.5.0.0 cvc5==1.5.0
  .work/amm-smt/bin/python amm/smt.py | tee .work/amm-smt.log
  python3 amm/compare.py | tee .work/amm-timing.log
fi
python3 amm/programs.py
python3 amm/coverage.py
modules=(amm/Relations UniswapV1 Curve3Pool amm/Certificates amm/Machine amm/Programs
  amm/Binding amm/Reads amm/Prices amm/LiquidityToken amm/Admin amm/Trades amm/Routes
  amm/Liquidity amm/Market amm/Root amm/Criterion amm/Settlement amm/CurveExchange amm/Newton
  amm/Arithmetic amm/Loop amm/Iteration amm/Validated amm/Acceptance amm/Precision amm/Verified amm/EndToEnd amm/Total amm/LP amm/Guard amm/History amm/Direct)
verify_modules() {
  for m in "${modules[@]}"; do
    local start=$SECONDS
    printf 'Checking %s\n' "$m"
    lean -j2 -s 65536 -o "$m.olean" "$m.lean" || return 1
    printf 'Checked %s in %ds\n' "$m" "$((SECONDS-start))"
  done
}
verify_modules | tee .work/amm.log
if grep -E 'sorryAx|native_decide|declaration uses .sorry.' .work/amm.log; then
  echo 'Unexpected proof dependency' >&2
  exit 1
fi
python3 amm/audit.py
python3 amm/mutation.py | tee .work/amm-negative.log
echo 'AMM body equations and mathematical lemmas checked. See amm/coverage.json for pending bodies.'
