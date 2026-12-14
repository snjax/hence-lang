#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
./setup.sh
export LEAN_PATH=".:$(cat .work/leanpath)"
export PYTHONDONTWRITEBYTECODE=1
mkdir -p generated
python3 abi.py
python3 grid.py
python3 dispatch/prove.py
python3 token/creation.py
verify_module() {
  printf '\nChecking %s\n' "$1"
  lean -j 2 -s 65536 -o "$1.olean" "./$1.lean"
}
check_math() {
  for m in generated/ABI ProtocolCore Protocol FixedToken Notation Contracts Quotations Stable TokenProofs UniProofs CurveProofs Surface generated/Reserves Grid Fragment TokenCode UniCode curve/Lowering Dispatch dispatch/Instances dispatch/Classification \
      token/VM token/Direct token/Raw token/Model token/Ledger token/Refine token/Actions token/Invariants token/Complete token/Keccak token/Deploy token/Equations token/Binding token/Certified; do
    verify_module "$m" || return 1
  done
  (
    export LEAN_PATH=".:$PWD:$LEAN_PATH"
    cd .work/rebased
    for m in Fragment TokenCode UniCode Lowering; do
      verify_module "$m" || exit 1
    done
  )
}
check_math | tee .work/proofs.log
if grep -E 'sorryAx|native_decide|declaration uses .sorry.' .work/proofs.log; then
  echo "Unexpected proof dependency" >&2
  exit 1
fi
if [[ "${1:-}" == "--amm" || "${1:-}" == "--full" ]]; then
  ./amm/verify.sh
fi
verify_module dispatch/Selectors | tee .work/selectors.log
verify_module token/ABI | tee .work/token-abi.log
python3 dispatch/mutation.py
python3 token/mutation.py
python3 token/dsl_tests.py
lean -j 2 --run Generate.lean
if [[ "${1:-}" == "--full" ]]; then
  ./bench.sh | tee .work/bench.log
  ./dispatch/bench.sh | tee .work/dispatch-bench.log
  python3 token/anvil.py | tee .work/token-anvil.log
fi
python3 fixtures.py
verify_module Replay
verify_module generated/Cases
verify_module Checks | tee .work/finite.log
verify_module token/CrossCheck | tee .work/token-crosscheck.log
python3 summary.py
echo 'General theorems, entry for 81 ABI methods, FixedToken DSL, constructor and all 9 methods, 23 finite EVM executions and 39 Jaune comparisons checked.'
