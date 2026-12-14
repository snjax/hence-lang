#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
# In particular, never reuse an older compiled version of a changed DSL.
base_current() {
  [[ -s .work/leanpath ]] || return 1
  for source in ProtocolCore.lean Protocol.lean Surface.lean Dispatch.lean dispatch/{Instances,Classification}.lean \
      token/VM.lean generated/ABI.lean UniswapV1.lean Curve3Pool.lean amm/*.lean; do
    [[ -f ${source%.lean}.olean && ! $source -nt ${source%.lean}.olean ]] || return 1
    [[ ! $source -nt amm/Direct.olean ]] || return 1
  done
}
if ! base_current; then
  ./verify.sh --amm
fi
export LEAN_PATH=".:$(cat .work/leanpath)"
export UV_CACHE_DIR="$PWD/.work/uv-cache" UV_PYTHON_INSTALL_DIR="$PWD/.work/uv-python"
py=.work/ir-venv/bin/python
if [[ ! -x $py ]]; then
  uv venv --python 3.8.20 .work/ir-venv
fi
uv pip install --python "$py" -r curve/requirements.txt
python3 ir/frontend.py uniswap
"$py" ir/frontend.py curve
python3 ir/lower.py
check_module() {
  local start=$SECONDS
  printf 'Checking ir/%s\n' "$1"
  lean -j2 -s 65536 -o "ir/$1.olean" "ir/$1.lean"
  printf 'Checked ir/%s in %ds\n' "$1" "$((SECONDS-start))"
}
check_module Code
lean -s 65536 --run ir/Code.lean ir/uniswap ir/curve
for name in uniswap curve; do
  for image in creation runtime; do
    cmp "ir/$name.$image.hex" "dispatch/$name.$image.hex"
  done
done
python3 ir/bind.py
for module in Ops Blocks Images Bindings Chain Deploy Rules Trades Liquidity Effects Admission Swaps Routing Pair View PoolRows Quote Hash Counterexample Raw Surface Skew; do
  check_module "$module"
done
python3 amm/audit.py --ir
python3 ir/negative.py
python3 ir/bench.py uniswap
"$py" ir/bench.py curve
"$py" ir/observe.py
echo 'IR builds, local proofs, negative controls and gas measurements passed.'
echo 'Protocol verification incomplete. Curve 3pool violates tolerance 1 in the checked quote.'
