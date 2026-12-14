#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
[[ -s .work/leanpath ]] || ./setup.sh
[[ -s generated/ABI.lean ]] || python3 abi.py
build=.work/rounding-build
mkdir -p "$build/generated" "$build/rounding"
export LEAN_PATH="$build:$(cat .work/leanpath)"
for m in generated/ABI Notation Contracts Quotations Stable UniProofs CurveProofs \
         rounding/Geometry rounding/Surplus rounding/Boundary rounding/Traces \
         rounding/Pool rounding/Liquidity rounding/Packing rounding/Integer; do
  printf 'Checking %s\n' "$m"
  lean -j2 -s 65536 -o "$build/$m.olean" "$m.lean"
done
python3 amm/audit.py --rounding
