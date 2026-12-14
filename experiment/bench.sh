#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD"
scratch="$(mktemp -d "$PWD/.work/bench.XXXXXXXX")"
trap 'rm -rf -- "$scratch"' EXIT
cp -R erc20 generated "$scratch/"
python3 -B "$scratch/erc20/run.py"
for f in erc20/*.{hex,json,sol,yul}; do
  cmp "$f" "$scratch/$f"
done
./no-require.sh
python3 -B uniswap/bench.py --check
python3 -B uniswap/capture_swap.py --check
python3 -B uniswap/matrix.py --check
export UV_CACHE_DIR="$root/.work/uv-cache" UV_PYTHON_INSTALL_DIR="$root/.work/uv-python"
./curve/run.sh
