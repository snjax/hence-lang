#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
python3 dispatch/differential.py
python3 dispatch/measure.py erc20
python3 dispatch/measure.py uniswap
export UV_CACHE_DIR="$PWD/.work/uv-cache" UV_PYTHON_INSTALL_DIR="$PWD/.work/uv-python"
scratch="$(mktemp -d "$PWD/.work/dispatch.XXXXXXXX")"
trap 'rm -rf -- "$scratch"' EXIT
uv venv --python 3.8.20 "$scratch/venv"
uv pip install --python "$scratch/venv" -r curve/requirements.txt
"$scratch/venv/bin/python" dispatch/measure.py curve
