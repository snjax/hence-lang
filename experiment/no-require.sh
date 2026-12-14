#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD"
scratch="$(mktemp -d "$PWD/.work/plain.XXXXXXXX")"
trap 'rm -rf -- "$scratch"' EXIT
cp -R erc20 "$scratch/"
cp *.lean lean-toolchain "$scratch/"
mkdir -p "$scratch/generated"
cp generated/ABI.lean "$scratch/generated/"
cd "$scratch"
export LEAN_PATH=".:$(cat "$root/.work/leanpath")"
grep -q 'require available >= value else ERC20InsufficientBalance' FixedToken.lean
sed -i '/let available = src.balance/d; /require available >= value else ERC20InsufficientBalance/d' FixedToken.lean
for m in generated/ABI Notation ProtocolCore Protocol FixedToken Contracts Quotations TokenProofs; do
  lean -j 2 -o "$m.olean" "$m.lean"
done
lean -j 2 --run Generate.lean
grep -q '"typedBalance":false' generated/erc20.json
python3 -B erc20/run.py
cmp erc20/runtime.hex "$root/erc20/empty.runtime.hex"
cmp erc20/fixture.json "$root/erc20/fixture-empty.json"
echo "No require. Theorems, deployment, receipts and bare-revert runtime verified."
