#!/usr/bin/env bash
# Exercise the installed product outside the checkout, with no global Python.
set -euo pipefail
cd "$(dirname "$0")/.."
version=$(node -p "require('./package.json').version")
package="$PWD/dist/hence-lang-cli-$version.tgz"
if [[ $# == 0 ]]; then
    npm run bundle
elif [[ $1 != --packed ]]; then
    echo "usage: npm test [-- --packed]" >&2
    exit 2
fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export XDG_CACHE_HOME="$PWD/.work/npm-cli/cache"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
mkdir "$tmp/no-python" "$tmp/my project"
for cmd in python python3 pip pip3; do
    printf '#!/bin/sh\necho "unexpected system Python" >&2\nexit 99\n' > "$tmp/no-python/$cmd"
    chmod +x "$tmp/no-python/$cmd"
done
export PATH="$tmp/no-python:$tmp/global/bin:$PATH"
cd "$tmp/my project"
npm install --prefix "$tmp/global" --cache "$tmp/npm-cache" --global --offline --ignore-scripts "$package"
[[ $(command -v hence) == "$tmp/global/bin/hence" ]]
export PYTHONHOME=/missing PYTHONPATH=/missing HENCE_SOLVER_PYTHON=/missing
export ELAN_TOOLCHAIN=invalid LEAN_PATH=/missing LEAN_SRC_PATH=/missing
[[ $(hence --version) == "hence $version" ]]
hence --help > help.txt
grep -q 'hence build' help.txt
hence import --help > import.txt
grep -q -- '--prove' import.txt
hence examples
cp examples/auto/Allocation.hence original.hence
if hence examples 2>error; then exit 1; fi
grep -q 'examples exists here' error
cmp examples/auto/Allocation.hence original.hence

# The last line is the report or the rejection.
rejects() {
    local reason=$1 code=0; shift
    hence "$@" --json > rejected.json || code=$?
    [[ $code == 3 ]] && tail -n 1 rejected.json | grep -q "\"reason\": \"$reason\""
}
mkdir mine
cp examples/auto/ShareLedger.hence mine/Shares.hence
sed 's|^import ".*"|import "Shares.hence"|' examples/core/properties/ShareLedger.hence > mine/Rules.hence

# Works before anything is built, and compiles the engine once.
hence explain mine/Shares.hence | tee explain.log
grep -q '^redeem(uint256)' explain.log
hence build mine/Shares.hence Shares | tee core-build.log
grep -q '^Verified  Shares' core-build.log
mv Shares "sent package"
hence verify mine/Shares.hence "sent package" --json > core-verify.json
node -e '
  const r = JSON.parse(require("fs").readFileSync("core-verify.json", "utf8"));
  if (r.status !== "verified" || r.tactics !== "compiled" || !r.methods.every(m => m.gas > 0)) throw Error("Unexpected report");
'
hence prove mine/Rules.hence --package "sent package" | tee core-prove.log
[[ $(grep -c ': proved$' core-prove.log) == 2 ]]
[[ $(grep -c 'holds for every contract that was created with the creation code' core-prove.log) == 2 ]]

# The acceptance test of BETA.md: other economics need only an edit of the source.
sed 's/assets = 17/assets = 19/' mine/Shares.hence > mine/Richer.hence
if cmp -s mine/Shares.hence mine/Richer.hence; then exit 1; fi
hence build mine/Richer.hence Richer | grep '^Verified  Richer'
hence verify mine/Richer.hence Richer | grep '^Verified  Richer'
sed 's|"Shares.hence"|"Richer.hence"|' mine/Rules.hence > mine/RicherRules.hence
hence prove mine/RicherRules.hence --package Richer > richer.log
[[ $(grep -c 'holds for every contract that was created with the creation code' richer.log) == 2 ]]
rejects source verify mine/Richer.hence "sent package"

# A false property, another source, and a runtime that differs in one byte. Its hash in the hints is
# enough to refuse the last one. untrusted/core_suite.py tests altered bytes with correct hashes.
sed 's/<= issued/< issued/' mine/Rules.hence > mine/Wrong.hence
if hence prove mine/Wrong.hence > wrong.log; then exit 1; fi
# The first member has all units, so the constructor breaks it already.
grep -q 'fails in constructor, mine/Shares.hence' wrong.log
grep -q 'these calls break it: constructor()' wrong.log
sed 's/assets/funds/g' mine/Shares.hence > mine/Renamed.hence
rejects source verify mine/Renamed.hence "sent package"
cp -r "sent package" damaged
sed -i 's/..$/00/' damaged/runtime.hex
rejects hints verify mine/Shares.hence damaged

# A theorem in Lean about every history of the contract, down to the package, and a wrong one with the calls that break it.
mkdir -p mine/theorems
cat > mine/theorems/Ledger.lean <<'LEAN'
import Hence.Theory
open Hence.Core Spec

hence_import ShareLedger as Shares from "../Shares.hence"

theorem within_the_cap (h : Life Shares.spec) : h.now.issued <= 10^18 := by
  have := h.valid
  simp_all [Shares.Valid]

theorem never_empty (h : Life Shares.spec) : 0 < h.now.assets := by
  sorry
LEAN
if hence theorem mine --package "sent package" --jobs "$LEAN_NUM_THREADS" > theorem.log; then exit 1; fi
grep -q '^within_the_cap: proved' theorem.log
grep -q 'proved for the bytecode in sent package' theorem.log
grep -q '^never_empty: false' theorem.log
grep -q 'calls redeem' theorem.log

# A contract that relies on the certificate of another one.
feed=examples/core/external/PriceFeed.hence
hence build "$feed" Feed > /dev/null
hence build examples/core/external/BoundShop.hence Shop --callee "$feed" Feed | tee shop.log
grep -q '^To check before you rely on it' shop.log

# The search for the proof can run without machine code, and it finds the same.
hence verify "$feed" Feed --tactics interpreted --json > slow.json
hence verify "$feed" Feed --json > fast.json
grep -q '"tactics": "interpreted"' slow.json
cmp <(sed 's/"tactics": "[a-z]*"//' slow.json) <(sed 's/"tactics": "[a-z]*"//' fast.json)
echo 'Installed Hence CLI passed.'
