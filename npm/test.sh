#!/usr/bin/env bash
# Exercise the installed product outside the checkout, with no global Python.
set -euo pipefail
cd "$(dirname "$0")/.."
checkout="$PWD"
version=$(node -p "require('./package.json').version")
package="$PWD/dist/hence-lang-cli-$version.tgz"
if [[ $# == 0 ]]; then
    npm run bundle
elif [[ $1 != --packed && $1 != --protocols && $1 != --core ]]; then
    echo "usage: npm test [-- --packed | --protocols | --core]" >&2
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
hence --engine alpha --help > help.txt
grep -q 'three-pool-linked' help.txt
hence examples
hist=examples/historical
for file in inputs.json gas.tsv history.jsonl v1/inputs.json v1/gas.tsv v1/history.jsonl registry.{creation,runtime}.hex; do
    cmp "$checkout/bench/results/v1-market/replay/$file" "$hist/market/$file"
done
cmp "$checkout/Hence/DSL/ThreePool/ThreePool.hence" "$hist/three-pool/ThreePool.hence"
cmp "$checkout/Hence/DSL/ThreePool/Public.hence" "$hist/three-pool/Public.hence"
for file in inputs.json gas.tsv history.jsonl; do
    cmp "$checkout/bench/results/three_pool/$file" "$hist/three-pool/$file"
done
if [[ ${1:-} == --protocols ]]; then
    bash "$checkout/npm/protocols.sh"
    for image in creation runtime; do
        cmp "$checkout/bench/results/three_pool/pool.$image.hex" "incoming/three-pool/$image.hex"
    done
    exit
fi
if [[ ${1:-} == --core ]]; then
    . "$checkout/npm/core.sh"
    exit
fi
src=examples/auto/Allocation.hence
cp "$src" original.hence
if hence examples 2>error; then exit 1; fi
grep -q 'File exists' error
cmp "$src" original.hence
pool=examples/pools/projects/FullStable.hence
hence explain "$pool" --engine alpha > stable.json
grep -q '"pool_runtime_bytes": 1871' stable.json
hence prove "$pool" --engine alpha --no-round-trip --out Flow.lean | tee flow.log
grep -q 'Hence.SourceClaim.noRoundTrip' flow.log
grep -q 'TokenFlow.NoRoundTrip c' Flow.lean
cp Flow.lean Flow.saved
hence prove "$pool" --engine alpha --no-round-trip --out Flow.lean --check | tee flow-check.log
grep -q 'Verified existing property proof with strict replay' flow-check.log
cmp Flow.saved Flow.lean
sed 's/fee \* 2500/fee * 2000/g' "$pool" > changed-fee.hence
if hence prove changed-fee.hence --engine alpha --no-round-trip --out Flow.lean --check 2>error; then exit 1; fi
grep -q 'proof differs' error
cmp Flow.saved Flow.lean
hence prove examples/fixed/Token.hence --engine alpha --conserves-supply --out Supply.lean | tee issuance.log
grep -q "Hence.SourceClaim.issuedSupply" issuance.log
test -s Supply.lean
hence explain examples/fixed/Token.hence --engine alpha > token.log
grep -q 'transferFrom' token.log
grep -Fq 'Direct entry, no external calls, no transient reads.' token.log
hence explain examples/fixed/Token.hence --engine alpha --guarded > guarded.log
grep -Fq 'transferFrom 0x23b872dd checked delegated transfer' guarded.log
hence demo arbitrage | tee arbitrage.log
grep -q 'A sent 10000000000000000000, A received 9988004194104307008' arbitrage.log
if hence explain examples/fixed/Count.lean --engine alpha 2>error; then exit 1; fi
grep -q 'use --engine fixed' error

out="output directory/Allocation"
hence explain "$src" --engine auto | tee allocation.log
grep -Fq 'Derived   fees = 10000 - (free + reserved)' allocation.log
grep -Fq 'May write free, reserved, fees' allocation.log
hence build "$src" "$out" --engine auto
hence verify "$src" "$out" --engine auto
hence prove "$src" --engine alpha --nondecreasing fees --out Fees.lean
hence prove "$src" --engine alpha --nondecreasing fees --out Fees.lean --check --package "$out" | tee fees.log
grep -q 'Verified existing property proof with strict replay' fees.log
[[ ! -e "$out/trust.json" ]]
sed 's/10000/9000/g' "$src" > changed.hence
if hence prove changed.hence --engine alpha --nondecreasing fees --out Fees.lean --check 2>error; then exit 1; fi
grep -q 'proof differs' error
if hence verify changed.hence "$out" --engine auto 2>error; then exit 1; fi
grep -q 'source mismatch' error
rate=examples/auto/curves/Rate.hence
hence build "$rate" "Packed rate" --engine auto --pack
hence build "$rate" "Plain rate" --engine auto
if hence upgrade "$rate" "Packed rate" "$rate" "Plain rate" --keep-behavior --out Wrong.lean 2>error; then
    echo 'Accepted packed storage without a migration.' >&2
    exit 1
fi
test ! -e Wrong.lean
hence upgrade "$rate" "Packed rate" "$rate" "Plain rate" --keep-behavior \
    --migrate-layout --migration-code unpack.hex --out Migration.lean | tee upgrade.log
grep -q 'Proved the exact migration runtime' upgrade.log
grep -q 'Proved equal DSL plans' upgrade.log
test -s Migration.lean
test -s unpack.hex
for solver in z3 cvc5; do
    src=examples/auto/Matching.hence
    hence build "$src" "$solver" --engine auto --trust "$solver"
    hence verify "$src" "$solver" --engine auto --trust "$solver"
    node -e '
      const s = process.argv[1];
      const report = require("./" + s + "/trust.json");
      if (report.policy !== s || !report.additional.some(e => e.provider === s && e.result === "unsat"))
        throw Error("Expected a solver-backed proof from " + s);
    ' "$solver"
done
cmp z3/creation.hex cvc5/creation.hex
cmp z3/runtime.hex cvc5/runtime.hex
# A recipient can verify the same files without overwriting any of them.
limits=examples/static/Limits.hence
view=examples/static/LimitsView.hence
hence build "$limits" --engine alpha Limits --qualify | tee limits.log
grep -q '^Conformance  .*"reachableEntries": {"status": "proved"' limits.log
hence verify "$limits" --engine alpha Limits --qualify | tee limits-verify.log
cmp <(grep '^Conformance  ' limits.log) <(grep '^Conformance  ' limits-verify.log)
bounded=(upgrade "$limits" Limits "$limits" Limits --keep-behavior --migrate-layout
         --migration-code bounded.hex --migration-init bounded-init.hex
         --migration-create 0x12345 0xabcde 128 --out Bounded.lean)
hence "${bounded[@]}" | tee bounded.log
grep -q 'Bounded relay' bounded.log
hence "${bounded[@]}" --check | tee bounded-check.log
grep -q 'Verified existing upgrade proof with strict replay' bounded-check.log
hence build "$view" --engine alpha Reader --at 0x0200263c30f3ce294566934bf86da4e4bb47b16f \
    --peer "$limits" --peer-package Limits
rollout=(upgrade "$limits" Limits "$limits" Limits --keep-behavior --funded --migrate-layout
         --migration-code proxy.hex --migration-init init.hex --migration-create 0x12345 0xabcde 128
         --migration-reader "$view" Reader --out System.lean)
hence "${rollout[@]}"
hence "${rollout[@]}" --check | tee checked.log
grep -q 'Verified existing upgrade proof with strict replay' checked.log
grep -q 'READER 1  0xf683d6e2fa133e6ecbca5d5d42f65db937d2493b' checked.log
printf '\n#eval IO.println "unchecked input"\n' >> System.lean
if hence "${rollout[@]}" --check 2>error; then exit 1; fi
grep -q 'proof differs from the requested upgrade' error
hence demo incidents --case ShareBurn --out demo | tee demo.log
grep -q 'ShareBurn with fault.*rejected by Lean' demo.log
echo 'Installed Hence CLI passed.'
