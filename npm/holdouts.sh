#!/usr/bin/env bash
# Opt-in regression for the installed CLI. The checkout supplies only the
# frozen inputs and the independent Cancun transaction checks.
set -euo pipefail
if (( $# > 1 )); then
    echo "usage: bash npm/holdouts.sh [archive.tgz]" >&2
    exit 2
fi
checkout=$(cd "$(dirname "$0")/.." && pwd)
version=$(node -p "require(process.argv[1]).version" "$checkout/package.json")
archive=$(realpath "${1:-$checkout/dist/hence-lang-cli-$version.tgz}")
[[ -f "$archive" ]] || { echo "Missing archive $archive" >&2; exit 1; }
tmp=$(realpath "$(mktemp -d)")
trap 'rm -rf "$tmp"' EXIT
runner="$checkout/scripts/test_auto_holdouts.py"
python3 -B "$runner" --parse-only > "$tmp/fixtures.json"
if [[ ! -x "$checkout/.work/bench/anvil" ]]; then
    echo "Install the pinned Anvil with python3 bench/toolchain.py --only anvil" >&2
    exit 1
fi
python3 -B "$checkout/bench/toolchain.py" --only anvil

export XDG_CACHE_HOME="$checkout/.work/npm-cli/cache"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
mkdir -p "$tmp/project/incoming"
cd "$tmp/project"
npm install --prefix "$tmp/global" --cache "$tmp/npm-cache" --global --offline --ignore-scripts "$archive"
hence="$tmp/global/bin/hence"
[[ $("$hence" --version) == "hence $version" ]]

check_qualification() {
    python3 -B - "$1" "$2" "$tmp/fixtures.json" <<'PY'
from hashlib import sha256
import json
from pathlib import Path
import sys

suite, name, fixtures = sys.argv[1:]
expected = json.loads(Path(fixtures).read_bytes())
pkg = Path("incoming") / name

def conformance(stage):
    lines = Path(f"{name}.{stage}.log").read_text().splitlines()
    rows = [line.removeprefix("Conformance  ") for line in lines if line.startswith("Conformance  ")]
    assert len(rows) == 1, f"{name} {stage} expected one Conformance report"
    return json.loads(rows[0])

report = conformance("build")
assert report == conformance("verify"), f"{name} qualification changed after relocation"
assert report["schema"] == "hence.auto.conformance.v1" and report["fork"] == "Cancun"
assert report["sourceSha256"] == expected["fixtures"][suite][name + ".hence"], f"{name} source mismatch"
assert report["trust"] == {k: {"policy": "kernel"} for k in ("delivery", "gas", "paths")}
for key, file in (("manifest", "manifest.json"), ("source", "source.hence"), ("abi", "abi.json"),
                  ("creation", "creation.hex"), ("runtime", "runtime.hex")):
    data = (pkg / file).read_bytes()
    if file.endswith(".hex"):
        data = bytes.fromhex(data.decode().removeprefix("0x"))
    assert report[key + "Sha256"] == sha256(data).hexdigest(), (name, file)
methods = {m["name"] for m in json.loads((pkg / "abi.json").read_bytes()) if m["type"] == "function"}
checks = report["obligations"]
for key in ("binding", "history", "dispatch", "rollbackAndNoCalls", "reachableEntries"):
    assert checks[key]["status"] == "proved", (name, key)
for key in ("creationBudget", "fundedOutcome"):
    assert checks[key]["status"] == "conditional", (name, key)
steps = checks["reachableEntries"]["steps"]
assert len(methods) == expected["cases"][name]["methods"]
fees = checks["fundedOutcome"]["methods"]
assert methods == steps.keys() == fees.keys(), f"{name} gas or entry coverage differs from ABI"
assert min(steps.values()) > 0, f"{name} empty witness path"
assert min(fees.values()) > 0 and checks["creationBudget"]["base"] > 0, f"{name} invalid gas budget"
PY
}

run_holdout() {
    local suite=$1 name=$2
    shift 2
    local src="$name.hence" pkg="incoming/$name"
    cp "$checkout/tests/auto/$suite/$src" "$src"
    "$hence" explain "$src" --engine auto | tee "$name.explain.log"
    grep -Fxq "Contract  $name" "$name.explain.log"
    "$hence" prove "$src" "$@" --out "$name.lean"
    test -s "$name.lean"
    "$hence" build "$src" "$name" --engine auto --qualify | tee "$name.build.log"
    mv "$name" "$pkg"
    "$hence" verify "$src" "$pkg" --engine auto --qualify | tee "$name.verify.log"
    check_qualification "$suite" "$name"
    "$hence" prove "$src" "$@" --out "$name.lean" --check --package "$pkg" | tee "$name.link.log"
    if ! grep -Fq 'Verified existing property proof with strict replay.' "$name.link.log" ||
       ! grep -Fq 'each World receipt' "$name.link.log"; then
        echo "Missing strict property replay or package link for $name" >&2
        exit 1
    fi
}

run_holdout holdout-1 StagedVault --nondecreasing-ratio backing supply
run_holdout holdout-1 ReserveCredit --constant 'cash + loans'
run_holdout holdout-2 ExitVault --nondecreasing-ratio backing shares
run_holdout holdout-2 RevolvingMarket --constant 'idle + standby + principal'
python3 -B "$runner" --packages incoming
