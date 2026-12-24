# Called by npm/test.sh. Builds and verifies with the Core engine of the installed archive,
# with the Python and the solvers that come with it and without the variable that names them.
unset PYTHONHOME PYTHONPATH HENCE_SOLVER_PYTHON LEAN_PATH LEAN_SRC_PATH
# npm links the command to npm/hence.cjs, next to the digest of the engine.
root="$XDG_CACHE_HOME/hence/$(cat "$(dirname "$(realpath "$(command -v hence)")")/engine.sha256")"
export ELAN_TOOLCHAIN; ELAN_TOOLCHAIN=$(cat "$root/lean-toolchain")
work="$PWD"
core() { "$root/python/bin/python3.12" -E -s -B "$root/scripts/core.py" "$@"; }
# The last line is the report or the rejection.
rejects() {
    local reason=$1 code=0; shift
    core "$@" > rejected.json || code=$?
    [[ $code == 3 ]] && tail -n 1 rejected.json | grep -q "\"reason\": \"$reason\""
}
source="$root/examples/auto/Limits.hence"

# The engine is shipped as source, and nothing starts before it is compiled.
if [[ ! -d "$root/.lake/build/lib/lean/Hence/Core" ]]; then
    if core build "$source" "$work/early" 2>error; then exit 1; fi
    grep -q 'compile the engine first' error
fi
(cd "$root" && lake build Hence.Core.Certify Hence.Core.Spec.Import)

core build "$source" "$work/Limits" | tee core-build.log
mv Limits "sent package"
core verify "$source" "$work/sent package" | tee core-verify.log
for log in core-build.log core-verify.log; do
    tail -n 1 "$log" | grep -q '"status": "verified"'
done
tail -n 1 core-verify.log | grep -q '"tactics": "interpreted"'

# Another source, and a runtime that differs in one byte. Its hash in the hints is enough to refuse it.
# untrusted/core_suite.py tests altered bytes with correct hashes.
sed 's/amount/sum0/g' "$source" > Renamed.hence
rejects source verify "$work/Renamed.hence" "$work/sent package"
cp -r "sent package" damaged
sed -i 's/..$/00/' damaged/runtime.hex
rejects hints verify "$source" "$work/damaged"

# Without the solvers there is no answer instead of a worse one.
if HENCE_SOLVER_PYTHON=/missing core verify "$source" "$work/sent package" > none 2>error; then exit 1; fi
[[ ! -s none ]]
grep -q 'the engine needs Z3 and cvc5' error
