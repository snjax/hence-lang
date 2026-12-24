# Called by npm/test.sh. The Core engine of the installed archive, through the command alone.
# The solvers and the Python are those of the archive: test.sh has broken all others.
core() { hence "$@" --engine core; }
# The last line is the report or the rejection.
rejects() {
    local reason=$1 code=0; shift
    core "$@" --json > rejected.json || code=$?
    [[ $code == 3 ]] && tail -n 1 rejected.json | grep -q "\"reason\": \"$reason\""
}
mkdir mine
cp examples/auto/ShareLedger.hence mine/Shares.hence
sed 's|^import ".*"|import "Shares.hence"|' examples/core/properties/ShareLedger.hence > mine/Rules.hence

# Works before anything is built, and compiles the engine once.
core explain mine/Shares.hence | tee explain.log
grep -q '^redeem(uint256)' explain.log
core build mine/Shares.hence Shares | tee core-build.log
grep -q '^Verified  Shares' core-build.log
mv Shares "sent package"
core verify mine/Shares.hence "sent package" --json > core-verify.json
node -e '
  const r = JSON.parse(require("fs").readFileSync("core-verify.json", "utf8"));
  if (r.status !== "verified" || r.tactics !== "compiled" || !r.methods.every(m => m.gas > 0)) throw Error("Unexpected report");
'
core prove mine/Rules.hence --package "sent package" | tee core-prove.log
[[ $(grep -c ': proved$' core-prove.log) == 2 ]]
[[ $(grep -c 'holds for every contract that was created with the creation code' core-prove.log) == 2 ]]

# A false property, another source, and a runtime that differs in one byte. Its hash in the hints is
# enough to refuse the last one. untrusted/core_suite.py tests altered bytes with correct hashes.
sed 's/<= issued/< issued/' mine/Rules.hence > mine/Wrong.hence
if core prove mine/Wrong.hence > wrong.log; then exit 1; fi
grep -q 'fails in redeem(uint256), mine/Shares.hence' wrong.log
sed 's/assets/funds/g' mine/Shares.hence > mine/Renamed.hence
rejects source verify mine/Renamed.hence "sent package"
cp -r "sent package" damaged
sed -i 's/..$/00/' damaged/runtime.hex
rejects hints verify mine/Shares.hence damaged

# A contract that relies on the certificate of another one.
feed=examples/core/external/PriceFeed.hence
core build "$feed" Feed > /dev/null
core build examples/core/external/BoundShop.hence Shop --callee "$feed" Feed | tee shop.log
grep -q '^To check before you rely on it' shop.log

# No engine is replaced silently by another one.
if hence verify mine/Shares.hence "sent package" 2>error; then exit 1; fi
grep -q 'Pass --engine core' error
if core build "$feed" Other --trust native 2>error; then exit 1; fi
grep -q 'unrecognized arguments: --trust native' error

# The search for the proof can run without machine code, and it finds the same.
hence verify "$feed" Feed --engine core --tactics interpreted --json > slow.json
hence verify "$feed" Feed --engine core --json > fast.json
grep -q '"tactics": "interpreted"' slow.json
cmp <(sed 's/"tactics": "[a-z]*"//' slow.json) <(sed 's/"tactics": "[a-z]*"//' fast.json)
