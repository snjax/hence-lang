#!/usr/bin/env bash
# Called by test.sh after offline installation in an empty working directory.
set -euo pipefail
hist=examples/historical
mkdir incoming
for model in market three-pool; do
    if [[ $model == market ]]; then
        src=$hist
        options=(--engine market --compare --requests "$hist/Exchange.requests.json")
    else
        src=$hist/three-pool/ThreePool.hence
        options=(--engine three-pool-linked)
    fi
    options+=(--trust native --replay "$hist/$model")
    hence build "$src" "$model" "${options[@]}" | tee "$model-build.log"
    mv "$model" "incoming/$model"
    hence verify "$src" "incoming/$model" "${options[@]}" | tee "$model-verify.log"
    node - "$model" <<'JS'
const assert = require('node:assert/strict');
const fs = require('node:fs');
const {createHash} = require('node:crypto');
const model = process.argv[2];
const result = op => JSON.parse(fs.readFileSync(model+'-'+op+'.log','utf8').trim().split('\n').pop());
const a = result('build'), b = result('verify');
assert.deepEqual(a.sha256, b.sha256);
assert.deepEqual(a.replay, b.replay);
const digest = path => createHash('sha256').update(fs.readFileSync(path)).digest('hex');
const dir = 'incoming/' + model;
const hashes = Object.fromEntries(fs.readdirSync(dir).map(key => [key,digest(dir+'/'+key)]));
assert.deepEqual(b.sha256, hashes);
const r = b.replay;
for (const x of [a,b]) {
  assert.equal(x.trust.policy, 'native');
  assert.match(x.trust.sourceProofSHA256,/^[0-9a-f]{64}$/);
  assert.equal(x.trust.sourceProofSHA256, r.certificateSHA256);
  assert.ok(x.trust.additional.length > 0 && x.trust.additional.every(k=>k.provider === 'native_decide'));
}
const counts = [r.transactions,r.nested,r.gasUsed];
if (model === 'market') {
  assert.equal(b.scope, 'Market.ModelDelivery');
  assert.deepEqual(counts, [173,190,8162608]);
  assert.equal(r.serviceNetwork.interleaved.universal.prefixes.theorem,'ServiceRoots.Prefixes');
  assert.equal(r.comparison.calls.count, 167);
  assert.equal(r.selected.sha256, digest('examples/historical/Exchange.requests.json'));
  assert.equal(r.selected.conflictFallback, false);
  assert.deepEqual(r.selected.execution.map(x=>x.summary.keep),[true,true,false,true,true]);
  assert.deepEqual(r.selected.execution.map(x=>x.summary.status),Array(4).fill('returned').concat('reverted'));
  assert.deepEqual(r.selected.execution.slice(0,4).map(x=>BigInt(x.summary.output)),[1n,81n,1n,81n]);
} else {
  assert.equal(b.scope, 'ThreePool.Linked+Lifetime+TotalWithChecks');
  assert.deepEqual(counts, [64,47,6117185]);
  assert.deepEqual(b.lpRate, {numerator:3,denominator:8});
  assert.equal(b.sha256['ThreePool.hence'], digest('examples/historical/three-pool/ThreePool.hence'));
  assert.equal(r.journals.inputs.jointHistory.theorem,'JournalReplay.JointHistory');
}
console.log('Verified installed package',model,...counts,r.certificateSHA256);
JS
done
