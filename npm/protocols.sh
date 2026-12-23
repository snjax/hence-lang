#!/usr/bin/env bash
# Called by test.sh after offline installation in an empty working directory.
set -euo pipefail
hist=examples/historical
mkdir incoming
for model in market three-pool; do
    if [[ $model == market ]]; then
        src=$hist
        options=(--engine market --compare)
    else
        src=$hist/three-pool
        options=(--engine three-pool-linked)
    fi
    options+=(--trust native --replay "$hist/$model")
    hence build "$src" "$model" "${options[@]}" --cover | tee "$model-build.log"
    mv "$model" "incoming/$model"
    hence verify "$src" "incoming/$model" "${options[@]}" --cover | tee "$model-verify.log"
    if [[ $model == market ]]; then
        # --requests selects a different journal. All five calls target token A.
        hence verify "$src" "incoming/$model" "${options[@]}" --requests "$hist/Exchange.requests.json" \
            | tee "$model-requests.log"
    fi
    node - "$model" <<'JS'
const assert = require('node:assert/strict');
const fs = require('node:fs');
const {createHash} = require('node:crypto');
const model = process.argv[2];
const result = op => JSON.parse(fs.readFileSync(model+'-'+op+'.log','utf8').trim().split('\n').pop());
const a = result('build'), b = result('verify');
assert.deepEqual(a.replay, b.replay);
assert.deepEqual(a.coverage, b.coverage);
const digest = path => createHash('sha256').update(fs.readFileSync(path)).digest('hex');
const dir = 'incoming/' + model;
const hashes = Object.fromEntries(fs.readdirSync(dir).map(key => [key,digest(dir+'/'+key)]));
const r = b.replay;
function checkPackage(x, cover) {
  assert.equal(x.scope, b.scope);
  assert.deepEqual(x.sha256, hashes);
  assert.equal(x.trust.policy, 'native');
  assert.match(x.trust.sourceProofSHA256,/^[0-9a-f]{64}$/);
  assert.equal(x.trust.sourceProofSHA256, x.replay.certificateSHA256);
  assert.ok(x.trust.additional.length > 0 && x.trust.additional.every(k=>k.provider === 'native_decide'));
  assert.equal(x.trust.additional.some(k=>k.claim.includes('entryCoverage')), cover);
  assert.equal(x.trust.additional.filter(k=>k.claim.includes('Tail.Graph.all')).length, 1);
  assert.equal(x.suffixIndependence.theorem, model === 'market'
    ? 'IR.GatedService.TailIndependent' : 'IR.FixedEntry.TailIndependent');
  assert.ok(x.suffixIndependence.requires.includes('equalFrameGas'));
}
checkPackage(a, true);
checkPackage(b, true);

// Reconstruct successful paths independently from the installed Cancun receipts.
const rows = fs.readFileSync('examples/historical/'+model+'/history.jsonl','utf8').trim().split('\n').map(JSON.parse);
const pools = model === 'market' ? ['poolA', 'poolB'] : ['pool'];
const expected = new Map();
for (const row of rows) {
  if (row.type !== 'CREATE' || !pools.includes(row.role)) continue;
  assert.equal(r.addresses[row.role], row.to);
  expected.set(row.to, {direct:new Set(), nested:new Set()});
}
assert.equal(expected.size, pools.length);
function visit(call, kind) {
  if (call.error !== null || call.keep === false) return;
  const target = expected.get(call.to);
  if (target && call.input === '0x' && call.value > 0) target[kind].add('receive');
  if (target && call.input.length >= 10) target[kind].add(call.input.slice(0,10));
  for (const child of call.children || []) visit(child, 'nested');
}
for (const row of rows) if (row.type === 'CALL') visit(row, 'direct');
const c = b.coverage, total = model === 'market' ? 35 : 38;
assert.ok(c, 'Missing --cover report');
assert.equal(c.settlement.theorem,'ServiceRoots.Checks.Projected.atomic');
assert.equal(c.settlement.failedRequests,'Request.Uncommitted');
assert.deepEqual([c.required,c.covered,c.missing], [total,total,[]]);
assert.deepEqual(c.targets.map(t=>t.address).sort(), [...expected.keys()].sort());
for (const t of c.targets) {
  for (const kind of ['direct','nested']) {
    assert.deepEqual([...t[kind]].sort(), [...expected.get(t.address)[kind]].sort());
  }
}
assert.equal(new Set(c.targets.flatMap(t=>t.direct.concat(t.nested))).size, total);
const counts = [r.transactions,r.nested,r.gasUsed];
if (model === 'market') {
  assert.equal(b.scope, 'Market.ModelDelivery');
  assert.deepEqual(c.inputAudit, {theorem:'Market.Replay.Book.InputAudit', source:'workload',
    participants:'Market.Replay.Book.fromInputs', check:'Market.Replay.Next.checkCovered'});
  assert.deepEqual(counts, [173,190,8162608]);
  assert.equal(r.serviceNetwork.interleaved.universal.prefixes.theorem,'ServiceRoots.Prefixes');
  assert.equal(r.comparison.calls.count, 167);
  assert.ok(!('selected' in r));
  const partial = result('requests');
  checkPackage(partial, false);
  assert.ok(!('coverage' in partial));
  assert.notEqual(partial.replay.certificateSHA256, r.certificateSHA256);
  assert.deepEqual(partial.replay.comparison, r.comparison);
  const selected = partial.replay.selected;
  assert.equal(selected.sha256, digest('examples/historical/Exchange.requests.json'));
  assert.equal(selected.conflictFallback, false);
  assert.deepEqual(selected.execution.map(x=>x.summary.keep),[true,true,false,true,true]);
  assert.deepEqual(selected.execution.map(x=>x.summary.status),Array(4).fill('returned').concat('reverted'));
  assert.deepEqual(selected.execution.slice(0,4).map(x=>BigInt(x.summary.output)),[1n,81n,1n,81n]);
} else {
  assert.equal(b.scope, 'ThreePool.Linked+Lifetime+TotalWithChecks');
  assert.deepEqual(c.inputAudit, {theorem:'JournalReplay.Participants.InputAudit', source:'journalInputs',
    participants:'JournalReplay.Participants.derive', check:'JournalReplay.Participants.inputCheck',
    policy:'decoded'});
  assert.deepEqual(counts, [64,47,6117185]);
  assert.deepEqual(b.lpRate, {numerator:3,denominator:8});
  assert.equal(b.sha256['Public.hence'], digest('examples/historical/three-pool/Public.hence'));
  assert.equal(b.sha256['ThreePool.hence'], digest('examples/historical/three-pool/ThreePool.hence'));
  assert.equal(r.journals.inputs.jointHistory.theorem,'JournalReplay.JointHistory');
  const methods = r.journals.inputs.allMethods;
  assert.equal(methods.theorem, 'JournalReplay.Participants.RowSettles');
  assert.equal(methods.rule, 'ThreePool.allMethods');
  assert.equal(methods.methods, c.required);
  assert.equal(methods.frameGasMinimum, 0);
  assert.equal(methods.guaranteesSuccess, false);
}
console.log('Verified installed package',model,...counts,'entries',c.covered+'/'+c.required,r.certificateSHA256);
JS
done

# A separate scenario uses CREATE from the live factory in place of two
# externally deployed pools. The two setup hits must be nested.
factory=(--engine market-factory --trust native --requests "$hist/Factory.full.json" --cover)
hence build "$hist" factory "${factory[@]}" | tee factory-build.log
mv factory incoming/factory
hence verify "$hist" incoming/factory "${factory[@]}" | tee factory-verify.log
node - <<'JS'
const assert = require('node:assert/strict');
const fs = require('node:fs');
const {createHash} = require('node:crypto');
const result = op => JSON.parse(fs.readFileSync('factory-'+op+'.log','utf8').trim().split('\n').pop());
const b = result('verify');
assert.deepEqual(b, result('build'));
const digest = path => createHash('sha256').update(fs.readFileSync(path)).digest('hex');
const dir = 'incoming/factory';
assert.deepEqual(b.sha256, Object.fromEntries(fs.readdirSync(dir).map(k=>[k,digest(dir+'/'+k)])));
assert.equal(b.trust.policy,'native');
assert.equal(b.trust.sourceProofSHA256,b.sha256['Certificate.lean']);
assert.ok(b.scope.endsWith('+FactoryHistory.Selected+FactoryHistory.Covered'));
const s = b.replay.selected;
assert.equal(s.inputAudit,true);
assert.equal(s.sha256,digest('examples/historical/Factory.full.json'));
assert.equal(s.sha256,b.sha256['requests.json']);
assert.deepEqual([s.deployments,s.registrations,s.requests,s.execution.length],[3,2,166,166]);
const statuses = s.execution.map(r=>r.summary.status);
assert.equal(statuses.filter(k=>k==='returned').length,80);
assert.equal(statuses.filter(k=>k==='reverted').length,86);
const c = b.coverage;
assert.equal(c.settlement.theorem,'ServiceRoots.Checks.Projected.atomic');
assert.equal(c.settlement.failedRequests,'Request.Uncommitted');
assert.deepEqual([c.required,c.covered,c.targets.length,c.missing],[35,35,2,[]]);
for (const pool of c.targets) {
  assert.ok(pool.nested.includes('0x66d38203'));
  assert.ok(!pool.direct.includes('0x66d38203'));
}
console.log('Verified installed factory',s.requests,'requests',c.covered,'entries',b.trust.sourceProofSHA256);
JS
