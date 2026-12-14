"""Read measured gas from receipts, verify file sizes and write the comparison."""
import hashlib
import json
from pathlib import Path

def read(path):
    return json.loads(Path(path).read_text())

def bytecode(path, size, digest=None):
    code = bytes.fromhex(Path(path + '.hex').read_text().strip().removeprefix('0x'))
    assert len(code) == size, path
    sha = hashlib.sha256(code).hexdigest()
    if digest:
        assert sha == digest, path
    return dict(bytes=size, sha256=sha)

def comparison(label, original, candidate):
    return dict(measure=label, baseline=original, candidate=candidate,
                savedPercent=round(100*(original-candidate)/original, 3))

erc, uni, pool = (read(d+'/results.json') for d in ('erc20','uniswap','curve'))
matrix = read('uniswap/matrix.json')
variants = read('curve/build.json')['variants']
report = {}
for name, base, opt, keys in [
        ('ERC-20','erc20/reference.runtime','erc20/runtime',['reference','typed']),
        ('Uniswap V1','uniswap/original','uniswap/runtime',['original','candidate']),
        ('Curve 3pool','curve/baseline.runtime','curve/runtime',['baseline','candidate'])]:
    receipts = []
    hashes = {}
    for key, path in zip(keys, (base,opt)):
        if name == 'ERC-20':
            contract = erc['contracts'][key]
            deploy = erc['totals'][key]['deploy']
            txs = [s['gas'][key] for s in erc['steps'] if s['success'] and s['gas'].get(key) is not None]
            assert sum(txs) == erc['totals'][key]['successful']
            choice = next(s for s in erc['steps'] if s['label']=='transfer.new')['gas'][key]
            op = 'transfer.new'
            init = path.replace('runtime','creation')
        elif name == 'Uniswap V1':
            contract = uni[key]
            deploy = contract['deploy_gas']
            txs = [gas[key] for gas in uni['gas'].values()]
            assert sum(txs) == contract['gas_sum']
            choice = uni['gas']['ethToTokenSwapInput'][key]
            op = 'ethToTokenSwapInput'
            init = 'uniswap/upstream/exchange' if key == 'original' else 'uniswap/creation'
        else:
            contract = {'creation': {'bytes': variants[key]['initBytes']},
                        'runtime': {'bytes': pool['runtimeBytes'][key]}}
            deploy = pool['scenarios'][0][key]
            txs = [s[key] for s in pool['scenarios'] if s.get('success')]
            choice = next(s[key] for s in pool['scenarios'] if s['scenario']=='exchange_0_1')
            op = 'exchange_0_1'
            init = path.replace('runtime','init')
        runtime = bytecode(path, contract['runtime']['bytes'],contract['runtime'].get('sha256'))
        creation = contract['creation']
        if init == 'uniswap/upstream/exchange':
            raw = bytes.fromhex(Path(init+'.txt').read_text().strip().removeprefix('0x'))
            assert len(raw) == creation['bytes'] and hashlib.sha256(raw).hexdigest()==creation['sha256']
        else:
            creation = bytecode(init,creation['bytes'],creation.get('sha256'))
        hashes[key] = {'creation':creation,'runtime':runtime}
        receipts.append({'runtime_bytes':runtime['bytes'],'creation_bytes':creation['bytes'],
                         'deploy_gas':deploy,op:choice,f'{len(txs)}_successful':sum(txs)})
    assert receipts[0].keys() == receipts[1].keys()
    rows = [comparison(k,v,receipts[1][k]) for k,v in receipts[0].items()]
    if name == 'ERC-20':
        rows.append(comparison('5_ordinary',*(erc['totals'][k]['ordinary'] for k in keys)))
    if name == 'Uniswap V1':
        rows.append(comparison('228_additional',*(matrix['sums'][k] for k in keys)))
    report[name] = dict(files=hashes, results=rows)
    print(name, 'previous', ' '.join(f"{v['measure']}={v['savedPercent']}%" for v in rows))
Path('summary.json').write_text(json.dumps(report,indent=2)+'\n')

# Preserve the original report. Cross-check the two earlier variants against
# the receipts from the new three-way run before reporting any improvement.
current = {}
for name, tag in zip(report, ('erc20','uniswap','curve'), strict=True):
    case = read(f'dispatch/{tag}.gas.json')
    data = case['variants']
    base, prev, new = [data[k] for k in ('original','previous','checked')]
    rows = report[name]['results']
    assert case['receipts'] == len(case['calls'])
    assert case['successes'] == sum(s['success'] for s in case['calls'].values())
    for k,v in data.items():
        assert v['totalGas'] == sum(s[k] for s in case['calls'].values())
        assert v['successfulGas'] == sum(s[k] for s in case['calls'].values() if s['success'])
    for key,old,source in zip(('baseline','candidate'),(base,prev),report[name]['files'].values(),strict=True):
        assert all(old[k]==source[k] for k in ('runtime','creation'))
        assert old['deploy']==rows[2][key] and old['successfulGas']==rows[4][key]
        assert case['calls'][rows[3]['measure']]['original' if key=='baseline' else 'previous']==rows[3][key]
    for k in ('runtime','creation'):
        bytecode(f'dispatch/{tag}.{k}',new[k]['bytes'],new[k]['sha256'])
    metrics = [('runtime_bytes',base['runtime']['bytes'],new['runtime']['bytes']),
               ('creation_bytes',base['creation']['bytes'],new['creation']['bytes']),
               ('deploy_gas',base['deploy'],new['deploy']),
               (f"{case['successes']}_successful",base['successfulGas'],new['successfulGas'])]
    current[name] = dict(variants=data,results=[comparison(*r) for r in metrics],
                         deltaFromPrevious=dict(runtimeBytes=new['runtime']['bytes']-prev['runtime']['bytes'],
                                                successfulGas=new['successfulGas']-prev['successfulGas']))
    print(name,'checked entry',current[name]['results'][-1])
Path('dispatch/summary.json').write_text(json.dumps(current,indent=2)+'\n')
