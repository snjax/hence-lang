"""Render the captured local state as concrete Lean data. No reference execution here."""
import json
import re
from pathlib import Path

def read(path):
    return json.loads(Path(path).read_text())

def num(x):
    v = int(x, 0) if isinstance(x, str) else x
    assert 0 <= v < 2**256
    return hex(v)

def byte_string(data):
    assert re.fullmatch('0x([0-9a-fA-F]{2})*', data)
    return json.dumps(data)

def seq(xs):
    return '[' + ', '.join(xs) + ']'

def slots(s):
    return seq(f'({num(k)}, {num(v)})' for k, v in s.items())

def contract(d, code):
    return '⟨' + ', '.join([num(d['address']), code, num(d.get('balance', 0)),
        slots(d['slots']), slots(d.get('afterSlots',d['slots']))]) + '⟩'

def render(d, code, static=False):
    peers = [d['token']] if 'token' in d else d.get('tokens', [])
    logs = [f"({num(e.get('address',d['address']))}, {seq(map(num,e['topics']))}, {byte_string(e['data'])})"
            for e in d.get('logs', [])]
    return '⟨' + ',\n   '.join([contract(d, code), seq(contract(p,byte_string(p['code'])) for p in peers),
        num(d['sender']), num(d.get('value',0)), num(d.get('timestamp',0)),
        byte_string(d['calldata']), str(d.get('success',True)).lower(),
        byte_string(d['returndata']), seq(logs), str(static).lower()]) + '⟩'

lines = ['-- From fixtures.py and local receipts.','import Replay','namespace Replay']
codes = dict(typedCode='dispatch/erc20.runtime', plainCode='dispatch/erc20.empty.runtime', ozCode='erc20/reference.runtime',
    uniCode='dispatch/uniswap.runtime', v1Code='uniswap/original', poolCode='dispatch/curve.runtime', originalPool='curve/baseline.runtime')
for name,path in codes.items():
    lines.append(f'def {name} : String := include_str "../{path}.hex"')
cases = {}
for variant,suffix in [('typed',''),('plain','-empty')]:
    for op,d in zip(['New','Self','Denied'],read(f'erc20/fixture{suffix}.json'),strict=True):
        cases[variant+op] = render(d,variant+'Code')
u = read('uniswap/fixture.json')
for q in u['quotes']:
    cases[q['method']] = render(u | q, 'uniCode', True)
cases['uniSwap'] = render(read('uniswap/swap.json'), 'uniCode')
cases['poolQuote'] = render(read('curve/fixture.json'), 'poolCode', True)
cases['poolSwap'] = render(read('curve/swap.json'), 'poolCode')
for name,body in cases.items():
    lines.append(f'def {name} : Case :=\n  {body}')
lines.append('end Replay')
Path('generated/Cases.lean').write_text('\n'.join(lines)+'\n')
