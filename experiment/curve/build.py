"""Compile the two original contracts, then lower the complete pool for Cancun."""
import hashlib
import subprocess
import json
from collections import Counter
from pathlib import Path

from vyper import compile_code, compile_lll, opcodes
from vyper.compiler.output import build_abi_output
from vyper.compiler.phases import CompilerData
from vyper.utils import keccak256

if not __debug__:
    raise RuntimeError('Run without -O to enable the assertions')
HERE = Path(__file__).resolve().parent
POOL = 'StableSwap3Pool.vy'
TOKEN = 'CurveTokenV2.vy'
COMMIT = '574f44027d089de0eac765f5a74ea5ae96aba968'
BASE = 'https://raw.githubusercontent.com/curvefi/curve-contract/' + COMMIT + '/'
SOURCES = {
    POOL: ('contracts/pools/3pool/' + POOL, '03e0bf29ae2fe945a3629b8085062da8f9d9d25957e86001dfc3df68c895f9dc'),
    TOKEN: ('contracts/tokens/' + TOKEN, 'b96714e0802d7e324f830bf55a08fcb7d4d7d7a96745e1563fe6402a7ee208ec'),
}
PARAMETERS = {'scale': '1000000000000', 'feeBase': '10000000000', 'iterations': 255}


def write_json(name, obj):
    (HERE / name).write_text(json.dumps(obj, indent=2, ensure_ascii=False) + '\n')


def specialize(source, params):
    """Specialize fixed N=3 without reordering any of the rounded divisions."""
    if params != PARAMETERS:
        raise ValueError('This differential experiment requires the historical parameters')
    scale = int(params['scale'])
    rates = [10**18, 10**18 * scale, 10**18 * scale]
    out = []
    for line in source.splitlines():
        field = line.split(':', 1)[0]
        if field in ('RATES', 'PRECISION_MUL', 'FEE_DENOMINATOR'):
            value = {'RATES': rates, 'PRECISION_MUL': [1, scale, scale], 'FEE_DENOMINATOR': params['feeBase']}[field]
            line = line.split(' = ')[0] + ' = ' + str(value)
        line = line.replace('range(255)', 'range(%s)' % params['iterations'])
        out.append(line)
    code = '\n'.join(out) + '\n'
    for array, precision in [('self.balances', 'LENDING_PRECISION'), ('_balances', 'PRECISION')]:
        start = code.index('    result: uint256[N_COINS] = RATES')
        end = code.index('    return result', start) + len('    return result')
        terms = ['%d * %s[%d] / %s' % (rate, array, i, precision) for i, rate in enumerate(rates)]
        code = code[:start] + '    return [' + ', '.join(terms) + ']' + code[end:]
    start = code.index('    S: uint256 = 0', code.index('def get_D('))
    end = code.index('        # Equality', start)
    code = code[:start] + """    S: uint256 = xp[0] + xp[1] + xp[2]
    if S == 0:
        return 0

    Dprev: uint256 = 0
    D: uint256 = S
    Ann: uint256 = amp * N_COINS
    weighted: uint256 = Ann * S
    factor: uint256 = Ann - 1
    a0: uint256 = xp[0] * N_COINS
    a1: uint256 = xp[1] * N_COINS
    a2: uint256 = xp[2] * N_COINS
    for _i in range(%d):
        D_P: uint256 = D * D / a0
        D_P = D_P * D / a1
        D_P = D_P * D / a2
        Dprev = D
        D = (weighted + D_P * N_COINS) * D / (factor * D + (N_COINS + 1) * D_P)
""" % params['iterations'] + code[end:]
    return code


# Each Vyper checked operation has a local success label and an empty revert.
# Input stack ends in a,b (b on top). All replacements preserve a single result
# on success and branch to the existing empty fallback on error.
FAIL = '_sym_fallback'
RULES = {
    'add': ('DUP2 DUP2 DUP4 ADD LT ISZERO', 'DUP1 DUP3 ADD SWAP1 POP SWAP1 POP',
            'DUP2 ADD DUP1 SWAP2 GT ! JUMPI'),
    'sub': ('DUP1 DUP3 LT ISZERO', 'DUP1 DUP3 SUB SWAP1 POP SWAP1 POP',
            'DUP1 DUP3 LT ! JUMPI SWAP1 SUB'),
    'div': ('DUP1 DUP1', 'DUP3 DIV SWAP1 POP SWAP1 POP',
            'DUP1 ISZERO ! JUMPI SWAP1 DIV'),
    'mul': ('DUP1 DUP3 MUL DUP3 ISZERO DUP3 DUP5 DUP4 DIV EQ OR',
            'DUP1 SWAP1 POP SWAP1 POP SWAP1 POP',
            'DUP1 DUP3 MUL DUP3 ISZERO DUP3 DUP5 DUP4 DIV EQ OR ISZERO ! JUMPI SWAP2 POP POP'),
}


def lower(ops, transient):
    assert ops[-7:] == [FAIL, 'JUMPDEST', 'PUSH1', 0, 'PUSH1', 0, 'REVERT']
    hits = Counter()
    refs = Counter(v for v in ops if compile_lll.is_symbol(v))
    out = []
    rules = [(name, a.split(), b.split(), r.replace('!', FAIL).split())
             for name, (a, b, r) in RULES.items()]
    i = 0
    while i < len(ops):
        for name, before, after, replacement in rules:
            k = i + len(before)
            if ops[i:k] != before or k >= len(ops):
                continue
            label = ops[k]
            if not compile_lll.is_symbol(label) or refs[label] != 2:
                continue
            check = [label, 'JUMPI', 'PUSH1', 0, 'DUP1', 'REVERT', label, 'JUMPDEST']
            end = k + len(check) + len(after)
            if ops[k:end] == check + after:
                hits[name] += 1
                out.extend(replacement)
                i = end
                break
        else:
            if ops[i:i+2] == ['PUSH1', 0]:
                out.append('PUSH0')
                hits['push0'] += 1
                i += 2
            elif transient and ops[i:i+4] == ['PUSH3', 255, 255, 255] and ops[i+4] in ('SLOAD', 'SSTORE'):
                # Slot 0xffffff comes exclusively from the compiler's @nonreentrant('lock').
                # Explicit cleanup at the end of each protected call remains intact.
                op = ops[i+4]
                out.extend(['PUSH0', 0x5c if op == 'SLOAD' else 0x5d])
                hits['tload' if op == 'SLOAD' else 'tstore'] += 1
                i += 5
            else:
                out.append(ops[i])
                i += 1
    assert all(hits[k] > 0 for k in RULES)
    if transient:
        assert (hits['tload'], hits['tstore']) == (5, 10)
    return out, dict(hits)


def assemble(compiler, transient):
    asm = compiler.assembly.copy()
    [runtime_idx] = [i for i, v in enumerate(asm) if isinstance(v, list)]
    assert compiler.global_ctx._nonrentrant_keys == {'lock': 0xffffff}
    asm[runtime_idx], counts = lower(asm[runtime_idx], transient)
    init = compile_lll.assembly_to_evm(asm)[0]
    runtime = compile_lll.assembly_to_evm(asm[runtime_idx])[0]
    assert runtime in init and runtime.endswith(bytes.fromhex('5b5f5ffd'))
    return init, runtime, counts


def abi(compiler):
    return [{k: v for k, v in x.items() if k != 'gas'} for x in build_abi_output(compiler)]


def checked_sites(runtime, counts):
    """Scan opcode boundaries, skipping every PUSH immediate. See Lowering.lean."""
    sites = {'add': '81018091116149c457', 'sub': '8082106149c4579003',
             'mul': '8082028215828483041417156149c457915050', 'div': '80156149c4579004'}
    boundaries = set()
    pc = 0
    while pc < len(runtime):
        boundaries.add(pc)
        op = runtime[pc]
        pc += 1 + (op - 0x5f if 0x60 <= op <= 0x7f else 0)
    assert pc == len(runtime) and 0x49c4 in boundaries
    assert runtime[0x49c4:] == bytes.fromhex('5b5f5ffd')
    offsets = {}
    for name, pattern in sites.items():
        part = bytes.fromhex(pattern)
        offsets[name] = sorted(p for p in boundaries if runtime.startswith(part, p))
        assert len(offsets[name]) == counts[name]
        assert all(p + len(part) in boundaries for p in offsets[name])
    return offsets


def build():
    for name, (_, digest) in SOURCES.items():
        assert hashlib.sha256((HERE / name).read_bytes()).hexdigest() == digest
    source = (HERE / POOL).read_text()
    generated = HERE.parent / 'generated' / 'curve.json'
    params = json.loads(generated.read_text()) if generated.exists() else PARAMETERS
    candidate = specialize(source, params)
    # Vyper's CLI selects Istanbul before generating assembly.
    opcodes.active_evm_version = opcodes.EVM_VERSIONS['istanbul']
    original = CompilerData(source)
    optimized = CompilerData(candidate)
    variants = {
        'baseline': (original.bytecode, original.bytecode_runtime, {}),
        'math': (optimized.bytecode, optimized.bytecode_runtime, {}),
        'stack': assemble(optimized, False),
        'candidate': assemble(optimized, True)
    }
    assert abi(original) == abi(optimized)
    write_json('abi.json', abi(original))
    token = compile_code((HERE / TOKEN).read_text(), ['bytecode'])['bytecode']
    (HERE / 'token.init.hex').write_text(token + '\n')
    meta = {'parameters': params, 'usesGeneratedFile': generated.exists(),
            'compiler': 'vyper 0.2.4+commit.7949850 (istanbul)',
            'sources': {k: {'url': BASE + path, 'sha256': h} for k, (path, h) in SOURCES.items()},
            'tokenInitKeccak': '0x' + keccak256(bytes.fromhex(token[2:])).hex(), 'variants': {}}
    for name, (init, code, counts) in variants.items():
        prefix = '' if name == 'candidate' else name + '.'
        for ext, data in [('init', init), ('runtime', code)]:
            (HERE / (prefix + ext + '.hex')).write_text('0x' + data.hex() + '\n')
        meta['variants'][name] = {
            'initBytes': len(init), 'runtimeBytes': len(code),
            'runtimeKeccak': '0x' + keccak256(code).hex(),
            'initKeccak': '0x' + keccak256(init).hex(), 'rewrites': counts,
        }
    # Verify that baseline code equals the unmodified CLI output for the pinned source.
    cli = subprocess.check_output(['vyper', '--evm-version', 'istanbul', '-f',
                                   'bytecode,bytecode_runtime', POOL], text=True, cwd=HERE)
    assert cli.splitlines() == ['0x' + b.hex() for b in variants['baseline'][:2]]
    meta['byteOffsets'] = checked_sites(*variants['candidate'][1:])
    write_json('build.json', meta)
    print(json.dumps(meta['variants'], indent=2))


if __name__ == '__main__':
    build()
