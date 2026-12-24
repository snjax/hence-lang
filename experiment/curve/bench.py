"""Local differential run. No remote RPC endpoint and no signing keys are needed."""
import http.client
import json
import socket
import subprocess
import time
from contextlib import contextmanager
from pathlib import Path

def keccak256(payload):
    from vyper.utils import keccak256 as digest
    return digest(payload)


if not __debug__:
    raise RuntimeError('Run without -O to enable the assertions')
HERE = Path(__file__).resolve().parent
T0 = 1700000000
A = 2000
FEE = 4000000
ADMIN_FEE = 5000000000
UNIT = [10**18, 10**6, 10**6]
MAX = 2**256 - 1


def hexword(num):
    return '0x' + (num & MAX).to_bytes(32, 'big').hex()


def words(*args):
    return ''.join(hexword(int(a, 16) if isinstance(a, str) else a)[2:] for a in args)


def data(sig, *args):
    return '0x' + keccak256(sig.encode())[:4].hex() + words(*args)


def token_args(name, symbol, decimals, supply):
    def string(s):
        assert len(s) <= 32
        return words(len(s)) + s.encode().hex().ljust(64, '0')
    return words(128, 192, decimals, supply) + string(name) + string(symbol)


class Node:
    def __init__(self, port):
        self.conn = http.client.HTTPConnection('127.0.0.1', port, timeout=30)
        self.timestamp = T0

    def settled(self):
        """Anvil shows a receipt before it clears the transaction from its pool. If the chain went back in
        between, the clearing would remove the next transaction with the same sender and nonce."""
        stop = time.monotonic() + 10
        while int(self.rpc('txpool_status')['pending'], 16):
            if time.monotonic() > stop:
                raise TimeoutError('a transaction is still waiting to be mined')
            time.sleep(0.001)

    def rpc(self, method, *params, allow_revert=False):
        if method == 'evm_revert':
            self.settled()
        body = json.dumps(dict(jsonrpc='2.0', method=method, params=params, id=1))
        self.conn.request('POST', '/', body, {'Content-Type': 'application/json'})
        result = json.load(self.conn.getresponse())
        if 'error' in result:
            error = result['error']
            if allow_revert and error.get('code') == 3:
                return {'revert': error['data']}
            raise RuntimeError((method, error))
        return result['result']

    def tx(self, to, payload, success=True, seconds=10):
        self.timestamp += seconds
        self.rpc('evm_setNextBlockTimestamp', self.timestamp)
        tx = {'from': self.sender, 'gas': hex(12000000), 'data': payload}
        if to:
            tx['to'] = to
        h = self.rpc('eth_sendTransaction', tx)
        for _ in range(200):
            receipt = self.rpc('eth_getTransactionReceipt', h)
            if receipt:
                assert int(receipt['status'], 16) == int(success), (h, to, payload[:36], receipt)
                return receipt
            time.sleep(0.01)
        raise TimeoutError(h)

    def call(self, to, payload):
        tx = {'from': self.sender, 'to': to, 'gas': hex(12000000), 'data': payload}
        return self.rpc('eth_call', tx, 'latest', allow_revert=True)

    def read(self, to, sig, *args):
        return int(self.call(to, data(sig, *args)), 16)

    def deploy(self, code, args):
        return self.tx(None, code + args)['contractAddress']


@contextmanager
def anvil(*extra_flags):
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0))
        port = s.getsockname()[1]
    proc = subprocess.Popen(['anvil', '--silent', '--host', '127.0.0.1', '--port', str(port),
                             '--hardfork', 'cancun', '--timestamp', str(T0), '--threads', '2', *extra_flags])
    try:
        for _ in range(200):
            assert proc.poll() is None
            try:
                node = Node(port)
                node.sender = node.rpc('eth_accounts')[0]
                break
            except ConnectionRefusedError:
                time.sleep(0.025)
        else:
            raise TimeoutError('anvil startup')
        yield node
        node.conn.close()
    finally:
        proc.terminate()
        proc.wait(timeout=10)


def bytecode(name):
    return (HERE / (name + '.hex')).read_text().strip()


def pool_slots(node, pool):
    # Vyper 0.2.4 uses keccak256(slot) + i for fixed-length storage arrays.
    keys = list(range(17)) + [0xffffff]
    for base in [0, 1]:
        start = int.from_bytes(keccak256(base.to_bytes(32, 'big')), 'big')
        keys.extend(range(start, start+3))
    return {hexword(k): node.rpc('eth_getStorageAt', pool, hex(k), 'latest') for k in keys}


def setup(node, name):
    token = bytecode('token.init')
    coins = [node.deploy(token, token_args(t, t, dec, 10000000))
             for t, dec in [('DAI', 18), ('USDC', 6), ('USDT', 6)]]
    lp = node.deploy(token, token_args('Curve.fi DAI/USDC/USDT', '3Crv', 18, 0))
    prefix = '' if name == 'candidate' else name + '.'
    receipt = node.tx(None, bytecode(prefix + 'init') + words(node.sender, *coins, lp, A, FEE, ADMIN_FEE))
    pool = receipt['contractAddress']
    deployed = node.rpc('eth_getCode', pool, 'latest')
    assert deployed == bytecode(prefix + 'runtime')
    node.tx(lp, data('set_minter(address)', pool))
    for coin in coins:
        node.tx(coin, data('approve(address,uint256)', pool, MAX))
    return pool, coins, lp, int(receipt['gasUsed'], 16)


def fixture(node, pool):
    calldata = data('get_dy(int128,int128,uint256)', 0, 1, 1000 * UNIT[0])
    timestamp = int(node.rpc('eth_getBlockByNumber', 'latest', False)['timestamp'], 16)
    assert timestamp == node.timestamp
    return {'address': pool, 'sender': node.sender, 'slots': pool_slots(node, pool),
            'value': 0, 'balance': int(node.rpc('eth_getBalance', pool, 'latest'), 16),
            'timestamp': timestamp, 'calldata': calldata, 'returndata': node.call(pool, calldata)}


def invariant(xp, amp):
    """Integer StableSwap invariant in normalized units for the benchmark pool."""
    ann = amp * 3
    total = d = sum(xp)
    for _ in range(255):
        prev = p = d
        for x in xp:
            p = p * d // (3 * x)
        d = (ann * total + 3 * p) * d // ((ann - 1) * d + 4 * p)
        if abs(d - prev) <= 1:
            break
    return d


def quote(balances, amp, fee, admin_fee, i, j, dx, *, deduction=lambda delta: 1, round_up=False):
    """Independent unbounded integer model, evaluated only on successful test vectors."""
    scale = [10**18 // u for u in UNIT]
    xp = [x * a for x, a in zip(balances, scale)]
    ann = amp * 3
    d = invariant(xp, amp)
    xp[i] += dx * scale[i]
    s = 0
    c = y = d
    for k, x in enumerate(xp):
        if k != j:
            s += x
            c = c * d // (3 * x)
    c = c * d // (3 * ann)
    b = s + d // ann
    for _ in range(255):
        prev = y
        y = (y * y + c) // (2 * y + b - d)
        if abs(y - prev) <= 1:
            break
    delta = xp[j] - y
    raw = delta - deduction(delta)
    gross = raw // scale[j]

    def charge(amount, rate):
        return -(-amount * rate // 10**10) if round_up else amount * rate // 10**10

    normalized_fee = charge(raw, fee)
    return {'quote': gross - charge(gross, fee),
            'exchange': (raw - normalized_fee) // scale[j],
            'admin': charge(normalized_fee, admin_fee) // scale[j]}


def observe(n, pool, coins, lp):
    return {
        'reserves': [n.read(pool, 'balances(uint256)', i) for i in range(3)],
        'wallet': [n.read(c, 'balanceOf(address)', n.sender) for c in coins],
        'inPool': [n.read(c, 'balanceOf(address)', pool) for c in coins],
        'lpBalance': n.read(lp, 'balanceOf(address)', n.sender),
        'lpSupply': n.read(lp, 'totalSupply()'),
        'roots': [n.rpc('eth_getProof', c, [], 'latest')['storageHash'] for c in [pool, *coins, lp]],
    }


def normalized(frame):
    keys = ('from', 'to', 'input', 'output', 'type', 'value', 'error', 'revertReason')
    return {**{k: frame[k] for k in keys if k in frame},
            'calls': [normalized(x) for x in frame.get('calls', [])]}


def digest(obj):
    import hashlib
    return hashlib.sha256(json.dumps(obj, separators=(',', ':'), sort_keys=True).encode()).hexdigest()


def run(n, name):
    pool, coins, lp, deploy_gas = setup(n, name)
    steps = {}
    swap = {}
    gas = {'deploy': deploy_gas}
    extra = {}
    previous = observe(n, pool, coins, lp)
    reserves = [10**6 * u for u in UNIT]
    dy = 'get_dy(int128,int128,uint256)'
    underlying = 'get_dy_underlying(int128,int128,uint256)'
    exchange = 'exchange(int128,int128,uint256,uint256)'
    add = 'add_liquidity(uint256[3],uint256)'

    def step(label, sig, *args, success=True, seconds=10):
        nonlocal previous
        assert label not in steps
        payload = data(sig, *args)
        receipt = n.tx(pool, payload, success=success, seconds=seconds)
        gas[label] = int(receipt['gasUsed'], 16)
        trace = normalized(n.rpc('debug_traceTransaction', receipt['transactionHash'], {'tracer': 'callTracer'}))
        assert trace['input'] == payload and ('error' not in trace) == success
        logs = [{k: entry[k] for k in ('address', 'topics', 'data')} for entry in receipt['logs']]
        state = observe(n, pool, coins, lp)
        if not success:
            assert not logs and state == previous
        steps[label] = {'signature': sig, 'timestamp': n.timestamp, 'success': success, 'trace': trace,
                        'logs': logs, 'state': state}
        if label == 'exchange_0_1':
            pre = n.rpc('debug_traceTransaction', receipt['transactionHash'], {'tracer': 'prestateTracer'})
            tokens = []
            for coin in coins[:2]:
                slots = pre[coin]['storage']
                after = {k: n.rpc('eth_getStorageAt', coin, k, 'latest') for k in slots}
                tokens.append({'address': coin, 'code': pre[coin]['code'],
                               'slots': slots, 'afterSlots': after})
            # Only two view transactions have elapsed since the quote fixture.
            assert all(sample['slots'][k] == v for k, v in pre[pool]['storage'].items())
            swap.update({**sample, 'timestamp': n.timestamp, 'calldata': payload,
                         'returndata': trace.get('output', '0x'), 'tokens': tokens,
                         'afterSlots': pool_slots(n, pool), 'logs': logs})
        if sig in (dy, underlying, exchange) and success:
            i, j, dx = args[:3]
            model = quote(previous['reserves'], A, FEE, ADMIN_FEE, i, j, dx)
            steps[label]['model'] = model
            if sig == exchange:
                assert previous['wallet'][i] - state['wallet'][i] == dx
                assert state['wallet'][j] - previous['wallet'][j] == model['exchange']
                expected = previous['reserves'][:]
                expected[i] += dx
                expected[j] -= model['exchange'] + model['admin']
                assert state['reserves'] == expected
            else:
                assert trace['output'] == hexword(model['quote']) and state == previous
        previous = state

    def probes(label):
        outputs = {}
        for i in range(3):
            for j in range(3):
                if i == j:
                    continue
                for qty in (1, 7, 999, 1000, 123457, 750000):
                    dx = qty * UNIT[i]
                    expected = quote(previous['reserves'], A, FEE, ADMIN_FEE, i, j, dx)['quote']
                    for sig in (dy, underlying):
                        payload = data(sig, i, j, dx)
                        actual = n.call(pool, payload)
                        assert actual == hexword(expected), (name, i, j, qty, actual, expected)
                        outputs[payload] = actual
        extra[label] = outputs

    step('initial_add', add, *reserves, 0)
    assert previous['reserves'] == reserves and previous['lpSupply'] == 3000000 * 10**18
    sample = fixture(n, pool)
    probes('balanced')
    step('get_dy', dy, 0, 1, 1000 * UNIT[0])
    step('get_dy_underlying', underlying, 0, 1, 1000 * UNIT[0])
    step('exchange_0_1', exchange, 0, 1, 1000 * UNIT[0], 1)
    step('exchange_1_0', exchange, 1, 0, 12500 * UNIT[1], 1)
    step('exchange_2_0', exchange, 2, 0, 75000 * UNIT[2], 1)
    step('get_dy_skewed', dy, 1, 2, 9000 * UNIT[1])
    step('slippage_revert', exchange, 1, 2, 9000 * UNIT[1], MAX, success=False)
    step('same_index_revert', dy, 1, 1, UNIT[1], success=False)
    step('overflow_revert', dy, 0, 1, MAX, success=False)
    step('get_virtual_price', 'get_virtual_price()')
    step('calc_token_amount', 'calc_token_amount(uint256[3],bool)', 1200 * UNIT[0], 0, 0, 1)
    step('add_one', add, 1200 * UNIT[0], 0, 0, 1)
    step('remove_balanced', 'remove_liquidity(uint256,uint256[3])', 1000 * UNIT[0], 0, 0, 0)
    step('remove_imbalance', 'remove_liquidity_imbalance(uint256[3],uint256)', 0, 700 * UNIT[1], 0, MAX)
    step('calc_withdraw_one', 'calc_withdraw_one_coin(uint256,int128)', 2000 * UNIT[0], 2)
    step('remove_one', 'remove_liquidity_one_coin(uint256,int128,uint256)', 2000 * UNIT[0], 2, 1)
    probes('skewed')
    step('withdraw_fees', 'withdraw_admin_fees()')
    step('exchange_1_2', exchange, 1, 2, 2500 * UNIT[1], 1)
    step('donate_fees', 'donate_admin_fees()')
    step('kill', 'kill_me()')
    step('disabled_revert', exchange, 1, 2, 1000 * UNIT[1], 1, success=False)
    step('unkill', 'unkill_me()')
    step('ramp_up', 'ramp_A(uint256,uint256)', 2500, n.timestamp + 172810)
    step('read_ramp', 'A()', seconds=86400)
    assert steps['read_ramp']['trace']['output'] == hexword(2250)
    step('stop_ramp', 'stop_ramp_A()')
    step('queue_fee', 'commit_new_fee(uint256,uint256)', 3000000, 10**9)
    step('cancel_fee', 'revert_new_parameters()')
    step('queue_fee_again', 'commit_new_fee(uint256,uint256)', 3000000, 10**9)
    step('apply_fee', 'apply_new_fee()', seconds=259200)
    other = n.rpc('eth_accounts')[1]
    step('queue_owner', 'commit_transfer_ownership(address)', other)
    step('cancel_owner', 'revert_transfer_ownership()')
    step('queue_owner_again', 'commit_transfer_ownership(address)', other)
    step('apply_owner', 'apply_transfer_ownership()', seconds=259200)
    assert n.read(pool, 'owner()') == int(other, 16)
    # Exercise remaining generated getters at the final state.
    for item in json.loads((HERE / 'abi.json').read_text()):
        if item['type'] != 'function' or item['stateMutability'] != 'view':
            continue
        args = [v['type'] for v in item['inputs']]
        if args in ([], ['uint256']):
            sig = item['name'] + '(' + ','.join(args) + ')'
            for i in range(3 if args else 1):
                payload = data(sig, *([i] if args else []))
                output = n.call(pool, payload)
                assert isinstance(output, str) and len(output) == 66
                extra.setdefault('getters', {})[payload] = output
    return gas, sample, steps, extra, swap


def main():
    build = json.loads((HERE / 'build.json').read_text())
    costs = {}
    observations = None
    for name in build['variants']:
        with anvil() as n:
            gas, sample, steps, extra, swap = run(n, name)
        if observations is None:
            observations = sample, steps, extra, swap
        else:
            assert observations[0] == sample
            for k in steps:
                assert observations[1][k] == steps[k], (name, k)
            assert observations == (sample, steps, extra, swap)
        costs[name] = gas
        print(name, gas['get_dy'], gas['exchange_0_1'], gas['add_one'])
    rows = []
    for key in costs['baseline']:
        row = {'scenario': key, **{name: gas[key] for name, gas in costs.items()}}
        row['saved'] = row['baseline'] - row['candidate']
        row['savingPercent'] = round(100 * row['saved'] / row['baseline'], 3)
        if key != 'deploy':
            row.update(success=steps[key]['success'], logs=len(steps[key]['logs']),
                       output=steps[key]['trace'].get('output', '0x'), observationSha256=digest(steps[key]))
        rows.append(row)
    out = {
        'anvil': subprocess.check_output(['anvil', '--version'], text=True).splitlines()[:2],
        'hardfork': 'cancun', 'unit': 'receipt.gasUsed (including intrinsic, net of refund)',
        'runtimeBytes': {k: v['runtimeBytes'] for k, v in build['variants'].items()},
        'allObservationsEqual': True, 'poolTransactionsPerVariant': len(steps),
        'extraEthCalls': {k: len(v) for k, v in extra.items()}, 'extraSha256': digest(extra),
        'scenarios': rows,
    }
    for path, obj in [('swap.json', swap), ('fixture.json', sample), ('observations.json', steps), ('results.json', out)]:
        (HERE / path).write_text(json.dumps(obj, indent=2) + '\n')


if __name__ == '__main__':
    main()
