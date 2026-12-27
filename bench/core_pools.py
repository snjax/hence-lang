"""Run a market and a 3pool in the same world with different images, and compare the results.

A history is a list of transactions with a tag. All images must give the same status, output,
events, ether transfers and state for each of them. The contracts around the image are those of
core/World.sol. For an image with proved bounds, the gas that each of its frames uses itself is
measured from the trace of the instructions, without the gas of the contracts it calls and before
refunds, and must not exceed the bound.
"""
import hashlib
import json

from core_local import matches
from core_suite import Failure, need
from run import MAX, intrinsic, isolated, toolchain

FOLDER = toolchain.HERE / "core"
START = 2_000_000_000
LATER = START + 10**9
ETH = 10**18
ZERO = "0x" + 40 * "0"
CALLS = {"CALL", "STATICCALL", "DELEGATECALL", "CREATE", "CREATE2"}


def words(*args):
    return "".join(f"{(int(a, 16) if isinstance(a, str) else int(a)) % 2**256:064x}" for a in args)


def world():
    """Creation code of every contract in World.sol."""
    settings = {"evmVersion": "cancun", "optimizer": {"enabled": True, "runs": 200},
                "metadata": {"appendCBOR": False, "bytecodeHash": "none"},
                "outputSelection": {"*": {"*": ["evm.bytecode.object", "evm.deployedBytecode.object", "evm.methodIdentifiers"]}}}
    return {name: toolchain.compile_json("solc", "World", settings, FOLDER, contract=name)[0] for name in ("Token", "Markets")}


def references(name):
    """Every distinct image that the compilers make of the hand-written sources, with its labels."""
    images = {}
    for folder in (FOLDER, *sorted(x.parent for x in FOLDER.glob(f"variants/*/{name}.sol"))):
        for label, (init, _, ids) in toolchain.builds(name, folder):
            images.setdefault(bytes.fromhex(init), ([], ids))[0].append(label if folder == FOLDER else f"{label}/{folder.name}")
    ids = [ids for _, ids in images.values()]
    need(all(x == ids[0] for x in ids), "the references have different methods")
    return [(init, labels) for init, (labels, _) in images.items()], ids[0]


def own_gas(steps, tree):
    """(address, input, gas) of each frame, without the gas that the frames below it use."""
    out = []
    position = 0

    def frame(node):
        nonlocal position
        depth, first, inner = steps[position]["depth"], steps[position]["gas"], 0
        index = len(out)
        out.append(None)
        children = iter(node.get("calls", []))
        while True:
            step = steps[position]
            position += 1
            entered = position < len(steps) and steps[position]["depth"] > depth
            if step["op"] in CALLS:
                child = next(children)
                if entered:
                    inner += frame(child)
            else:
                need(not entered, "a frame starts without a call")
            if position == len(steps) or steps[position]["depth"] < depth:
                break
        used = first - step["gas"] + step["gasCost"]
        if node.get("type", "").startswith("CREATE") and "error" not in node:
            # The frame of a creation also pays for its code, after its last instruction.
            used += 200 * (len(node.get("output", "0x")) // 2 - 1)
        out[index] = node["to"].lower(), node["input"], used - inner
        return used

    total = frame(tree)
    need(position == len(steps), "the trace has steps outside of the call")
    return total, out


class Trial:
    """One image in a fresh world."""

    def __init__(self, rpc, creation, runtime=None, bounds=None):
        self.rpc, self.creation, self.runtime, self.bounds = rpc, creation, runtime, bounds
        self.users = [x.lower() for x in rpc.call("eth_accounts")[:3]]
        self.time, self.watched = START, []
        self.rows, self.gas, self.used, self.names = [], {}, {}, {}

    def selector(self, signature):
        if signature not in self.names:
            self.names[signature] = self.rpc.keccak(signature.encode())[2:10]
        return self.names[signature]

    def data(self, signature, *args):
        flat = [x for a in args for x in (a if isinstance(a, (list, tuple)) else [a])]
        return "0x" + self.selector(signature) + words(*flat) if signature else "0x"

    def send(self, to, data, value=0, sender=0, seconds=1):
        self.time += seconds
        self.rpc.call("evm_setNextBlockTimestamp", self.time)
        tx = {"from": self.users[sender], "data": data, "value": hex(value), "gas": hex(12_000_000)}
        receipt = self.rpc.send(dict(tx, to=to) if to else tx)
        need(int(self.rpc.call("eth_getBlockByHash", receipt["blockHash"], False)["timestamp"], 16) == self.time,
             "a block has another time")
        return receipt

    def create(self, code):
        receipt = self.send(None, "0x" + code)
        need(receipt["status"] == "0x1", "a deployment reverts")
        return receipt["contractAddress"].lower(), receipt

    def image(self, *args):
        """The creation code with the arguments of the constructor."""
        return self.creation + bytes.fromhex(words(*args))

    def deploy(self, *args):
        """Price of the image as a contract of its own."""
        data = self.image(*args).hex()
        address, receipt = self.create(data)
        need(self.runtime is None or matches(self.rpc.call("eth_getCode", address, "latest"), self.runtime),
             "the deployment leaves other code than the package states")
        gas = int(receipt["gasUsed"], 16)
        self.gas["deployment"] = gas
        raw = bytes.fromhex(data)
        self.used["constructor"] = gas - intrinsic(raw) - 32_000 - 2 * ((len(raw) + 31) // 32)
        return address

    def read(self, to, signature, *args):
        return self.rpc.query({"from": self.users[0], "to": to, "data": self.data(signature, *args), "gas": hex(12_000_000)})

    def prepare(self, to, signature, *args, **how):
        need(self.send(to, self.data(signature, *args), **how)["status"] == "0x1", f"{signature} reverts in the preparation")

    def act(self, tag, to, signature, *args, ok=True, **how):
        data = self.data(signature, *args)
        receipt = self.send(to, data, **how)
        trace = self.rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        need((receipt["status"] == "0x1") == ok, f"{tag} {'reverts' if ok else 'succeeds'}: {trace.get('output')}")
        used = int(receipt["gasUsed"], 16)
        if self.bounds is not None:
            steps = self.rpc.call("debug_traceTransaction", receipt["transactionHash"],
                                  {"disableMemory": True, "disableStack": True, "disableStorage": True})["structLogs"]
            total, frames = own_gas(steps, trace)
            need(total + intrinsic(bytes.fromhex(data[2:])) >= used, f"{tag} uses more gas than its trace")
            names = {self.selector(name): name for name in self.bounds if name != "constructor"}
            for address, given, gas in frames:
                if address in self.images and (len(given) == 2 or given[2:10] in names):
                    name = names[given[2:10]] if len(given) > 2 else "receive()"
                    self.used[name] = max(self.used.get(name, 0), gas)

        def moved(node):
            own = [(node["from"], node["to"], node["value"])] if int(node.get("value", "0x0"), 16) else []
            return own + [x for child in node.get("calls", []) for x in moved(child)]

        logs = [(x["address"], x["topics"], x["data"]) for x in receipt["logs"]]
        state = [self.rpc.query(tx) for tx in self.watched]
        ether = [self.rpc.call("eth_getBalance", x, "latest") for x in self.images]
        request = (self.time, self.users[how.get("sender", 0)], to, data, how.get("value", 0))
        self.rows.append((tag, ok, trace.get("output", "0x"), logs, moved(trace) if ok else [], state, ether, request))
        need(tag not in self.gas, f"{tag} appears twice")
        self.gas[tag] = used
        return trace.get("output", "0x")

    def history_digest(self):
        """Fingerprint the requests and observations, leaving the measured gas out."""
        text = json.dumps([self.watched, self.rows], sort_keys=True, separators=(",", ":"))
        return hashlib.sha256(text.encode()).hexdigest()

    def ready(self, market, factory, token):
        """Hook for images that do not take their token in the constructor, see bench/core_gas.py."""

    def watch(self, to, signature, *args):
        self.watched.append({"from": self.users[0], "to": to, "data": self.data(signature, *args), "gas": hex(12_000_000)})


def exchange(trial, code):
    """The history of experiment/uniswap/bench.py: each method of Uniswap V1 once, and the usual refusals."""
    t, d = trial, LATER
    alice, bob, carol = t.users
    t.deploy("0x" + 38 * "0" + "77")
    tokens = [t.create(code["Token"] + words(10**28))[0] for _ in range(2)]
    factory, _ = t.create(code["Markets"])
    markets = []
    for token in tokens:
        image = t.image(token)
        padded = image.hex() + "00" * (-len(image) % 32)
        t.selector("create(address,bytes)")
        receipt = t.send(factory, "0x" + t.selector("create(address,bytes)") + words(token, 64, len(image)) + padded)
        need(receipt["status"] == "0x1", "the factory cannot create a market")
        markets.append("0x" + t.read(factory, "getExchange(address)", token)[1][-40:])
        t.ready(markets[-1], factory, token)
        t.prepare(token, "approve(address,uint256)", markets[-1], MAX)
    t.images = markets
    a, b = markets
    for token, market in zip(tokens, markets):
        for who in (alice, bob, carol, a, b):
            t.watch(token, "balanceOf(address)", who)
            t.watch(market, "balanceOf(address)", who)
        t.watch(market, "allowance(address,address)", alice, bob)
        for name in ("tokenAddress", "factoryAddress", "name", "symbol", "decimals", "totalSupply"):
            t.watch(market, name + "()")

    def quotes(tag):
        x = int(t.rpc.call("eth_getBalance", a, "latest"), 16)
        y = int(t.read(tokens[0], "balanceOf(address)", a)[1], 16)
        for n in (1, 997, 10**9, ETH):
            for given, x1, y1, name in ((True, x, y, "getEthToTokenInputPrice"), (False, x, y, "getEthToTokenOutputPrice"),
                                        (True, y, x, "getTokenToEthInputPrice"), (False, y, x, "getTokenToEthOutputPrice")):
                expected = (997 * n * y1 // (1000 * x1 + 997 * n) if given else -(-1000 * x1 * n // (997 * (y1 - n))))
                answer = t.read(a, name + "(uint256)", n)
                need(answer == (True, "0x" + words(expected)), f"{tag}: {name}({n}) is {answer} instead of {expected}")

    add, u = "addLiquidity(uint256,uint256,uint256)", "uint256"
    t.act("first deposit", a, add, 0, 10**5 * ETH, d, value=100 * ETH)
    t.prepare(b, add, 0, 3 * 10**5 * ETH, d, value=200 * ETH)
    quotes("after the first deposit")
    t.act("add liquidity", a, add, 1, 10**5 * ETH, d, value=ETH)
    t.act("remove liquidity", a, "removeLiquidity(uint256,uint256,uint256,uint256)", ETH // 2, 1, 1, d)
    t.act("transfer shares", a, "transfer(address,uint256)", bob, ETH)
    t.act("approve shares", a, "approve(address,uint256)", bob, 2 * ETH)
    t.act("transfer approved shares", a, "transferFrom(address,address,uint256)", alice, carol, ETH, sender=1)
    t.act("send ether", a, None, value=ETH // 100)
    for name in ("getEthToTokenInputPrice", "getEthToTokenOutputPrice", "getTokenToEthInputPrice", "getTokenToEthOutputPrice"):
        t.act(name, a, name + "(uint256)", ETH)
    for mode in ("Swap", "Transfer"):
        to, kind = ((carol,), ",address") if mode == "Transfer" else ((), "")
        for given in (True, False):
            side = "Input" if given else "Output"
            name = f"ethToToken{mode}{side}"
            t.act(name, a, f"{name}({u},{u}{kind})", 1 if given else 9 * ETH, d, *to, value=ETH // 10)
            name = f"tokenToEth{mode}{side}"
            t.act(name, a, f"{name}({u},{u},{u}{kind})", *((40 * ETH, 1) if given else (ETH // 100, 1000 * ETH)), d, *to)
            for route, last in (("Token", tokens[1]), ("Exchange", b)):
                name = f"tokenTo{route}{mode}{side}"
                t.act(name, a, f"{name}({u},{u},{u},{u}{kind},address)", 20 * ETH,
                      *((1, 1) if given else (1000 * ETH, ETH)), d, *to, last)
    quotes("after the trades")
    swap, route = "ethToTokenSwapInput(uint256,uint256)", f"({u},{u},{u},{u},address)"
    for tag, name, args, value in (
            ("expired", add, (1, 10**5 * ETH, 1), ETH), ("too many tokens", add, (1, 1, d), ETH),
            ("too few shares", "removeLiquidity(uint256,uint256,uint256,uint256)", (1000 * ETH, 1, 1, d), 0),
            ("slippage", swap, (MAX, d), ETH), ("nothing paid", swap, (1, d), 0),
            ("zero recipient", "ethToTokenTransferInput(uint256,uint256,address)", (1, d, ZERO), ETH),
            ("more ether than there is", "tokenToEthSwapOutput(uint256,uint256,uint256)", (200 * ETH, MAX, d), 0),
            ("more tokens than there are", "tokenToEthSwapInput(uint256,uint256,uint256)", (MAX, 1, d), 0),
            ("no market", "tokenToTokenSwapInput" + route, (ETH, 1, 1, d, ZERO), 0),
            ("route to itself", "tokenToExchangeSwapInput" + route, (ETH, 1, 1, d, a), 0),
            ("shares not owned", "transfer(address,uint256)", (bob, MAX), 0),
            ("shares not approved", "transferFrom(address,address,uint256)", (alice, carol, ETH), 0),
            ("ether to a view", "totalSupply()", (), 1), ("unknown method", "setup(address)", (tokens[0],), 0)):
        t.act(tag, a, name, *args, value=value, ok=False)


def least(accepts, hi):
    """The smallest number that a monotone condition accepts."""
    while not accepts(hi):
        hi *= 2
    lo = -1
    while hi - lo > 1:
        m = (lo + hi) // 2
        lo, hi = (lo, m) if accepts(m) else (m, hi)
    return hi


def bought(reserves, A, fee, i, j, dx):
    """get_dy as the specification states it, in unbounded integers."""
    unit = 1, 10**12, 10**12
    x = [r * u for r, u in zip(reserves, unit)]

    def below(d, x):
        q = 27 * x[0] * x[1] * x[2]
        return d**4 + 3 * A * d * q <= (3 * A * sum(x) + d) * q

    def above(d):
        q = 27 * x[0] * x[1] * x[2]
        return d**4 + 3 * A * d * q >= (3 * A * sum(x) + d) * q

    d = least(above, sum(x))
    x[i] += dx * unit[i]
    y = least(lambda y: below(d, [y if k == j else v for k, v in enumerate(x)]), x[j])
    gross = max(x[j] - y, 0)
    return (gross - gross * fee // 10**10) // unit[j]


GET, SWAP = "get_dy(int128,int128,uint256)", "exchange(int128,int128,uint256,uint256)"
ADD, ONE_COIN = "add_liquidity(uint256[3],uint256)", "remove_liquidity_one_coin(uint256,int128,uint256)"


def opened(t, code):
    """A new pool, the units of its coins, and a check of its quotes against exact integers."""
    one = 10**18, 10**6, 10**6
    A, fee, share = 2000, 4 * 10**6, 5 * 10**9
    alice = t.users[0]
    tokens = [t.create(code["Token"] + words(10**7 * u))[0] for u in one]
    shares, _ = t.create(code["Token"] + words(0))
    a = t.deploy(alice, *tokens, shares, A, fee, share)
    t.images = [a]
    t.prepare(shares, "set_minter(address)", a)
    for token in tokens:
        t.prepare(token, "approve(address,uint256)", a, MAX)
    for asset in (*tokens, shares):
        for who in (alice, a):
            t.watch(asset, "balanceOf(address)", who)
    t.watch(shares, "totalSupply()")
    for k in range(3):
        for name in ("coins", "balances", "admin_balances"):
            t.watch(a, name + "(uint256)", k)
    for name in ("A", "initial_A", "future_A", "initial_A_time", "future_A_time", "fee", "admin_fee", "owner", "future_fee",
                 "future_admin_fee", "future_owner", "admin_actions_deadline", "transfer_ownership_deadline"):
        t.watch(a, name + "()")

    def quotes(tag):
        reserves = [int(t.read(a, "balances(uint256)", k)[1], 16) for k in range(3)]
        for i in range(3):
            for j in range(3):
                for n in (1, 7 * one[i], 123_457 * one[i], 750_000 * one[i]) if i != j else ():
                    expected, answer = bought(reserves, A, fee, i, j, n), t.read(a, GET, i, j, n)
                    need(answer == (True, "0x" + words(expected)), f"{tag}: {GET} of {i}, {j}, {n} is {answer} instead of {expected}")

    return a, one, quotes


def pool(trial, code):
    """The history of experiment/curve/bench.py without get_dy_underlying, which the specification leaves out."""
    t = trial
    bob = t.users[1]
    a, one, quotes = opened(t, code)
    get, swap, add, one_coin = GET, SWAP, ADD, ONE_COIN
    t.act("first deposit", a, add, [10**6 * u for u in one], 0)
    quotes("balanced")
    t.act("get_dy", a, get, 0, 1, 1000 * one[0])
    t.act("exchange 0 to 1", a, swap, 0, 1, 1000 * one[0], 1)
    t.act("exchange 1 to 0", a, swap, 1, 0, 12_500 * one[1], 1)
    t.act("exchange 2 to 0", a, swap, 2, 0, 75_000 * one[2], 1)
    t.act("get_dy after trades", a, get, 1, 2, 9000 * one[1])
    t.act("slippage", a, swap, 1, 2, 9000 * one[1], MAX, ok=False)
    t.act("the same coin twice", a, get, 1, 1, one[1], ok=False)
    t.act("more than the cap", a, get, 0, 1, MAX, ok=False)
    t.act("no such coin", a, get, 0, 3, one[0], ok=False)
    t.act("get_virtual_price", a, "get_virtual_price()")
    t.act("calc_token_amount", a, "calc_token_amount(uint256[3],bool)", [1200 * one[0], 0, 0], 1)
    t.act("add one coin", a, add, [1200 * one[0], 0, 0], 1)
    t.act("add too little", a, add, [1200 * one[0], 0, 0], MAX, ok=False)
    t.act("remove_liquidity", a, "remove_liquidity(uint256,uint256[3])", 1000 * one[0], [0, 0, 0])
    t.act("remove_liquidity_imbalance", a, "remove_liquidity_imbalance(uint256[3],uint256)", [0, 700 * one[1], 0], MAX)
    t.act("calc_withdraw_one_coin", a, "calc_withdraw_one_coin(uint256,int128)", 2000 * one[0], 2)
    t.act("remove_liquidity_one_coin", a, one_coin, 2000 * one[0], 2, 1)
    t.act("remove more than there is", a, one_coin, MAX, 2, 1, ok=False)
    quotes("after trades")
    t.act("withdraw_admin_fees", a, "withdraw_admin_fees()")
    t.act("exchange 1 to 2", a, swap, 1, 2, 2500 * one[1], 1)
    t.act("donate_admin_fees", a, "donate_admin_fees()")
    t.act("kill_me", a, "kill_me()")
    t.act("killed", a, swap, 1, 2, 1000 * one[1], 1, ok=False)
    t.act("unkill_me", a, "unkill_me()")
    t.act("ramp_A", a, "ramp_A(uint256,uint256)", 2500, t.time + 172_810)
    t.act("exchange during a ramp", a, swap, 0, 2, 5000 * one[0], 1, seconds=86_400)
    t.act("stop_ramp_A", a, "stop_ramp_A()")
    t.act("commit_new_fee", a, "commit_new_fee(uint256,uint256)", 3 * 10**6, 10**9)
    t.act("revert_new_parameters", a, "revert_new_parameters()")
    t.act("commit_new_fee again", a, "commit_new_fee(uint256,uint256)", 3 * 10**6, 10**9)
    t.act("apply_new_fee too early", a, "apply_new_fee()", ok=False)
    t.act("apply_new_fee", a, "apply_new_fee()", seconds=259_200)
    t.act("commit_transfer_ownership", a, "commit_transfer_ownership(address)", bob)
    t.act("revert_transfer_ownership", a, "revert_transfer_ownership()")
    t.act("commit_transfer_ownership again", a, "commit_transfer_ownership(address)", bob)
    t.act("apply_transfer_ownership", a, "apply_transfer_ownership()", seconds=259_200)
    t.act("kill_me by a former owner", a, "kill_me()", ok=False)
    t.act("exchange with the new fee", a, swap, 2, 1, 2500 * one[2], 1)


def busy(trial, code):
    """What a pool sees in its daily life: 90 quotes and trades in all directions, some liquidity, and two calls of the owner."""
    t = trial
    a, one, quotes = opened(t, code)
    t.act("first deposit", a, ADD, [10**6 * u for u in one], 0)
    rare = {9: ("add one coin", ADD, [0, 5000 * one[1], 0], 1), 21: ("add three coins", ADD, [900 * one[0], 1100 * one[1], 800 * one[2]], 1),
            34: ("remove_liquidity", "remove_liquidity(uint256,uint256[3])", 1000 * one[0], [0, 0, 0]),
            47: ("withdraw_admin_fees", "withdraw_admin_fees()"), 55: ("remove_liquidity_one_coin", ONE_COIN, 3000 * one[0], 1, 1),
            63: ("get_virtual_price", "get_virtual_price()"), 71: ("ramp_A", "ramp_A(uint256,uint256)", 2200, t.time + 5 * 86_400),
            80: ("add one coin again", ADD, [2500 * one[0], 0, 0], 1), 86: ("remove_liquidity_one_coin again", ONE_COIN, 1500 * one[0], 0, 1)}
    # Freeze the old seed-3 workload in raw coin units. Recomputing fractional powers
    # with the host's math library could round a request to a different integer.
    trades = json.loads((FOLDER / "pool-busy.json").read_text())
    for n, (method, i, j, raw) in enumerate(trades):
        if n in rare:
            t.act(*rare[n][:1], a, *rare[n][1:], seconds=600)
        if method == "get_dy":
            t.act(f"{n}: get_dy {i} to {j}", a, GET, i, j, int(raw), seconds=60)
        else:
            need(method == "exchange", f"unknown trade {method}")
            t.act(f"{n}: exchange {i} to {j}", a, SWAP, i, j, int(raw), 1, seconds=600)


def factory(trial, code):
    """Markets for two tokens and the usual refusals. No reference repeats this history, so it knows every result."""
    t = trial
    tokens = [t.create(code["Token"] + words(10**28))[0] for _ in range(2)]
    f = t.deploy()
    t.images = [f]
    create, markets = "createExchange(address)", []

    def views(count):
        for i, (token, market) in enumerate(zip(tokens, markets), 1):
            for signature, given, expected in (("getExchange(address)", token, market), ("getToken(address)", market, token),
                                               ("getTokenWithId(uint256)", i, token)):
                need(t.read(f, signature, given) == (True, "0x" + words(expected)), f"{signature} is wrong for market {i}")
        need(t.read(f, "tokenCount()") == (True, "0x" + words(count)), f"tokenCount() is not {count}")

    views(0)
    for tag, token in zip(("createExchange", "createExchange again"), tokens):
        market = "0x" + t.act(tag, f, create, token)[-40:]
        for name, expected in ("tokenAddress()", token), ("factoryAddress()", f):
            need(t.read(market, name) == (True, "0x" + words(expected)), f"{name} is wrong in the created market")
        markets.append(market)
        views(len(markets))
    for name, given in (("getExchange(address)", tokens[0]), ("getToken(address)", markets[0]), ("getTokenWithId(uint256)", 1)):
        t.act(name.split("(")[0], f, name, given)
    t.act("tokenCount", f, "tokenCount()")
    for tag, given, value in ("a second market", tokens[0], 0), ("no token", ZERO, 0), ("ether to the factory", tokens[1], 1):
        t.act(tag, f, create, given, value=value, ok=False)
    views(2)


HISTORIES = dict(exchange=(exchange, "Exchange"), pool=(pool, "ThreePool"), factory=(factory, None))


def replay(rpc, code, history, creation, runtime=None, bounds=None):
    with isolated(rpc):
        trial = Trial(rpc, creation, runtime, bounds)
        history(trial, code)
    for name, gas in trial.used.items() if bounds is not None else ():
        need(gas <= bounds.get(name, gas), f"{name} uses {gas} gas and its bound is {bounds.get(name)}")
    return trial


def compare(rpc, workload, creation, runtime, bounds, *, history=None, images=None):
    """Prices of the image and of every reference, after a check that all results agree."""
    default, name = HISTORIES[workload]
    history = history or default
    code = world()
    if images is None:
        images = references(name)[0] if name else []
    ours = replay(rpc, code, history, creation, runtime, bounds)
    prices = []
    for init, labels in images:
        try:
            other = replay(rpc, code, history, init)
        except Failure as exc:
            raise Failure(f"{labels[0]}: {exc}") from exc
        need(len(ours.rows) == len(other.rows), "a history has another length")
        for mine, theirs in zip(ours.rows, other.rows):
            for part, x, y in zip(("tag", "status", "output", "events", "ether transfers", "state", "ether", "request"), mine, theirs, strict=True):
                need(x == y, f"{labels[0]} gives another {part} for {mine[0]}: {json.dumps(x)[:600]} and {json.dumps(y)[:600]}")
        prices += [(label, other.gas) for label in labels]
    return ours, prices
