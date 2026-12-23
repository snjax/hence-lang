"""Regressions for V1 role inference and guard lowering from Service.Program."""
from contextlib import contextmanager
from itertools import permutations, product
import os
from pathlib import Path
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "backend"))
import market


@contextmanager
def live_market(code):
    sys.path.insert(0, str(ROOT / "bench"))
    import v1_market as v1

    v1.toolchain.verify(v1.toolchain.BIN / "anvil", v1.toolchain.TOOLS["anvil"][1])
    os.environ["PATH"] = str(v1.toolchain.BIN) + os.pathsep + os.environ["PATH"]
    with v1.chain.anvil() as rpc:
        _, token, info = v1.images(rpc)
        info["users"] = rpc.call("eth_accounts")[:3]
        yield v1, rpc, v1.Market(rpc, info, token, (v1.init(code), code))


def literal_limits(source):
    """Keep the ABI limits and also constrain the local price and peer quote."""
    pos = source.index("  transition routeInput(")
    routes = source[pos:]
    for guard, extra in [("eth >= minEth", "eth >= 2"),
                         ("sold <= maxTokens && eth <= maxEth", "eth < 256")]:
        assert routes.count(guard) == 1
        routes = routes.replace(guard, guard + " && " + extra)
    return source[:pos] + routes


def live_limits(code, *, bounded):
    """Probe both sides of the literal limits on identical two-pool reserves."""
    with live_market(code) as (v1, rpc, m):
        def tx(target, name, args, value=0):
            return {"from": v1.address(m.users[0]), "to": v1.address(target),
                    "data": v1.calldata(m.s, name, args), "value": hex(value), "gas": hex(1_000_000)}

        cash = 10**9
        for i, (token, pool) in enumerate(zip(m.t, m.p, strict=True)):
            for request in (tx(m.f, "setup", [token]), tx(token, "approve", [pool, v1.MAX]),
                            tx(pool, "addLiquidity", [0, (i+1)*cash, v1.FUTURE], cash)):
                assert rpc.send(request)["status"] == "0x1", request

        # The first pair routes through the registry. The second addresses
        # the peer directly. At 255 wei the local price is already 256.
        assert [v1.quote(False, cash, cash, n) for n in (2, 3)] == [1, 2]
        assert [v1.quote(True, cash, 2*cash, n) for n in (508, 509)] == [255, 256]
        for method, amount, tokens, eth, target, expected in [
            ("tokenToTokenSwapInput", 2, 1, 1, m.t[1], v1.REVERT if bounded else v1.result(1)),
            ("tokenToTokenSwapInput", 3, 1, 1, m.t[1], v1.result(3)),
            ("tokenToTokenSwapInput", 3, 1, 3, m.t[1], v1.REVERT),
            ("tokenToExchangeSwapOutput", 508, 257, 256, m.p[1], v1.result(256)),
            ("tokenToExchangeSwapOutput", 509, 257, 256, m.p[1], v1.REVERT if bounded else v1.result(257)),
            ("tokenToExchangeSwapOutput", 508, 257, 254, m.p[1], v1.REVERT),
        ]:
            request = tx(m.p[0], method, [amount, tokens, eth, v1.FUTURE, target])
            observed = rpc.query(request)
            assert observed == expected, (method, amount, eth, bounded, observed, expected)
            if expected == v1.REVERT:
                trace = rpc.call("debug_traceCall", request, "latest", {"tracer": "callTracer"})
                # Reject immediately after pricing. No transferFrom or
                # payable peer call may precede either failed limit.
                lookups = [m.f] if method.endswith("Input") else [m.p[1], m.t[1]]
                assert [(k, dst, err) for k, _, dst, _, _, err, _ in v1.children(trace)] == [
                    ("STATICCALL", v1.address(a), None) for a in [*lookups, m.t[0]]], trace


def live_aliases(code, aliases):
    """Replay the two-pool history using selectors derived independently from the ABI."""
    with live_market(code) as (v1, rpc, m):
        old = {role: m.s[role] for role in aliases}
        for role, alias in aliases.items():
            types = ",".join(arg["type"] for arg in m.methods[role]["inputs"])
            m.s[role] = rpc.keccak(f"{alias}({types})".encode())[:10]

        probe, checked = m.probe, set()

        def probe_aliases(name, tx, expected):
            # Use identical balances, approvals and arguments just before a
            # successful transaction, changing only the public selector.
            if name in old:
                original = dict(tx, data=old[name] + tx["data"][10:])
                assert rpc.query(original) == v1.REVERT, name
                checked.add(name)
            probe(name, tx, expected)

        with patch.object(m, "probe", probe_aliases):
            m.run(False)
        assert checked == old.keys()


def live_liquidity(code):
    """Exercise a second model's boundaries and exact payouts on a fresh Cancun chain."""
    with live_market(code) as (v1, rpc, m):
        owner, pool, asset = m.users[0], m.p[0], m.t[0]

        def call(addr, name, args, expect, value=0, *, send=True):
            tx = {"from": v1.address(owner), "to": v1.address(addr), "data": v1.calldata(m.s, name, args),
                  "gas": hex(1_000_000), "value": hex(value)}
            observed = rpc.query(tx)
            assert observed == expect, (name, args, observed, expect)
            if send and expect[0]:
                assert rpc.send(tx)["status"] == "0x1"

        eth, future, result = v1.ETH, v1.FUTURE, v1.result
        call(m.f, "setup", [asset], v1.OK)
        call(asset, "approve", [pool, v1.MAX], result(1))
        seed = [0, 500*eth, future]
        call(pool, "addLiquidity", seed, v1.REVERT, 2_000_000_000-1)
        call(pool, "addLiquidity", seed, result(2_000_000_000), 2_000_000_000, send=False)
        call(pool, "addLiquidity", seed, result(5*eth), 5*eth)
        amount = 6*eth//5 + 7
        call(pool, "addLiquidity", [eth, amount, future], v1.REVERT, eth)
        call(pool, "addLiquidity", [eth-1, amount-1, future], v1.REVERT, eth)
        call(pool, "addLiquidity", [eth-1, amount, future], result(eth), eth)
        total = amount + 500*eth
        call(asset, "balanceOf", [pool], result(total), send=False)
        cash, tokens = eth+2, total//6
        call(pool, "removeLiquidity", [eth, cash, tokens, future], v1.REVERT)
        call(pool, "removeLiquidity", [eth, cash, tokens-1, future], result(cash, tokens))
        call(asset, "balanceOf", [pool], result(total-tokens), send=False)
        assert v1.balance(rpc, pool) == 6*eth - cash
        m.s["exitExactly"] = rpc.keccak(b"exitExactly(uint256,uint256,uint256)")[:10]
        sold = v1.quote(True, total-tokens, 6*eth-cash, eth)
        call(pool, "tokenToEthSwapOutput", [eth, sold, future], v1.REVERT)
        call(pool, "exitExactly", [eth, sold-1, future], v1.REVERT)
        call(pool, "exitExactly", [eth, sold, future], result(sold))
        call(asset, "balanceOf", [pool], result(total-tokens+sold), send=False)
        assert v1.balance(rpc, pool) == 5*eth - cash

        # Empty calldata still rejects zero ETH and admits one wei after
        # reordering and repeating the checks in the shared transition.
        call(pool, "receive", [], v1.REVERT)
        reserve = total-tokens+sold
        bought = v1.quote(False, 5*eth-cash, reserve, 1)
        assert bought > 0
        call(pool, "receive", [], v1.OK, 1)
        call(asset, "balanceOf", [pool], result(reserve-bought), send=False)
        assert v1.balance(rpc, pool) == 5*eth - cash + 1


def main():
    source = (ROOT / "examples/historical/ExchangeActions.hence").read_text()
    changed = source.replace("require recipient != self && recipient != zero",
                             "require recipient != self")
    changed = changed.replace("deadline >= block.timestamp && msg.value > 0 && minTokens > 0",
                              "minTokens > 0 && msg.value > 0 && deadline >= block.timestamp && msg.value > 0", 1)
    changed = changed.replace("deadline >= block.timestamp && sold > 0 && minEth > 0",
                              "deadline > block.timestamp && sold > 0 && minEth > 0")
    changed = changed.replace("external tokenToEthSwapOutput", "external payable exitExactly")
    # Both direct variants repeat the same predicate. The emitted shared
    # block below must still contain just one check of the ETH argument.
    changed = changed.replace("deadline >= block.timestamp && eth > 0",
                              "deadline >= block.timestamp && eth > 0 && maxTokens > 0 && eth > 0")
    changed = changed.replace("let target = findExchange(asset)",
                              "require asset != zero\n    let target = findExchange(asset)", 1)
    changed = changed.replace("require recipient != self\n    return routeOutput",
                              "require recipient != zero\n    return routeOutput")
    changed = changed.replace("require target != self && target != zero", "require target != zero")
    changed = changed.replace("deadline >= block.timestamp && bought > 0 && maxEth > 0",
                              "deadline > block.timestamp && bought > 0 && maxEth > 0")
    changed = changed.replace("require eth >= minEth\n    require call token.transferFrom",
                              "require eth > minEth\n    require call token.transferFrom")
    changed = changed.replace("require sold <= maxTokens && eth <= maxEth",
                              "require eth < maxEth && sold <= maxTokens && sold < maxTokens")
    changed = changed.replace("event EthPurchase(indexed address, indexed Nat, indexed Nat)",
                              "event EthPurchase(indexed address, Nat, indexed Nat)")
    changed = changed.replace("event TokenPurchase(indexed address, indexed Nat, indexed Nat)",
                              "event TokenPurchase(address, Nat, Nat)")

    changed = changed.replace("event AddLiquidity(indexed address, indexed Nat, indexed Nat)",
                              "event AddLiquidity(indexed address, indexed Nat, Nat)")

    for guard in ("maxTokens", "minEth"):
        changed = changed.replace(f"deadline > block.timestamp && {guard}",
                                  f"deadline >= block.timestamp && {guard}", 1)
    changed = changed.replace("msg.value >= 1000000000", "msg.value > 1999999999")
    changed = changed.replace("msg.value * reserve", "msg.value * self.balance")
    changed = changed.replace("self.balance / eth + 1", "self.balance / eth + 7")
    changed = changed.replace("amount <= maxTokens && minted >= minLiquidity",
                              "minted > minLiquidity && amount <= maxTokens")
    changed = changed.replace("let eth = amount * self.balance / shares",
                              "let eth = amount * self.balance / shares + 2")
    changed = changed.replace("require eth >= minEth && tokens >= minTokens",
                              "require tokens > minTokens && eth >= minEth")

    # Every ordering of the three empty-pool demands should compile to
    # the same plan, including repetitions split over multiple statements.
    initial = ("factory != zero", "token != zero", "msg.value >= 1000000000")
    guards = " && ".join(initial)
    assert source.count(guards) == 1
    shuffled = [source.replace(guards, " && ".join(order) + "\n      require " + " && ".join(order[::-1]))
                for order in permutations(initial)]

    # Each run is independent, including those observing a call result.
    # Resolve LP operands by use, irrespective of declaration order.
    for a, b in [
        ("require registered == self", "require registered == self && registered == self"),
        ("require tokens >= minTokens", "require tokens >= minTokens && tokens >= minTokens"),
        ("msg.value * reserve < 2^256 && msg.value * shares < 2^256",
         "msg.value * shares < 2^256 && msg.value * reserve < 2^256"),
        ("let amount = msg.value * reserve / eth + 1\n      let minted = msg.value * shares / eth",
         "let minted = msg.value * shares / eth\n      let amount = msg.value * reserve / eth + 1"),
        ("amount <= maxTokens && minted >= minLiquidity && shares + minted < 2^256",
         "shares + minted < 2^256 && amount <= maxTokens && minted >= minLiquidity && amount <= maxTokens"),
        ("let eth = amount * self.balance / shares\n    let tokens = amount * reserve / shares",
         "let tokens = amount * reserve / shares\n    let eth = amount * self.balance / shares"),
        ("eth >= minEth && tokens >= minTokens", "eth >= minEth && tokens >= minTokens && eth >= minEth"),
        ("minTokens > 0 && shares > 0", "shares > 0 && minTokens > 0 && shares > 0"),
    ]:
        assert source.count(a) == 1, a
        shuffled.append(source.replace(a, b))

    # Refuse to silently keep a shared block when the DSL no longer matches it.
    invalid = [
        (guards, " && ".join(initial[1:]), "unsupported seed settlement"),
        (guards, " && ".join(initial[::2]), "unsupported seed settlement"),
        (guards, " && ".join(initial[:2]), "missing initial deposit minimum"),
        ("token != zero && msg.value", "token != self && msg.value", "unsupported seed settlement"),
        (guards, guards + " && msg.value > 999999999", "unsupported seed settlement"),
        (guards, guards + " && msg.value >= 1000000001", "unsupported seed settlement"),
        ("require registered == self", "require token != zero\n      require registered == self",
         "unsupported seed settlement"),
        ("msg.value >= 1000000000", "msg.value >= 2^256", "initial deposit minimum exceeds word"),
        ("msg.value >= 1000000000", f"msg.value > {2**256 - 1}", "initial deposit minimum exceeds word"),
        ("maxTokens > 0 && msg.value > 0", "maxTokens > 0", "missing positive deposit"),
        ("require amount > 0 && deadline", "require deadline", "missing positive redemption amount"),
        ("require msg.value * reserve < 2^256 && msg.value * shares < 2^256",
         "require msg.value * reserve < 2^256", "missing liquidity product bounds"),
        ("amount * reserve < 2^256", "amount * shares < 2^256", "missing liquidity product bounds"),
        ("require registered == self", "", "unsupported seed settlement"),
        ("require registered == self", "require registered != self", "unsupported seed settlement"),
        ("require amount <= user.units", "", "unsupported liquidity settlement"),
        (" && shares + minted < 2^256", "", "unsupported liquidity settlement"),
        ("msg.value * shares / eth", "msg.value * shares / shares", "incompatible liquidity proportions"),
        ("emit RemoveLiquidity(msg.sender, eth, tokens)",
         "emit RemoveLiquidity(msg.sender, tokens, eth)", "unsupported liquidity settlement"),
        ("return (eth, tokens)", "return (tokens, eth)", "unsupported liquidity settlement"),
        ("collect(maxTokens, self.balance)", "collect(maxTokens, msg.value)", "unsupported seed settlement"),
        ("require call token.transfer(recipient, tokens)",
         "require call token.transfer(msg.sender, tokens)", "unsupported settlement"),
        ("tokenOutput(eth, maxTokens, deadline, msg.sender)",
         "tokenOutput(maxTokens, eth, deadline, msg.sender)", "unsupported settlement"),
        # Even a repeated guard cannot be folded across the reserve call.
        ("let eth = inputPrice(reserve, self.balance, sold)",
         "require sold > 0\n    let eth = inputPrice(reserve, self.balance, sold)", "unsupported settlement"),
        ("deadline >= block.timestamp && eth > 0",
         "deadline >= block.timestamp && eth + 1 > 1", "unsupported trade condition"),
        ("require sold <= maxTokens && eth <= maxEth",
         "require sold + 1 <= maxTokens && eth <= maxEth", "unsupported price expression"),
        ("eth <= maxEth", "eth <= maxEth && eth < 2^256", "price literal exceeds uint256"),
        ("let target = findExchange(asset)",
         "let target = findExchange(msg.sender)", "unexpected lookup"),
        ("let bought: Nat = call peer.ethToTokenTransferInput(minTokens, deadline, recipient)",
         "let bought: Nat = call peer.ethToTokenTransferInput(minTokens, deadline, msg.sender)",
         "unsupported settlement"),
        ("let target = findExchange(asset)",
         "let target = findExchange(asset)\n    require asset != msg.sender", "unsupported address test"),
        ("ethInput(1, block.timestamp, msg.sender)",
         "ethInput(2, block.timestamp, msg.sender)", "unsupported receive path"),
        ("ethInput(1, block.timestamp, msg.sender)",
         "require msg.value > 1\n    ethInput(1, block.timestamp, msg.sender)", "unsupported receive path"),
        # Moving an initial check past the external effects is not allowed.
        ("ethInput(1, block.timestamp, msg.sender)",
         "ethInput(1, block.timestamp, msg.sender)\n    require msg.value > 0", "unsupported receive path"),
    ]

    # The same name and calldata width can denote different signatures. A
    # selector collision in between must neither pass nor affect the next plan.
    def extra(name, ty):
        return f"  external {name}(arg: {ty}) {{ return arg }}\n"

    def extend(methods):
        return source.rstrip().removesuffix("}") + methods + "}\n"

    # Both LP methods must resolve uniquely. An unrelated payable trade
    # with the same ABI as issuance (exitExactly above) is still valid.
    issue = source[source.index("  external payable addLiquidity("):source.index("  external removeLiquidity(")]
    burn = source[source.index("  external removeLiquidity("):source.index("  transition checkRecipient(")]
    for method, name in [(issue, "addLiquidity"), (burn, "removeLiquidity")]:
        invalid.append((method, method + method.replace(name, "another"), f"ambiguous liquidity role {name}"))
    invalid.append(("external payable addLiquidity(", "external supplyAssets(", "unsupported liquidity ABI"))

    number = extend(extra("note", "Nat"))
    address = extend(extra("note", "address"))
    swap = ("  external tokenToEthSwapOutput(eth: Nat, maxTokens: Nat, deadline: Nat) =\n"
            "    tokenOutput(eth, maxTokens, deadline, msg.sender)\n")
    # Moving a declaration must preserve its role. Two identical bodies
    # with different names cannot both be represented by one role.
    moved = extend(swap).replace(swap, "", 1)
    duplicate = extend(swap.replace("tokenToEthSwapOutput", "exitExactly"))
    # Token and direct-exchange routes have identical argument types. Move a
    # factory lookup past its direct peer and rename all eight public methods.
    roles = product(("Input", "Output"), ("Swap", "Transfer"), ("Token", "Exchange"))
    aliases = {f"tokenTo{target}{op}{side}": f"hop{i}" for i, (side, op, target) in enumerate(roles)}
    route = source[source.index("  external tokenToTokenSwapInput("):
                   source.index("  external tokenToTokenTransferInput(")]
    renamed = extend(route).replace(route, "", 1)
    for original, alias in aliases.items():
        renamed = renamed.replace(f"external {original}(", f"external {alias}(")
    aliases.update(addLiquidity="supplyAssets", removeLiquidity="redeemAssets")
    renamed = renamed.replace(issue + burn, burn.replace("removeLiquidity", aliases["removeLiquidity"]) +
                              issue.replace("addLiquidity", aliases["addLiquidity"]))
    # One extra check on the transfer alternative must not constrain swap.
    ret = "return tokenInput(sold, minEth, deadline, recipient)"
    stricter = source.replace(ret, "require deadline > block.timestamp\n    " + ret)
    duplicate_route = extend(route.replace("tokenToTokenSwapInput", "secondHop"))
    collision = extend(extra("blockHashAddendsInexpansible", "Nat") +
                       extra("buyAndFree22457070633", "Nat"))
    plans = market.trade_plans(
        [source, changed, moved, duplicate, number, address, collision, number, renamed, duplicate_route,
         stricter, literal_limits(source)] + shuffled + [source.replace(old, new, 1) for old, new, _ in invalid])
    base, other, reordered, ambiguous, first, second, error, again, routed, conflict, split, bounded, *batch = plans
    assert isinstance(bounded, dict), bounded
    extra_bounds = {"Input": dict(bound="min", slot=1, strict=False, argument=0, literal=2),
                    "Output": dict(bound="max", slot=2, strict=True, argument=0, literal=256)}
    assert bounded["routes"] == [dict(row, limits=[*row["limits"], extra_bounds[row["path"]]])
                                 for row in base["routes"]]
    limited, _, _ = market.link_runtime(bounded)
    assert batch[:len(shuffled)] == [base] * len(shuffled)
    rejected = batch[len(shuffled):]
    assert ambiguous == "ambiguous direct role tokenToEthSwapOutput", ambiguous
    assert conflict == "ambiguous routed role tokenToTokenSwapInput", conflict
    assert routed["routes"] == [dict(row, name=aliases[row["name"]]) for row in base["routes"]]
    assert routed["selectors"] == base["selectors"]
    for key, name in [("issue", "addLiquidity"), ("burn", "removeLiquidity")]:
        row = base["liquidity"][key]
        assert row["name"] == name and routed["liquidity"][key] == dict(row, name=aliases[name])
    assert first == again and error == "duplicate selector for buyAndFree22457070633(uint256)"
    for plan, signature, tag in [(first, "note(uint256)", 0x5284a245),
                                 (second, "note(address)", 0xf70a433f)]:
        row = plan["surface"]["abi"][-1]
        assert (row["canonical"], row["tag"]) == (signature, tag)
    market.check_reference(base)
    try:
        market.check_reference(other)
    except ValueError as error:
        assert "ABI differs from upstream" in str(error)
    else:
        raise AssertionError("renamed ABI passed the historical check")
    with patch.dict(market.bucket.EXAMPLES, clear=True):
        code, labels, mode = market.link_runtime(base)
        assert reordered["surface"]["abi"] != base["surface"]["abi"]
        assert market.link_runtime(reordered) == (code, labels, mode)
        changed_code, split_at, _ = market.link_runtime(split)
        start = split_at["tokenToEthTransferInput.body"]
        strict = bytes.fromhex("426044351115603f57")
        assert strict in changed_code[start:split_at["tokenToEthSwapOutput"]]
        assert strict not in changed_code[split_at["tokenToEthSwapInput.body"]:start]
        assert strict not in changed_code[split_at["tokenInput"]:split_at["acquireTI"]]
        assert len(changed_code) == len(code) + len(strict)
        variant, at, _ = market.link_runtime(other)
        rerouted, positions, _ = market.link_runtime(routed)
        rows, historical = market.entries(routed), market.entries(base)
        for original, alias in aliases.items():
            tag, width = rows[alias]
            assert original not in positions and width == historical[original][1]
            assert market.bucket.branch(tag, positions[alias]) in rerouted[:positions["reply"]]
        try:
            market.link_runtime(first)
        except ValueError as error:
            assert "missing emitters for ABI methods: note" in str(error)
        else:
            raise AssertionError("unimplemented ABI method accepted")
    assert code.hex() == (ROOT / "backend/market.runtime.hex").read_text().strip()
    assert "tokenToEthSwapOutput" not in at
    assert market.entries(other)["exitExactly"] == (0xcaf475e6, 100)
    assert market.bucket.branch(0xcaf475e6, at["exitExactly"]) in variant[:at["reply"]]
    # Deadline inclusivity, the seed's strict minimum folded into one LT, and
    # a changed factor/bonus for the shared pair of checked proportions.
    assert variant.startswith(bytes.fromhex("5b5060643610604435421117603f57"), at["addLiquidity"])
    assert variant.startswith(bytes.fromhex("50637735940034106024351517603f57"), at["addLiquidity.body"] + 8)
    assert variant.startswith(bytes.fromhex("60643542116004351517"), at["removeLiquidity.body"])
    for path, frame, limits in [
        ("add", "60073447818110603f5703348447", "5b816004351015816024351017603f57"),
        ("remove", "6002826004355f5147", "5b816044351015816024351117603f57"),
    ]:
        ret = at[path + "Priced"]
        entry = bytes.fromhex("5b61") + ret.to_bytes(2, "big") + bytes.fromhex(frame)
        jump = b"\x61" + at["proportion"].to_bytes(2, "big") + b"\x56"
        assert variant[at[path + "Reserved"]:ret] == entry + jump
        assert variant.startswith(bytes.fromhex(limits), ret)
    # Indexing changes topic and data placement, but not the signature.
    for name in ("EthPurchase", "TokenPurchase", "AddLiquidity"):
        assert other["events"][name]["tag"] == base["events"][name]["tag"]
    assert variant.startswith(bytes.fromhex("5b343390915f527f"), at["issued"])
    assert variant.startswith(bytes.fromhex("5b33905f527f"), at["ethPaid"])
    assert variant.startswith(bytes.fromhex("5b90335f526020526040527f"), at["tokenPaid"])
    assert variant.startswith(bytes.fromhex("60205fa3"), at["ethPaid"] + 38)
    assert variant.startswith(bytes.fromhex("60605fa1"), at["tokenPaid"] + 44)

    for direction, arg in (("ethToToken", 68), ("tokenToEth", 100)):
        for side in ("Input", "Output"):
            name = direction + "Transfer" + side + ".body"
            # The address upper bits must still be clean. Only the zero test disappears.
            clean = bytes([0x60, arg]) + bytes.fromhex("358060a01c603f57")
            assert code.startswith(clean + bytes.fromhex("801581301417603f57"), labels[name])
            assert variant.startswith(clean + bytes.fromhex("803014603f57"), at[name])
    assert variant.startswith(bytes.fromhex("5b426044351115"), at["tokenInput"])
    assert variant.startswith(bytes.fromhex("5b604435421160043515176024351517603f57"), at["tokenOutput"])
    assert variant.startswith(bytes.fromhex("5b5060643610603f57"), at["exitExactly"])
    assert variant.startswith(bytes.fromhex("5b50346084361017603f57"), at["tokenToEthTransferOutput"])

    # The asset guard precedes the factory lookup, while target validation
    # remains after it. The direct-to-peer variant has no lookup.
    name = "tokenToTokenSwapInput"
    assert variant[at[name + ".body"]:at["acquire_" + name]] == bytes.fromhex(
        "3360843515603f576084358060a01c603f57")
    for prefix in ("tokenToToken", "tokenToExchange"):
        site = at["acquire_" + prefix + "SwapInput"]
        dest = b"\x61" + at["routeInput"].to_bytes(2, "big")
        if prefix == "tokenToToken":
            dest += b"\x90\x61" + at["find"].to_bytes(2, "big")
        assert variant.startswith(bytes.fromhex("60015f5d") + dest + b"\x56", site)
    assert variant.startswith(bytes.fromhex("6084358060a01c603f578015603f57"),
                              at["tokenToExchangeTransferOutput.body"])
    assert variant.startswith(bytes.fromhex("5b801560043515176044351517606435421117"), at["routeInput"])
    assert variant.startswith(bytes.fromhex("5b80156004351517604435151742606435111517"), at["routeOutput"])
    # Stricter input limit. Reordered output conditions read ETH first, then
    # sold using DUP2 while a previous comparison result is live. The strict
    # sold cap implies the non-strict cap and is its only comparison.
    assert variant.startswith(bytes.fromhex("5b806044351015603f57"), at["riPrice"])
    assert variant.startswith(bytes.fromhex("5b81604435111581602435111517603f57"),
                              at["roPrice"])

    for plan, (_, _, reason) in zip(rejected, invalid, strict=True):
        try:
            market.link_runtime(plan)
        except ValueError as error:
            assert reason in str(error), str(error)
        else:
            raise AssertionError(f"expected rejection: {reason}")
    if "--anvil" in sys.argv[1:]:
        live_limits(code, bounded=False)
        live_limits(limited, bounded=True)
        live_liquidity(variant)
        live_aliases(rerouted, aliases)
        from market_anvil import split_guards
        split_guards()
    print("V1 ABI roles, guards, liquidity proportions, routed limits, event layouts and settlements passed")


if __name__ == "__main__":
    main()
