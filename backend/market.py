"""Untrusted linker for the extended Exchange specification on Cancun."""
import argparse
import json
import subprocess
from itertools import groupby

import bucket
import exchange
import fixed
import lp
import lake_build
import price
import proportion
from constructor import push
from generate import Image, OPS, TRANSFER, lean_module
from segments import forecast_table, render, resolve

ROOT = lp.ROOT
FACTORY = "3 159 SHL SLOAD"
FAIL = "@reject JUMPI"
ACQUIRE = "1 0 TSTORE"
RELEASE = "0 0 TSTORE"
WORD = "ISZERO 32 RETURNDATASIZE LT OR " + FAIL
CLEAN = "DUP1 160 SHR " + FAIL


def trade_plans(sources, *, equivalent=False):
    """Ask Lean for the elaborated guards, preserving the checked settlement blocks."""
    lake_build.build("Hence.DSL.Exchange.Sources", "Hence.DSL.Exchange.Route.Model",
                     "Hence.DSL.Exchange.Full", "Hence.IR.Auto.ServiceEquiv",
                     "Hence.DSL.Service.Conjunction", "Hence.IR.Auto.MarketSurface",
                     stdout=subprocess.DEVNULL)
    batch = [["model", *source] for source in sources] if equivalent else sources
    p = lake_build.run(ROOT, "env", "lean", "--run", "scripts/MarketTrade.lean",
                       text=True, input=json.dumps(batch), capture_output=True)
    if p.returncode:
        raise ValueError((p.stdout + p.stderr).strip())
    results = [json.loads(line) for line in p.stdout.splitlines()]
    if len(results) != len(sources):
        raise ValueError("incomplete market plan batch")
    return results


def entries(plan):
    """Place the supported roles independently of public names and source order."""
    surface = plan["surface"]
    coverage = fixed.EntryCoverage(exchange.entries(surface))
    # Trade plans enumerate input/output and swap/transfer within each role.
    # Bucket tie-breaking depends on their placement, including within a chain.
    pool = plan["liquidity"]
    order = ["setup", pool["issue"]["name"], pool["burn"]["name"]]
    order.extend(r["name"] for r in plan["direct"])
    order.extend(r["name"] for r in sorted(plan["routes"], key=lambda r: not r["lookup"]))
    order.extend(r["name"] for r in sorted(surface["quotes"], key=lambda r: (r["direction"], r["exact"])))
    order.extend(["tokenAddress", "factoryAddress", "balanceOf", "transfer", "transferFrom",
                  "approve", "allowance", "name", "symbol", "decimals", "totalSupply"])
    rows = {name: coverage.take(name) for name in order}
    coverage.finish()
    return rows


def check_reference(plan):
    """Regression check for the published Exchange example only."""
    original = json.loads((ROOT / bucket.EXAMPLES["Exchange"][0]).read_text())
    functions = [m for m in original if m["type"] == "function"]
    fallback = [m for m in functions if m["name"] == "__default__"]
    if len(fallback) != 1 or not fallback[0]["payable"] or fallback[0]["inputs"]:
        raise ValueError("unexpected fallback")
    order = [m for m in functions if m["name"] != "__default__"]
    sigs = [m["name"] + "(" + ",".join(x["type"] for x in m["inputs"]) + ")" for m in order]
    if sorted(r["canonical"] for r in plan["surface"]["abi"]) != sorted(sigs):
        raise ValueError("Exchange ABI differs from upstream")
    if list(entries(plan)) != [m["name"] for m in order]:
        raise ValueError("Exchange method placement differs from upstream")


def arms(emit, coverage, payable):
    def method(name, checks=()):
        n = coverage.take(name)[1]
        tests = [] if name in payable else ["VALUE"]
        guard = disjunction(tests + [f"{n} SIZE LT"] + list(checks))
        emit(f"{name}: DEST POP {guard} {name}.body:")
    return method


def helpers(emit, selectors):
    # transfer [n,to,ret,...] or transferFrom [n,ret,...].
    emit(f"payout: DEST {selectors['transfer']} 224 SHL 0 STORE 36 STORE 4 STORE")
    emit("32 0 68 @perform JUMP")
    emit(f"collect: DEST {selectors['transferFrom']} 224 SHL 0 STORE 68 STORE CALLER 4 STORE ADDRESS 36 STORE")
    emit("32 0 100 perform: DEST 0 0 0 SLOAD transferGas: GAS CALL")
    emit(f"ISZERO 32 RETURNDATASIZE LT OR 0 MLOAD 1 XOR OR {FAIL} JUMP")
    # [asset,ret,...] -> [target,...]. A canonical address has no high bits.
    emit(f"find: DEST {selectors['factory']} 224 SHL 0 STORE 4 STORE")
    emit(f"32 0 36 0 {FACTORY} factoryGas: GAS STATICCALL {WORD} 0 MLOAD {CLEAN} SWAP1 JUMP")
    emit(f"done: DEST {RELEASE} @reply JUMP")


def send(emit, name, args):
    # [gas=0, recipient, value, 0, 0, 0, 0, ...] at CALL
    emit(f"0 0 0 0 {args} 0 {name}: CALL ISZERO {FAIL}")


def reserve(emit, name):
    emit(f"@{name} SWAP1 @query JUMP {name}: DEST")


def eth_before(emit):
    emit(f"VALUE SELFBALANCE DUP2 DUP2 LT {FAIL} SUB")


def event(layout):
    """Consume event arguments in ABI order, keeping only topics on the stack."""
    OPS.setdefault("LOG1", 0xa1)
    ops = []
    topics, size = 0, 0
    for indexed in layout["indexed"]:
        if indexed:
            topics += 1
        else:
            # Rotate this word above earlier topics without changing their order.
            ops.extend(f"SWAP{i}" for i in range(1, topics + 1))
            ops.append(f"{size} STORE")
            size += 32
    ops.append(f"{layout['tag']} {size} 0 LOG{1 + topics}")
    return " ".join(ops)


def proportional(emit, row, label, issue):
    # Keep the supply below the Proportion frame and reuse it for either factor.
    def factor(name, depth):
        return {"reserve": "0 MLOAD", "shares": f"DUP{depth}", "cash": "SELFBALANCE"}[name]

    emit(f"@{label} {row['bonus']}")
    if issue:
        eth_before(emit)
        emit("VALUE")
    else:
        emit("DUP3 4 LOAD")
    emit(f"{factor(row['y'], 5)} {factor(row['x'], 6)} @proportion JUMP")
    emit(f"{label}: DEST {price_guards(tight_limits(row['limits']))}")
    emit(f"{label}.checked:")


def liquidity_guards(plan):
    """Fuse one strict deadline into the header, keeping all other distinct tests."""
    atoms = guard_atoms(plan["common"])
    for op, i in atoms:
        if op == "after":
            return i, [g for g in atoms if g != (op, i)]
    raise ValueError("expected an exclusive LP deadline")


def liquidity(image, method, logs, plan, *, fixed_seed):
    emit = image.emit
    issue, burn = plan["issue"], plan["burn"]
    if any(op == "after" for op, _ in plan["common"]):
        before, body = liquidity_guards(plan)
        method(issue["name"], [deadline("after", before)])
    else:
        # Keep the existing emitter for profiles outside the strict header certificate.
        method(issue["name"], [deadline(op, i) for op, i in plan["common"] if op in TIME])
        body = [(op, i) for op, i in plan["common"] if op not in TIME]
    # The seed minimum subsumes VALUE > 0. The funded branch checks it below.
    common = [(op, i) for op, i in body if op != "value"]
    emit("1 SLOAD DUP1 @more JUMPI")
    # Full Market's fixed PCs include a four-byte immediate. Slices use
    # the shortest PUSH and infer all subsequent offsets from the image.
    emit("POP")
    image.source.append(push(plan["minimum"], width=4 if fixed_seed else None))
    emit(predicates(common, ["VALUE LT"]))
    emit(f"{FACTORY} ISZERO 0 SLOAD ISZERO OR {FAIL} acquireFirst: {ACQUIRE}")
    emit(f"@registry 0 SLOAD @find JUMP registry: DEST ADDRESS XOR {FAIL}")
    emit("SELFBALANCE DUP1 1 SSTORE DUP1 CALLER 2 ADD SSTORE 36 LOAD @mint JUMP")
    funded = predicates(common + issue["guards"], ["VALUE ISZERO"])
    emit(f"more: DEST {funded} acquireAdd: {ACQUIRE}")
    reserve(emit, "addReserved")
    proportional(emit, issue, "addPriced", True)  # [amount, minted, supply]
    emit(f"DUP3 DUP3 ADD DUP1 DUP5 GT {FAIL} 1 SSTORE")
    emit("CALLER 2 ADD DUP1 SLOAD DUP4 ADD SWAP1 SSTORE")
    emit("mint: DEST @issued DUP2 @collect JUMP")
    emit(f"issued: DEST VALUE CALLER {logs['AddLiquidity']}")
    emit(f"DUP1 0 STORE CALLER 0 {TRANSFER} 32 0 LOG3 @done JUMP")

    method(burn["name"])
    emit(predicates(sorted(burn["guards"], key=lambda guard: guard[0] not in TIME)))
    emit(f"1 SLOAD DUP1 ISZERO {FAIL} acquireRemove: {ACQUIRE}")
    reserve(emit, "removeReserved")
    proportional(emit, burn, "removePriced", False)  # [eth, tokens, supply]
    emit(f"CALLER 2 ADD DUP1 SLOAD 4 LOAD DUP2 LT {FAIL} 4 LOAD SWAP1 SUB SWAP1 SSTORE")
    emit("4 LOAD DUP4 SUB 1 SSTORE")
    send(emit, "refundShares", "DUP5 CALLER")
    emit("@removed CALLER DUP4 @payout JUMP")
    emit(f"removed: DEST DUP2 DUP2 CALLER {logs['RemoveLiquidity']}")
    emit(f"4 LOAD 0 STORE 0 CALLER {TRANSFER} 32 0 LOG3")
    emit(f"{RELEASE} 0 STORE 32 STORE 64 0 RETURN")


def address_test(conditions):
    """Keep the tested address on the stack under one failure bit."""
    if "nonzero" in conditions:
        return "DUP1 ISZERO DUP2 ADDRESS EQ OR" if "notSelf" in conditions else "DUP1 ISZERO"
    return "DUP1 ADDRESS EQ" if "notSelf" in conditions else ""


def disjunction(checks):
    if not checks:
        return ""
    return checks[0] + "".join(f" {test} OR" for test in checks[1:]) + " " + FAIL


TIME = ("after", "until")


def deadline(op, i):
    arg = f"{4 + 32*i} LOAD"
    return f"{arg} TIMESTAMP GT" if op == "until" else f"TIMESTAMP {arg} GT ISZERO"


def predicates(guards, prior=()):
    checks = list(prior)
    peer = set()
    for op, i, *params in guards:
        arg = "VALUE" if i is None else f"{4 + 32*i} LOAD"
        if op in ("peer.nonzero", "peer.notSelf"):
            peer.add(op.removeprefix("peer."))
        elif op == "nonzero":
            checks.append(f"{arg} ISZERO")
        elif op == "notSelf":
            checks.append(f"{arg} ADDRESS EQ")
        elif op in TIME:
            checks.append(deadline(op, i))
        elif op == "bound":
            lower, strict, n = params
            if strict:
                # Only < 0 and > MAX remain open after guard_atoms.
                test = "GT ISZERO" if lower else "LT ISZERO"
            else:
                test = "LT" if lower else "GT"
            checks.append(f"{n} {arg} {test}")
        elif op == "positive":
            checks.append(f"{arg} ISZERO")
        elif op == "value":
            checks.append("VALUE ISZERO")
        else:
            raise ValueError(f"unsupported trade guard {op}")
    if peer:
        checks.insert(0, address_test(peer))
    return disjunction(checks)


def literal_endpoint(lower, strict, n):
    """Return a signed strength and a word comparison equivalent on Nat."""
    sign = 1 if lower else -1
    endpoint = n + sign * strict
    if 0 <= endpoint < 1 << 256:
        return sign * endpoint, False, endpoint
    # < 0 and > MAX cannot be closed with a representable PUSH.
    return sign * endpoint, strict, n


def tight_limits(limits):
    """Reduce one pure conjunction. The replay still uses every original predicate."""
    kept = {}
    for test in limits:
        side = test["bound"]
        key = (test["slot"], side, None if "literal" in test else test["argument"])
        if "literal" not in test:
            if key not in kept or test["strict"]:
                kept[key] = test
            continue
        lower = side == "min"
        rank, strict, n = literal_endpoint(lower, test["strict"], test["literal"])
        if lower and rank == 0:
            continue
        if key in kept:
            old = kept[key]
            if rank <= literal_endpoint(lower, old["strict"], old["literal"])[0]:
                continue
        if strict != test["strict"]:
            test = dict(test, literal=n, strict=strict)
        kept[key] = test
    return kept.values()


def price_guards(limits):
    """The first failure bit stays above the price and quote until the final jump."""
    checks = []
    for limit in limits:
        depth = limit["slot"] + bool(checks)
        op = {"min": "GT", "max": "LT"}[limit["bound"]]
        if limit["strict"]:
            op = {"GT": "LT ISZERO", "LT": "GT ISZERO"}[op]
        operand = str(limit["literal"]) if "literal" in limit else f"{4 + 32*limit['argument']} LOAD"
        checks.append(f"DUP{depth} {operand} {op}")
    return disjunction(checks)


def guard_atoms(guards):
    """Tighten literal endpoints within one pure phase, preserving first-use order."""
    atoms, strength = {}, {}
    for g in map(tuple, guards):
        op, i, *params = g
        if op == "bound":
            lower, strict, n = params
        elif op in ("positive", "value"):
            i = None if op == "value" else i
            lower, strict, n = True, False, 1
        else:
            atoms[g] = g
            continue
        key = ("word", i, lower)
        rank, strict, n = literal_endpoint(lower, strict, n)
        if (lower and rank == 0) or (key in strength and rank <= strength[key]):
            continue
        strength[key] = rank
        if lower and rank == 1:
            atoms[key] = ("value", 0) if i is None else ("positive", i)
        else:
            atoms[key] = ("bound", i, lower, strict, n)
    return dict.fromkeys(atoms.values())


def entry_guards(emit, row):
    """Decode the recipient once and return the remaining predicates for this phase."""
    recipient = row["recipient"]
    guards = row["guards"]
    if recipient is None:
        emit("CALLER")
    else:
        emit(f"{4 + 32*recipient} LOAD {CLEAN}")
        address = {g[0] for g in guards if g[1] == recipient and g[0] in ("nonzero", "notSelf")}
        if address:
            emit(f"{address_test(address)} {FAIL}")
            guards = [g for g in guards if g[1] != recipient or g[0] not in address]
    return guards


def common_atoms(variants):
    """Share only a pure conjunction guaranteed by every incoming path."""
    first, *others = variants
    return {atom: None for atom in first if all(atom in row for row in others)}


def price_rule(plan, entries, path):
    """Identify strict methods sharing a price return, including the empty call."""
    named = [r for r in plan['direct'] if r['path'] == path]
    tags = [entries[r['name']][0] for r in named if r['strict']]
    if len(named) != 2:
        raise ValueError(f"expected two named direct price paths for {path}")
    return len(tags) == len(named), tags[0] if len(tags) == 1 else None, (
        plan['receiveStrict'] if path == 'ethInput' else None)


def price_guard(plan, entries, path):
    """The old inequality is unchanged. Reject ties only for selected callers."""
    check = {'ethInput': 'SWAP1 DUP2 LT', 'ethOutput': 'DUP1 VALUE LT',
             'tokenInput': 'DUP1 36 LOAD GT', 'tokenOutput': 'DUP1 36 LOAD LT'}[path]
    all_named, tag, receive = price_rule(plan, entries, path)
    if not (all_named or tag is not None or receive):
        return check
    if path == 'ethInput':
        check = 'SWAP1 DUP1 DUP3 LT SWAP1 DUP3 EQ'
    else:
        check += ' DUP2 ' + ('VALUE' if path == 'ethOutput' else '36 LOAD') + ' EQ'
    if tag is not None:
        check += f' 0 LOAD 224 SHR {tag} EQ'
        if receive is not None:
            check += ' SIZE ISZERO OR' if receive else ' SIZE ISZERO ISZERO AND'
        check += ' AND'
    elif receive is not None and receive != all_named:
        check += ' SIZE ISZERO AND' if receive else ' SIZE ISZERO ISZERO AND'
    return check + ' OR'


def direct(emit, method, plan, entries, logs, *, fixed_layout):
    rows = plan['direct']
    def limit(path):
        # Shared strict bounds need just one inverted comparison. Mixed
        # selectors still need the equality test and dispatch below.
        if fixed_layout and path in ("tokenInput", "tokenOutput") and price_rule(
                plan, entries, path) == (True, None, None):
            return "DUP1 36 LOAD " + ("LT" if path == "tokenInput" else "GT") + " ISZERO"
        return price_guard(plan, entries, path)

    branches, paths = [], {}
    for row in rows:
        prefix = []
        checks = guard_atoms(entry_guards(prefix.append, row))
        paths.setdefault(row["path"], []).append(checks)
        branches.append((row, prefix, checks))

    shared = {path: common_atoms(variants) for path, variants in paths.items()}
    for row, prefix, checks in branches:
        path = row["path"]
        method(row["name"])
        for op in prefix:
            emit(op)
        emit(predicates(atom for atom in checks if atom not in shared[path]))
        emit(f"@{path} JUMP")

    # The value is the price input, required positive by the arithmetic kernel.
    # receive uses a constant minimum of one. A named method may accept zero.
    eth = shared["ethInput"]
    # A stronger named bound is checked before the join. The empty entry
    # still requires exactly VALUE > 0. Replay proves both incoming paths.
    eth.pop(("value", 0), None)
    check = "VALUE ISZERO"
    if ("positive", 0) in eth:
        del eth["positive", 0]
        check = "DUP1 ISZERO VALUE ISZERO OR"
    guards = {path: predicates(atoms) for path, atoms in shared.items()}
    emit("receive: DEST POP CALLER 1 @ethCheck JUMP")
    emit(f"ethInput: DEST {guards['ethInput']} 4 LOAD")
    emit(f"ethCheck: DEST {check} {FAIL} acquireEI: {ACQUIRE}")
    reserve(emit, "eiReserve")
    emit("@eiPrice VALUE 0 MLOAD")
    eth_before(emit)
    emit("@priceInput JUMP")
    # [bought, min, recipient] -> [bought, sold, result, recipient]
    if fixed_layout and price_rule(plan, entries, "ethInput") == (True, None, True):
        # All three buyers require a strict payout. VALUE DUP2 recovers
        # the byte and three gas spent on ISZERO on the successful path.
        emit(f"eiPrice: DEST SWAP1 DUP2 GT ISZERO {FAIL} VALUE DUP2 @payToken JUMP")
    else:
        emit(f"eiPrice: DEST {limit('ethInput')} {FAIL} DUP1 VALUE SWAP1 @payToken JUMP")
    emit(f"ethOutput: DEST {guards['ethOutput']} acquireEO: {ACQUIRE}")
    reserve(emit, "eoReserve")
    emit("@eoPrice 4 LOAD 0 MLOAD")
    eth_before(emit)
    emit("@priceOutput JUMP")
    emit(f"eoPrice: DEST {limit('ethOutput')} {FAIL} DUP1 VALUE EQ @noRefund JUMPI")
    send(emit, "refundExcess", "DUP5 VALUE SUB CALLER")
    emit("noRefund: DEST DUP1 4 LOAD")
    emit("payToken: DEST @tokenPaid DUP5 DUP3 @payout JUMP")
    emit(f"tokenPaid: DEST SWAP1 CALLER {logs['TokenPurchase']} SIZE @done JUMPI {RELEASE} STOP")

    emit(f"tokenInput: DEST {guards['tokenInput']} acquireTI: {ACQUIRE}")
    reserve(emit, "tiReserve")
    emit("@tiPrice 4 LOAD SELFBALANCE 0 MLOAD @priceInput JUMP")
    emit(f"tiPrice: DEST {limit('tokenInput')} {FAIL} tiChecked: DUP1 4 LOAD @payEth JUMP")
    emit(f"tokenOutput: DEST {guards['tokenOutput']} acquireTO: {ACQUIRE}")
    reserve(emit, "toReserve")
    emit("@toPrice 4 LOAD SELFBALANCE 0 MLOAD @priceOutput JUMP")
    emit(f"toPrice: DEST {limit('tokenOutput')} {FAIL} toChecked: DUP1 4 LOAD SWAP1")
    # [sold, eth, result, recipient]
    emit("payEth: DEST")
    send(emit, "sendEth", "DUP6 DUP9")
    emit("sendEthDone: @ethPaid DUP2 @collect JUMP")
    emit(f"ethPaid: DEST CALLER {logs['EthPurchase']} @done JUMP")


def route_limits(emit, site, variants, entries, collect):
    """Share each distinct conjunction at the price return site.

    When only one group exists no dispatch is needed. Otherwise the most
    frequent tests become the default. Each exceptional selector branches
    with the price, optional quote and recipient stack untouched.
    """
    groups = {}
    for row in variants:
        limits = {frozenset(test.items()): test for test in tight_limits(row["limits"])}
        groups.setdefault(frozenset(limits), (limits, []))[1].append(row["name"])
    (default, fallthrough), *extra = sorted(groups.values(), key=lambda g: -len(g[1]))
    emit(f"{site}Price: DEST")
    for _, names in extra:
        for name in names:
            tag, _ = entries[name]
            emit(f"0 LOAD 224 SHR {tag} EQ @{name}.limits JUMPI {name}.selected:")
    if extra:
        emit(" ".join(f"{name}.selected:" for name in fallthrough))
    for limits, names in [(default, fallthrough), *extra]:
        if extra:
            emit(" ".join(f"{name}.limits:" for name in names) + " DEST")
        emit(f"{price_guards(limits.values())} @{site}Collected {collect} @collect JUMP")
    emit(f"{site}Collected: DEST")


def routes(emit, method, rows, selectors, entries):
    # Preserve a common prefix of pure checks for both pricing directions.
    common = common_atoms(guard_atoms(row["shared"]) for row in rows)
    for side, group in groupby(rows, key=lambda row: row["path"]):
        variants = list(group)
        shared = common | common_atoms(guard_atoms(row["shared"]) for row in variants)
        prefixes = {}
        for row in variants:
            name = row["name"]
            method(name)
            emit(predicates(guard_atoms(entry_guards(emit, row))))
            emit(f"{4 + 32*row['target']} LOAD {CLEAN} acquire_{name}: {ACQUIRE}")
            extra = [g for g in guard_atoms(row["shared"]) if g not in shared]
            resume = f"route{side}"
            if extra:
                resume = name + ".peer"
                prefixes.setdefault(frozenset(extra), (extra, []))[1].append(resume)
            emit(f"@{resume} SWAP1 @find JUMP" if row["lookup"] else f"@{resume} JUMP")

        # [peer, recipient]. Give equal conjunctions one address and let the
        # last prefix fall through to the common checks without another jump.
        for index, (extra, labels) in enumerate(prefixes.values(), 1):
            emit(" ".join(label + ":" for label in labels))
            emit(f"DEST {predicates(extra)}")
            if index < len(prefixes):
                emit(f"@route{side} JUMP")
        emit(f"route{side}: DEST {predicates(shared)} route{side}Pricing:")
        if side == "Input":
            reserve(emit, "riReserve")
            emit("@riPrice 4 LOAD SELFBALANCE 0 MLOAD @priceInput JUMP")
            route_limits(emit, "ri", variants, entries, "4 LOAD")
            # [ETH payment, peer, recipient]
            emit(f"{selectors['Input']} 224 SHL 0 STORE 36 LOAD 4 STORE 100 LOAD 36 STORE DUP3 68 STORE")
            emit(f"32 0 100 0 DUP5 DUP7 peerInput: GAS CALL {WORD}")
            emit("0 MLOAD SWAP1 4 LOAD @ethPaid JUMP")
        else:
            emit(f"{selectors['quote']} 224 SHL 0 STORE 4 LOAD 4 STORE")
            emit(f"32 0 36 0 DUP5 peerQuote: GAS STATICCALL {WORD} 0 MLOAD")
            reserve(emit, "roReserve")
            # An ABI-only peer may return a zero price. Require a positive
            # reserve explicitly since the reverse product check needs n > 0.
            emit(f"@roPrice DUP2 SELFBALANCE 0 MLOAD DUP1 ISZERO {FAIL} @priceOutput JUMP")
            route_limits(emit, "ro", variants, entries, "DUP2")
            # [sold, ETH payment, peer, recipient]
            emit(f"{selectors['Output']} 224 SHL 0 STORE 4 LOAD 4 STORE 100 LOAD 36 STORE DUP4 68 STORE")
            emit(f"32 0 100 0 DUP6 DUP8 peerOutput: GAS CALL {WORD}")
            emit("DUP1 SWAP2 SWAP1 @ethPaid JUMP")


def runtime(source=None, *, compact_tail=False):
    if source is None:
        source = (ROOT / "examples/historical/ExchangeActions.hence").read_text()
    return link_runtime(trade_plans([source])[0], compact_tail=compact_tail)


def link_runtime(plan, *, compact_tail=False, fixed_seed=False):
    if isinstance(plan, str):
        raise ValueError(plan)
    logs = {name: event(layout) for name, layout in plan["events"].items()}
    rows = entries(plan)
    coverage = fixed.EntryCoverage(rows)
    tags = [tag for tag, _ in rows.values()]
    mode = bucket.choose(tags, True)
    layout = dict(gate=True, compact_tail=compact_tail)
    stub = bucket.prefix(dict.fromkeys(tags, 0), 0, mode, **layout)
    image = Image()
    emit = image.emit
    emit("0 " * 63 + "reject: " + "0 " * (len(stub) - 63))
    exchange.base(emit, coverage, plan["surface"], indirect=True)
    emit("priceExit: DEST SWAP1 JUMP")
    price.emit(image, reply="priceExit", **plan["surface"]["swapFee"])
    proportion.emit(image)
    helpers(emit, plan["selectors"])
    method = arms(emit, coverage, plan["payable"])
    liquidity(image, method, logs, plan["liquidity"], fixed_seed=fixed_seed)
    direct(emit, method, plan, rows, logs, fixed_layout=fixed_seed)
    routes(emit, method, plan["routes"], plan["selectors"], rows)
    coverage.finish()
    data = image.link()
    labels = image.labels
    targets = {tag: labels[name] for name, (tag, _) in rows.items()}
    prefix = bucket.prefix(targets, labels["receive"], mode, **layout)
    if len(prefix) != len(stub) or len(data) > 24576:
        raise ValueError("invalid layout")
    runtime = prefix + data[len(prefix):]
    destinations = set()
    pc = 0
    while pc < len(runtime):
        op = runtime[pc]
        if op == 0x5b:
            destinations.add(pc)
        pc += 1 + (op - 0x5f if 0x60 <= op <= 0x7f else 0)
    used = {op[1:] for op in image.source if isinstance(op, str) and op.startswith("@")} | set(rows) | {"receive"}
    for label in sorted(used):
        if labels[label] not in destinations:
            raise ValueError("invalid jump to " + label)
    return runtime, labels, mode


def route_paths(code, labels):
    """Resolve the route tables against this image, before writing any files."""
    for key, stem in (("route", "Route"), ("route_entry", "RouteEntry")):
        spec = json.loads((ROOT / f"scripts/market_{key}.json").read_text())
        rows = list(resolve(code, labels, spec["fragments"]))
        text = render(spec["namespace"], rows, code=code, imports=spec["imports"],
                      scan_region=spec["scan_region"])
        yield f"Hence/Market/{stem}Paths.lean", rows, text


def layout(labels, plan, paths):
    """Name every linker position, including boundaries that are not jump targets."""
    lines = ["-- Generated by backend/market.py from the linked Market image.",
             "namespace Hence.Market.Layout", ""]
    for label, pc in labels.items():
        if not all(part.isidentifier() for part in label.split(".")) or type(pc) is not int or pc < 0:
            raise ValueError(f"invalid Market position {label!r}: {pc!r}")
        lines.append(f"def «{label}» : Nat := {pc}")

    # Quote consumers refer to semantics even if a source-level ABI name changes.
    lines.append("")
    for row in plan["surface"]["quotes"]:
        role = f"{row['direction']}_{row['exact']}"
        label = row["name"] + ".price"
        if not role.isidentifier() or label not in labels:
            raise ValueError(f"invalid Market quote binding {role!r}: {label!r}")
        lines.append(f"def Quote.{role} : Nat := «{label}»")
    # Keep interior fragment boundaries out of the linker labels. Introducing
    # them there would split the very runs used to compute these positions.
    lines.append("")
    for _, rows, _ in paths:
        for name, start, stop, *_ in rows:
            if not name.isidentifier():
                raise ValueError(f"invalid Market path name {name!r}")
            lines.append(f"def Path.{name}.start : Nat := {start}")
            lines.append(f"def Path.{name}.stop : Nat := {stop}")
    return "\n".join([*lines, "", "end Hence.Market.Layout", ""])


def table(labels, mode, plan):
    items = ",\n    ".join(f"⟨0x{tag:08x}, {labels[name]}⟩" for name, (tag, _) in entries(plan).items())
    pick = "." + mode if isinstance(mode, str) else f".divisor {mode}"
    return f"""import Hence.Market.Code
import Hence.IR.GatedService
import Hence.Exchange.Service

namespace Hence.Market
open EVM IR
set_option maxRecDepth 80000
set_option maxHeartbeats 80000000

def plan : Bucket.Plan := {{
  mode := {pick}
  methods := [
    {items}]
  fallback := some {labels["receive"]} }}

theorem checked : GatedBucket.check code plan = true := by decide +kernel
theorem wired : ServiceRoute.Covers DSL.Exchange.Full.program plan :=
  Exchange.Service.Full.linked

theorem installed : World.Execution.Gate.Installed code reject :=
  GatedBucket.installed checked

theorem bounded : GatedBucket.bounded plan 3 = true := by decide +kernel

end Hence.Market
"""


def artifacts(*, check_history=False):
    plan, = trade_plans([(ROOT / "examples/historical/ExchangeActions.hence").read_text()])
    rt, labels, mode = link_runtime(plan, fixed_seed=True)
    if check_history:
        check_reference(plan)
    init = lp.creation({"slots": [], "initial": []}, {}, rt)
    yield "backend/market.runtime.hex", rt.hex() + "\n"
    yield "backend/market.creation.hex", init.hex() + "\n"
    yield "backend/market.json", json.dumps(labels, indent=2) + "\n"
    paths = list(route_paths(rt, labels))
    yield "Hence/Market/Layout.lean", layout(labels, plan, paths)
    for name, _, text in paths:
        yield name, text
    yield "Hence/Market/Code.lean", lean_module("Market", rt, init, labels["reject"]).replace(
        "maxRecDepth 12000", "maxRecDepth 64000").replace("maxHeartbeats 3000000", "maxHeartbeats 16000000")
    yield "Hence/Market/Table.lean", table(labels, mode, plan)
    yield "Hence/Market/Prices.lean", price.binding("Hence.Market", labels, reply="priceExit")
    yield "Hence/Market/Proportion.lean", proportion.binding("Hence.Market", labels)
    yield "Hence/Market/Binding.lean", lp.binding("Hence.Market", labels)
    yield "Hence/Market/LocalSegments.lean", forecast_table(
        "Hence.Market", exchange.sections(labels), code=rt, labels=labels,
        stops=[labels["creatorWrite"] + 1])
    yield "Hence/Market/Segments.lean", lp.render(
        "Hence.Market.Paths", exchange.sections(labels), code=rt,
        imports=["Hence.Market.Code", "Hence.Proof.Blocks"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for name, data in artifacts(check_history=args.check):
        target = ROOT / name
        if args.check:
            if target.read_text() != data:
                raise SystemExit("Stale file " + name)
        else:
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(data)
