"""Compare matched two-token exchange histories, including all intermediate ERC-20 reads."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import islice

from fixed_profile import RESULTS, SOURCES, canonical, package, static_observation
from measured_market import ROOT, Receipts, digest, exercise, hexfile
from run import MAX, chain, check_gas_schedule, execute, intrinsic, toolchain
from allowance_fixture import create, encode, word
from backend.generate import Image
from fixed_token_fixture import TokenChain, check_call

NAME = "MeasuredMarket"
DISTINCT = "DistinctMarket"
QUOTED = "QuotedMarket"
OUT = RESULTS / "measured_compilers"
METHODS = ("sellX", "sellY")
QUOTES = ("quoteX", "quoteY")
SIG = "(uint256,uint256)"
QSIG = "(uint256)"
PHASES = ("open", "readIn", "readOut", "pull", "reread", "pricingAndPay", "close")
KINDS = ("STATICCALL", "STATICCALL", "CALL", "STATICCALL", "CALL")
TOOLS = ("fixed", "solc", "solar", "lithe")


def surface(abi, quoted=False):
    ctor, = (x for x in abi if x["type"] == "constructor")
    assert not ctor.get("outputs") and ctor["stateMutability"] == "nonpayable"
    assert [p["type"] for p in ctor["inputs"]] == ["address", "address"]
    expected = [("function", m, (("uint256", None),)*2, (), "nonpayable", None) for m in METHODS]
    if quoted:
        expected.extend(("function", q, (("uint256", None),), ("uint256",), "view", None) for q in QUOTES)
    assert canonical([x for x in abi if x != ctor]) == sorted(expected)


def reference_sources(ext, distinct=False, quoted=False):
    # Repeat the same optimizer matrix with the output address loaded after
    # the first read. An early refusal can then avoid a cold SLOAD.
    eager = (SOURCES / f"{QUOTED if quoted else NAME}.{ext}").read_text()
    sol = ext == "sol"
    if distinct and not quoted:
        # Apply one constructor change before deriving the same eager/lazy/slots matrix.
        if sol:
            head = "constructor(address first, address second) {"
            guarded = head + "\n        require(first != second);"
            eager = eager.replace(f"contract {NAME} {{", f"contract {DISTINCT} {{")
        else:
            head = "deploy(const first : address; const second : address) is {"
            guarded = head.replace(" is {", " raises forwarded is {") + (
                "\n  if first = second then { const err : bytes := 0x; forward err; }")
        assert eager.count(head) == 1
        eager = eager.replace(head, guarded)
    return alternatives(eager, sol, quoted)


def alternatives(eager, sol, quoted):
    """Compare equivalent eager/lazy/slot variants of the same exchange methods."""
    before = "address input, address output" if sol else "const input : address; const output : address"
    after = "bool fromX" if sol else "const fromX : bool"
    helpers = ("sell", "quote") if quoted else ("sell",)
    changes = [(before, after, len(helpers))]
    for first, second, direction, name in (("coinX", "coinY", "true", "input"), ("coinY", "coinX", "false", "output")):
        if sol:
            arg = f"({first}, {second},"
            line = "uint256 first" if name == "input" else "uint256 reserve"
            insert = f"address {name} = fromX ? {first} : {second};\n        "
        else:
            arg = f"(storage.{first}, storage.{second},"
            line = "const first : uint" if name == "input" else "const reserve : uint"
            insert = f"const {name} : address := if fromX then storage.{first} else storage.{second};\n  "
        changes.extend((helper+arg, f"{helper}({direction},", 1) for helper in helpers)
        changes.append((line, insert + line, len(helpers)))
    lazy = eager
    for part, replacement, count in changes:
        assert lazy.count(part) == count, part
        lazy = lazy.replace(part, replacement)
    variants = {"eager": eager, "lazy": lazy}
    if sol:
        # As in Fixed, reuse the common body with two slot numbers. Both
        # address fields occupy distinct slots and are only set in the constructor.
        slots = eager.replace(before, "uint256 srcSlot, uint256 dstSlot")
        for x, y in (("coinX", "coinY"), ("coinY", "coinX")):
            for helper in ("sell", "return quote") if quoted else ("sell",):
                slots = slots.replace(f"{helper}({x}, {y},", f'uint src; uint dst; assembly ("memory-safe") '
                                      f'{{ src := {x}.slot dst := {y}.slot }} {helper}(src, dst,')
        for name, slot, before_read in (("input", "srcSlot", "uint256 first"), ("output", "dstSlot", "uint256 reserve")):
            slots = slots.replace(before_read, f'address {name}; assembly ("memory-safe") '
                                  f'{{ {name} := sload({slot}) }} {before_read}')
        variants["slots"] = slots
    return variants


def candidates(path, verify, distinct=False, quoted=False):
    name = QUOTED if quoted else DISTINCT if distinct else NAME
    source, native, abi, init, rt = package(name, path, verify, "fixed",
                                           expected_calls=100 if quoted and not verify else None)
    surface(abi, quoted)
    assumptions = json.loads((path / "assumptions.json").read_bytes())
    assert assumptions["profile"] == "abi-only" and assumptions["acknowledgement"] == "true-only"
    assert assumptions["requires"] == "Coverage.SupportedSeries"
    if quoted:
        for i, row in zip(range(2), assumptions["staticcalls"], strict=True):
            assert row["name"] == QUOTES[i]
            reads = [row, *row["following"]]
            assert [x["target"] for x in reads] == [i, 1-i]
            assert all(x["method"] == "balanceOf" and x["args"] == ["self"] for x in reads)
    for i, request in zip(range(2), assumptions["calls"], strict=True):
        series = [request, *request["following"]]
        assert request["reads"] == [0, 1, 3]
        assert [x["target"] for x in series] == [i, 1-i, i, i, 1-i]
        assert [x["signature"] for x in series] == ["balanceOf(address)", "balanceOf(address)",
                                                   "transferFrom(address,address,uint256)", "balanceOf(address)",
                                                   "transfer(address,uint256)"]
    info = dict(source_sha256=source, native_obligations=native, abi=abi,
                trust_sha256=digest((path / "trust.json").read_bytes()),
                assumptions_sha256=digest((path / "assumptions.json").read_bytes()),
                sources={}, token={})
    for part in ("creation", "runtime"):
        info["token"][part] = digest(hexfile(ROOT / f"backend/token.{part}.hex"))
    images = {(init, rt): ["fixed"]}
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        signatures = [m+SIG for m in METHODS] + ([q+QSIG for q in QUOTES] if quoted else [])
        tags = {sig: rpc.keccak(sig.encode())[2:10] for sig in signatures}
    refs = {ext: reference_sources(ext, distinct, quoted) for ext in ("sol", "lithe")}
    add_references(name, refs, tags, lambda abi: surface(abi, quoted), info, images)
    return images, info


def add_references(name, refs, tags, check_abi, info, images, *, fixed=True):
    with TemporaryDirectory() as tmp:
        assert refs["lithe"].keys() <= refs["sol"].keys()
        for order in refs["sol"]:
            for ext, variants in refs.items():
                if order not in variants:
                    continue
                text = variants[order]
                (Path(tmp)/f"{name}.{ext}").write_text(text)
                info["sources"][order+"."+ext] = digest(text.encode())
            builds = toolchain.builds(name, Path(tmp), check_abi=check_abi)
            # The final setting is Lithe. Skip it for Solidity-only variants.
            for setting, (init, rt, ids) in islice(builds, 17 if order in refs["lithe"] else 16):
                assert ids == tags
                images.setdefault((bytes.fromhex(init), bytes.fromhex(rt)), []).append(setting+"/"+order)
    expected = int(fixed) + 16*len(refs["sol"]) + len(refs["lithe"])
    assert len(set(label for labels in images.values() for label in labels)) == expected


class History(Receipts):
    def __init__(self, rpc, init, quoted=False):
        super().__init__(rpc, init)
        self.profile = {}
        self.children = []
        self.refunds = []
        self.quotes = {}
        self.lock = None
        if quoted:
            for method, quote in zip(METHODS, QUOTES, strict=True):
                tag = rpc.keccak((quote+QSIG).encode())[:10]
                self.quotes[method] = tag
                self.names[tag] = quote

    def quote(self, tx, method):
        # Mine a separate quote immediately before each sell. The calls to
        # read the oracle inputs are eth_call and cannot warm the transaction.
        assets = self.assets if method == "sellX" else self.assets[::-1]
        read = "0x70a08231"+word(self.market)
        balances = [self.rpc.query(dict(tx, to=a, data=read)) for a in assets]
        assert all(ok for ok, _ in balances)
        x, y = (int(data, 16) for _, data in balances)
        n = int(tx["data"][10:74], 16)
        # Exhaust the small, real reserves from the shared trace instead of
        # reproducing either compiler's division implementation.
        assert max(x, y, n) <= 3000
        ok = x > 0
        amount = max(q for q in range(y+1) if (1000*x + 997*n)*(y-q) >= 1000*x*y)
        reply = "0x"+word(amount) if ok else "0x"
        data = self.quotes[method]+word(n)
        trace = self.rpc.call("debug_traceCall", dict(tx, data=data), "latest",
                              {"disableStorage": True, "disableMemory": True})
        receipt = super().send(dict(tx, data=data))
        txid = receipt["transactionHash"]
        assert receipt["status"] == hex(int(ok)) and not receipt["logs"]
        tree = self.rpc.call("debug_traceTransaction", txid, {"tracer": "callTracer"})
        calls = check_call(tree, "CALL", tx["from"], self.market, data, reply, ok)
        expected = 2 if ok else 1
        assert len(calls) == expected
        for i, frame in enumerate(calls):
            assert not check_call(frame, "STATICCALL", self.market, assets[i], read, balances[i][1])
        self.children.append([int(s["gasUsed"], 16) for s in calls])
        gates = [s for s in trace["structLogs"] if s["depth"] == 1 and s["op"] in
                 ("TLOAD", "TSTORE", "SSTORE", "CALL", "STATICCALL")]
        assert [s["op"] for s in gates] == ["TLOAD"] + ["STATICCALL"] * expected
        slot = gates[0]["stack"][-1]
        if self.lock is None:
            self.lock = slot
        assert slot == self.lock

    def send(self, tx):
        if self.market and tx.get("to") == self.market and tx["data"][:10] in self.names:
            if self.quotes:
                self.quote(tx, self.names[tx["data"][:10]])
            trace = self.rpc.call("debug_traceCall", tx, "latest", {"disableStorage": True, "disableMemory": True})
        receipt = super().send(tx)
        name, ok = self.history[-1][:2]
        if name == "create" and self.quotes:
            args = self.history[-1][2]["data"][2:]
            self.assets = ["0x"+args[i+24:i+64] for i in (0, 64)]
        if name not in METHODS:
            return receipt
        txid = receipt["transactionHash"]
        ops = [x for x in trace["structLogs"] if x["depth"] == 1]
        gates = [s for s in ops if s["op"] in ("TLOAD", "TSTORE", "SSTORE", "CALL", "STATICCALL")]
        children = self.rpc.call("debug_traceTransaction", txid, {"tracer": "callTracer"})["calls"]
        used = [int(s["gasUsed"], 16) for s in children]
        self.children.append(used)
        order = [s["op"] for s in gates]
        assert order == ["TLOAD", "TSTORE", *KINDS[:len(children)]] + (["TSTORE"] if ok else []), order
        slot = gates[0]["stack"][-1]
        assert not self.quotes or slot == self.lock
        assert gates[1]["stack"][-1] == slot and int(gates[1]["stack"][-2], 16) == 1
        if ok:
            assert gates[-1]["stack"][-1] == slot and int(gates[-1]["stack"][-2], 16) == 0
            assert len(children) == len(KINDS)
            end = ops[-1]["gas"] - ops[-1]["gasCost"]
            # The first boundary is just after the initial lock write,
            # the others are just after each CALL/STATICCALL. Strip child gas.
            edges = [0, *(ops.index(s)+1 for s in gates[1:-1]), len(ops)]
            left = [ops[i]["gas"] if i < len(ops) else end for i in edges]
            cost = [a-b-c for a, b, c in zip(left[:-1], left[1:], [0, *used, 0], strict=True)]
            assert sum(cost) + sum(used) == left[0] - end
            gross = intrinsic(bytes.fromhex(tx["data"][2:])) + sum(cost) + sum(used)
            self.refunds.append(gross - self.cost[-1])
            row = dict(zip(PHASES, cost, strict=True))
            assert self.profile.setdefault(name, row) == row
        return receipt


def peer(selector, width=68):
    """Unpriced test double. Each ABI interaction checks the nested guard via the trace."""
    code = Image()
    config = " ".join(f"{i*32} LOAD {i} SSTORE" for i in range(6))
    # Fields 0/1 = balances before and after transfer, 2 = reply override step
    # (0 never, 1 pre-read, 2 post-read, 3 transfer), 3/4/5 = value/length/revert.
    # Slot 6 is set on transfers, so reverted token writes are observable.
    code.emit(f"""
        SIZE 192 EQ @config JUMPI
        {selector} 0 STORE
        SIZE 36 EQ @read JUMPI
        0 0 {width} 28 0 CALLER 70000 CALL POP
        1 6 SSTORE 1 0 STORE 3 @reply JUMP
        read: DEST 0 0 {width} 28 CALLER 70000 STATICCALL POP
        6 SLOAD DUP1 SLOAD 0 STORE 1 ADD
        reply: DEST 2 SLOAD EQ @fault JUMPI 32 0 RETURN
        fault: DEST 3 SLOAD 0 STORE 5 SLOAD @revert JUMPI 4 SLOAD 0 RETURN
        revert: DEST 4 SLOAD 0 REVERT
        config: DEST {config} 0 6 SSTORE STOP
    """)
    return code.link()


def quote_controls(env, init, rt):
    """Probe both views out of band, including products too large for the real fixtures."""
    from test_reserve_quotes_evm import Reply, peer_code
    rpc, owner = env.rpc, env.deployer
    assets = [create(rpc, owner, peer_code()) for _ in QUOTES]
    pool = create(rpc, owner, rt, init+bytes.fromhex(encode(assets)))
    read = "0x70a08231"+word(pool)
    tags = [rpc.keccak((q+QSIG).encode())[:10] for q in QUOTES]
    for tag in tags:
        tx = dict(env.base, to=pool, data=tag+word(1))
        execute(rpc, dict(tx, value="0x1"), (False, "0x"))
        execute(rpc, dict(tx, data=tx["data"][:-2]), (False, "0x"))
    count = 0

    def run(a, b, n, tail=""):
        nonlocal count
        replies = (a, b)
        for asset, r in zip(assets, replies, strict=True):
            data = "0x"+encode((r.value, r.size, int(r.ok)))
            assert rpc.send(dict(env.base, to=asset, data=data))["status"] == "0x1"
        for i, tag in enumerate(tags):
            count += 1
            x, y = replies[i], replies[1-i]
            reads = [i]
            if x.ok and x.size == 32 and x.value != 0:
                reads.append(1-i)
            net = n*997
            top, bottom = net*y.value, x.value*1000+net
            ok = len(reads) == 2 and y.ok and y.size == 32 and max(net, top, bottom) <= MAX
            output = "0x"+word(top//bottom) if ok else "0x"
            calls = env.send(owner, pool, tag+word(n)+tail, ok=ok, reply=output)
            for child, j in zip(calls, reads, strict=True):
                r = replies[j]
                assert not check_call(child, "STATICCALL", pool, assets[j], read, r.data(), r.ok)

    run(Reply(1000), Reply(2000), 100, tail="010203")
    for size in (0, 31, 33, 64):
        run(Reply(1, size), Reply(1000), 1)
    run(Reply(1, ok=False), Reply(1000), 1)
    for x, y, n in [
        (0, 1, 1), (1, MAX, 0), (1, 1, MAX//997+1),
        (1, MAX//997, 1), (1, MAX//997+1, 1),
        (MAX//1000+1, 1, 0), ((MAX-997)//1000, 2, 1), ((MAX-997)//1000+1, 2, 1),
    ]:
        run(Reply(x), Reply(y), n)
    return count


def controls(rpc, init, rt, distinct=False, quoted=False):
    env = TokenChain(rpc)
    owner, helper = rpc.call("eth_accounts")[:2]
    tag = lambda sig: rpc.keccak(sig.encode())[:10]
    sell, other = (tag(m+SIG) for m in METHODS)
    callbacks = [tag(q+QSIG) for q in QUOTES] if quoted else [other, other]
    callback_args = encode([0] if quoted else [0, 0])
    assets = [create(rpc, owner, peer(back, 4+len(callback_args)//2)) for back in callbacks]
    args = encode(assets)
    pool = create(rpc, owner, rt, init+bytes.fromhex(args))
    tx = dict(env.base, to=pool, data=sell+encode([100, 0]))
    static_observation(rpc, tx, helper, dict(mode="update", status=True, output="0x"), "guarded")
    for data, value in [("0x", 0), (sell[:-2], 0), (tx["data"][:-2], 0), (tx["data"], 1)]:
        execute(rpc, dict(tx, data=data, value=hex(value)), (False, "0x"))
    # Some compilers check only a minimum size for constructor arguments.
    abi = {}
    for name, payload, value in [("dirty", "ff"+args[2:], 0), ("short", args[:-2], 0),
                                 ("suffix", args+"00", 0), ("payable", args, 1)]:
        ok, reply = rpc.query(dict(env.base, data="0x"+init.hex()+payload, value=hex(value)))
        assert reply == ("0x"+rt.hex() if ok else "0x"), (name, ok, reply)
        assert name == "suffix" or not ok, name
        abi[name] = ok
    checks = {"constructor_accepts": abi}
    if distinct:
        # Keep rejected CREATEs outside the measured history. A single zero
        # or addresses differing in only the high bit still satisfy inequality.
        top = (1 << 160) - 1
        checks["rejected_creation_gas"] = {}
        for name, same in [("equal", assets[0]), ("both_zero", 0), ("both_max", top)]:
            tx = dict(env.base, data="0x"+init.hex()+encode([same, same]))
            receipt = execute(rpc, tx, (False, "0x"))
            checks["rejected_creation_gas"][name] = int(receipt["gasUsed"], 16)
            abi[name] = bool(int(receipt["status"], 16))
        for name, pair in [("first_zero", [0, assets[1]]), ("second_zero", [assets[0], 0]),
                           ("high_bit", [top, top ^ (1 << 159)])]:
            abi[name], reply = rpc.query(dict(env.base, data="0x"+init.hex()+encode(pair)))
            assert abi[name] and reply == "0x"+rt.hex()
    read = tag("balanceOf(address)")+word(pool)
    pull = tag("transferFrom(address,address,uint256)")+encode([owner, pool, 100])
    pay = tag("transfer(address,uint256)")+word(owner)
    count = 0

    def run(first=1000, last=1090, reserve=2000, minimum=0, fault=-1, value=1, size=32, fail=0, tail="", reverse=False):
        nonlocal count
        count += 1
        coins = assets[::-1] if reverse else assets
        for index, balances in enumerate(((first, last), (reserve, reserve))):
            stage = {0: 1, 3: 2, 2: 3} if index == 0 else {1: 1, 4: 3}
            config = (*balances, stage.get(fault, 0), value, size, fail)
            receipt = rpc.send(dict(env.base, to=coins[index], data="0x"+encode(config)))
            assert receipt["status"] == "0x1"
        net = (last-first)*997
        top, bottom = net*reserve, first*1000+net
        amount = top//bottom if bottom > 0 else 0
        ok = (fault < 0 and first > 0 and last >= first and max(net, top, bottom) <= MAX
              and amount > 0 and amount >= minimum)
        data = (other if reverse else sell)+encode([100, minimum])+tail
        calls = env.send(owner, pool, data, ok=ok)
        expected = fault+1 if fault >= 0 else 5 if ok else 4 if first else 1
        assert len(calls) == expected, (count, len(calls), expected)
        for i, frame in enumerate(calls):
            peer_addr = coins[(0, 1, 0, 0, 1)[i]]
            back = callbacks[assets.index(peer_addr)]
            args = (read, read, pull, read, pay+word(amount))[i]
            reply = "0x"+word((first, reserve, 1, last, 1)[i])
            if fault == i:
                reply = "0x"+(word(value)+"00"*32)[:size*2]
            nested, = check_call(frame, KINDS[i], pool, peer_addr, args, reply, not (fault == i and fail))
            assert not check_call(nested, KINDS[i], peer_addr, pool, back+callback_args, "0x", False)
        rpc.check([("eth_getStorageAt", [a, "0x6", "latest"], "0x"+word(int(ok)))
                   for a in assets], "transfer markers after settlement or rollback")

    run()  # observed credit 90 for nominal input 100
    if quoted:
        run(reverse=True)
        checks["checked_quotes"] = quote_controls(env, init, rt)
    run(tail="010203")
    run(minimum=MAX)
    run(first=0)
    run(reserve=0)
    run(last=999)
    run(last=1000+MAX//997+1)
    run(reserve=MAX//(90*997)+1)
    run(first=MAX//1000+1, last=MAX//1000+91)
    run(first=MAX//1000, last=MAX//1000+90)
    run(first=1, last=2, reserve=MAX//997)
    for i in range(5):
        for n in (0, 31, 33, 64):
            run(fault=i, size=n)
        run(fault=i, fail=1)
        if KINDS[i] == "CALL":
            for v in (0, 2):
                run(fault=i, value=v)
    return dict(checks, checked_swaps=count)


def tally(record):
    rows, costs = [], []
    for (method, ok, tx, _, _), gas in zip(record.history, record.cost, strict=True):
        if method == "fixture":
            continue
        n = minimum = "-"
        if method in METHODS:
            payload = tx["data"][10:]
            assert len(payload) == 128
            n, minimum = int(payload[:64], 16), int(payload[64:], 16)
        elif method in QUOTES:
            assert len(tx["data"]) == 74
            n = int(tx["data"][10:], 16)
        rows.append([method, n, minimum, "ok" if ok else "revert"])
        costs.append(gas)
    assert len(rows) == (20 if record.quotes else 11) and rows[0][0] == "create"
    assert record.refunds == [0, 0, 4800, 4800], record.refunds
    totals = [sum(g for g, r in zip(costs[1:], rows[1:], strict=True) if r[-1] == outcome)
              for outcome in ("ok", "revert")]
    if record.quotes:
        totals = [sum(g for g, r in zip(costs, rows, strict=True) if r[0] in group)
                  for group in (QUOTES, METHODS)] + totals
        rows.extend([[label, "-", "-", "all"] for label in ("quotes", "sells")])
    rows.extend([["calls", "-", "-", k] for k in ("ok", "revert", "all")])
    rows.append(["deploy+calls", "-", "-", "all"])
    return rows, [*costs, *totals, sum(costs[1:]), sum(costs)]


def tsv(rows):
    return "".join("\t".join(map(str, r))+"\n" for r in rows)


def measure(path, verify, distinct=False, quoted=False):
    versions = toolchain.activate()
    images, report = candidates(path, verify, distinct, quoted)
    report.update(tools=versions, hardfork="Cancun", images={})
    settings = [["image", "setting", "init_B", "runtime_B", "deploy", "success", "revert", "calls", "total"]]
    phase_rows = [["image", "method", *PHASES, "marketExecution"]]
    receipt_rows = [["method", "amount", "minimum", "status"]]
    best = {t: [] for t in TOOLS}
    common = {}
    for k, ((init, rt), labels) in enumerate(images.items()):
        name = f"v{k:02}"
        print(name, ", ".join(labels), flush=True)
        with TemporaryDirectory() as tmp, chain.anvil() as rpc:
            # Start the deployment history at nonce zero on an untouched chain.
            assert rpc.call("eth_blockNumber") == "0x0"
            for part, code in (("creation", init), ("runtime", rt)):
                (Path(tmp)/f"{part}.hex").write_text(code.hex())
            record = History(rpc, init, quoted)
            exercise(record, Path(tmp))
            fixtures = [g for h, g in zip(record.history, record.cost, strict=True) if h[0] == "fixture"]
            for key, value in dict(history=record.history, fixture_gas=fixtures,
                                   token_call_gas=record.children, refunds=record.refunds).items():
                expected = common.setdefault(key, value)
                assert len(value) == len(expected)
                for i, pair in enumerate(zip(expected, value, strict=True)):
                    assert pair[0] == pair[1], (name, key, i, pair)
            # Additional probes use new deployments, after the last measured receipt.
            tested = controls(rpc, init, rt, distinct or quoted, quoted)
        report["images"][name] = dict(creation_sha256=digest(init), runtime_sha256=digest(rt), **tested)
        rows, costs = tally(record)
        if k == 0:
            receipt_rows.extend(rows)
        receipt_rows[0].append(name)
        for row, gas in zip(receipt_rows[1:], costs, strict=True):
            row.append(gas)
        for label in labels:
            settings.append([name, label, len(init), len(rt), costs[0], *costs[-4:]])
            best[label.split("/")[0]].append(costs)
        for method in METHODS:
            parts = record.profile[method]
            phase_rows.append([name, method, *parts.values(), sum(parts.values())])
    report["history_sha256"] = digest(json.dumps(common.pop("history"), sort_keys=True).encode())
    report.update(common)
    minima = [receipt_rows[0][:4] + list(TOOLS)]
    for i, row in enumerate(receipt_rows[1:]):
        minima.append(row[:4]+[min(v[i] for v in best[t]) for t in TOOLS])
    return {"inputs.json": json.dumps(report, indent=2, sort_keys=True)+"\n",
            "settings.tsv": tsv(settings), "gas.tsv": tsv(receipt_rows),
            "minima.tsv": tsv(minima), "phases.tsv": tsv(phase_rows)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, help="verify this Fixed package instead of building one")
    contract_mode = parser.add_mutually_exclusive_group()
    contract_mode.add_argument("--distinct", action="store_true",
                               help="benchmark DistinctMarket and require unequal token addresses")
    contract_mode.add_argument("--quoted", action="store_true",
                               help="benchmark QuotedMarket with a mined quote before each attempted sale")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable assertions")
    out = RESULTS / "quoted_compilers" if args.quoted else RESULTS / "distinct_compilers" if args.distinct else OUT
    with TemporaryDirectory() as tmp:
        contract = QUOTED if args.quoted else DISTINCT if args.distinct else NAME
        path = args.package.resolve() if args.package else Path(tmp)/contract
        outputs = measure(path, bool(args.package), args.distinct, args.quoted)
    print(outputs["minima.tsv"], end="")
    for name, text in outputs.items():
        if args.write:
            out.mkdir(exist_ok=True, parents=True)
            (out / name).write_text(text)
        else:
            assert (out / name).read_text() == text, name


if __name__ == "__main__":
    main()
