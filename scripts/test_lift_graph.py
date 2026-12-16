"""Exercise shared arithmetic graphs. --anvil compares concrete PCs, stacks, memory and results."""
import argparse
from collections import Counter
from dataclasses import replace
from functools import lru_cache
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import bucket, generate, lift, lift_graph, lift_kernel, lift_remote, regions, three_math, three_pool


# Method, ABI signature, counts of (nodes, joins, branches, checked ops), kernel sequence.
AMP, D, Y = "amplifier", "invariantD", "solveY"
PRICE, TOKENS, ONE = "get_virtual_price", "calc_token_amount", "calc_withdraw_one_coin"
CASES = {
    PRICE: ("()", (70, 0, 0, 5), (AMP, D)),
    TOKENS: ("(uint256[3],bool)", (188, 2, 3, 15), (AMP, D, D)),
    ONE: ("(uint256,int128)", (349, 5, 8, 26), (AMP, D, Y, Y)),
}


ADD, SWAP = "add_liquidity", "exchange"
REMOVE, IMBALANCE, SINGLE = "remove_liquidity", "remove_liquidity_imbalance", "remove_liquidity_one_coin"
# Signature, nodes, joins, #reads, #calls, and event memory window.
WRITES = {
    ADD: ("(uint256[3],uint256)", 865, 12, 7, 7, 608, 256),
    SWAP: ("(int128,int128,uint256,uint256)", 522, 2, 2, 3, 0, 128),
    REMOVE: ("(uint256,uint256[3])", 226, 1, 1, 4, 608, 224),
    IMBALANCE: ("(uint256[3],uint256)", 507, 7, 1, 4, 608, 256),
    SINGLE: ("(uint256,int128,uint256)", 454, 6, 1, 2, 0, 64),
}


def relocated():
    """Place all method bodies and helpers at different PCs, including the two solver loops."""
    methods, events = three_pool.catalogue()
    image = generate.Image()
    image.emit("0 " * 47)
    three_pool.generate_body(image, methods, events)
    # A different order makes simple offset correction insufficient.
    three_math.emit_y(image)
    three_math.emit_quote(image)
    three_math.emit_d(image)
    three_math.emit_ramp(image)
    return bucket.fixed_link(image, methods, mode="high")[0]


def catalogue(code):
    """Use only public wire selectors, dispatcher bytes and the guard at each entry."""
    methods, _ = three_pool.catalogue()
    landings, targets, starts = {}, {}, {}
    for name, (tag, argc, _) in methods.items():
        key = bucket.branch(tag, 0)[:8]
        pos = code.index(key)
        pc = int.from_bytes(code[pos+8:pos+10], "big")
        landings[tag] = pc
        if tag % 256 == 0:
            assert code[pc:pc+8] == bytes.fromhex("5b60043610603857")
            pc += 8
        targets[tag] = pc
        guard = b"\x5b\x50\x34"
        if argc:
            guard += generate.push(4 + argc * 32) + b"\x36\x10\x17"
        guard += b"\x60\x38\x57"
        assert code.startswith(guard, pc), (name, pc)
        starts[name] = pc + len(guard)
    for mode in bucket.MODES:
        for compact in (True, False):
            head = bucket.prefix(landings, None, mode, gate=True, sized_arms=True, compact_tail=compact)
            if code.startswith(head):
                return methods, targets, starts, mode
    raise ValueError("unrecognized dispatcher")


def locate(code):
    return catalogue(code)[2]


def kernels(code):
    k = {solver.pc: (solver.name, solver.arity) for solver in lift_kernel.solvers(code)}
    k[lift_kernel.amplification(code)[0]] = (AMP, 5)
    return k


def refuse(thunk):
    try:
        thunk()
    except ValueError:
        return
    raise AssertionError("expected graph rejection")


def controls():
    # Dynamic destinations, loops, fake JUMPDESTs inside PUSH data and malformed stack effects.
    for body in ("50", "90", "51", "01", "7f42", "6020", "5b5f56", "60605f52",
                 "605b600156", "5f3556", "6003602152", "5f5f55", "5f5f52", "5f5f5d00"):
        refuse(lambda: lift_graph.lift(bytes.fromhex(body), 0))
    for start in (None, -1, 500):
        refuse(lambda: lift_graph.lift(b"\x00", start))
    # A compact diamond chain with far too many syntactic paths to enumerate.
    image = generate.Image()
    for i in range(45):
        image.emit(f"4 LOAD @j{i} JUMPI 0 POP j{i}: DEST")
    image.emit("0 0 STORE 32 0 RETURN")
    code = image.link()
    graph = lift_graph.lift(code, 0)
    assert len(graph.joins) == 45
    assert graph.lean("Query").count("let g") == 45
    assert graph.lean("Remote").count("let g") == 45
    refuse(lambda: lift_graph.lift(code, 0, fuel=len(graph.nodes)-1))
    refuse(lambda: graph.lean("Remote.Sequence"))
    # A symbolic scratch address must be checked for alignment during replay.
    scratch = lift_graph.lift(bytes.fromhex("5f5f35525f5160205ff3"), 0)
    assert ".mstore (.op (.next .zero) (.mload " in scratch.lean("Remote")
    refuse(lambda: scratch.lean("Remote.Sequence"))
    # Distinct callers through the same helper have distinct returns.
    image = generate.Image()
    image.emit("@a @f JUMP a: DEST @b @f JUMP b: DEST 32 0 RETURN f: DEST JUMP")
    dual = lift_graph.lift(image.link(), 0)
    returns = [dual.nodes[n.edges[0]].pc for n in dual.nodes if n.pc == image.labels["f"] + 1]
    assert sorted(returns) == [image.labels["a"], image.labels["b"]]


def retest(code, graph, ks):
    entry = graph.nodes[graph.entry].pc

    def patch(pc, v):
        altered = bytearray(code)
        altered[pc] = v
        refuse(lambda: lift_graph.lift(altered, entry, kernels=ks))

    read = next(n for n in graph.nodes if n.kind == "invoke")
    patch(read.pc+1, 0xf1)  # STATICCALL changed into CALL
    patch(read.pc+8, 31)    # require 31 return bytes
    calc = next(n for n in graph.nodes if n.kind == "calc")
    patch(graph.nodes[calc.edges[0]].pc-1, 0xfe)
    for k in (n for n in graph.nodes if n.kind == "kernel"):
        for invalid in (("name extra", k.args[2]), (k.args[0], len(k.stack))):
            refuse(lambda: lift_graph.lift(code, entry, kernels={**ks, k.pc:invalid}))
    # Changing only an immediate can produce another valid graph. The old graph
    # must not silently match this different image, even with the same layout.
    changed = bytearray(code)
    changed[read.pc-1] = 0xfe
    refuse(lambda: lift_graph.lift(changed, entry, kernels=ks))
    immediate = next(n for n in graph.nodes if n.kind == "next" and n.args == ("(.push 1 9)",))
    changed = bytearray(code)
    changed[immediate.pc+1] = 8
    other = lift_graph.lift(changed, entry, kernels=ks)
    assert other.lean("Remote") != graph.lean("Remote")
    refuse(lambda: graph.lean("Query"))
    refuse(lambda: graph.lean("Remote.Sequence"))


def graphs(code):
    starts, ks = locate(code), kernels(code)
    result = {}
    for name, (_, expected, calls) in CASES.items():
        g = lift_graph.lift(code, starts[name], kernels=ks)
        count = Counter(n.kind for n in g.nodes)
        assert (len(g.nodes), len(g.joins), count["branch"], count["calc"]) == expected
        assert count["invoke"] == 1
        assert tuple(n.args[0] for n in reversed(g.nodes) if n.kind == "kernel") == calls
        assert all(e < i for i,n in enumerate(g.nodes) for e in n.edges)
        term = g.lean("Remote")
        assert term.count(".kernel ") == len(calls)
        assert term.count(".calc .") == count["calc"]
        assert term.count("let g") == len(g.joins)
        if name == ONE:
            assert {n.args for n in g.nodes if n.kind == "word"} >= {(19,), (20,)}
            assert term.count(".boundedLoad 20 ") == 2
            assert g.lean("Remote", bound_loads=False) == term.replace(".boundedLoad 20 ", ".mload ")
            assert sum(n.kind == "mload" and n.stack[-1] is None for n in g.nodes) == 2
        retest(code, g, ks)
        result[name] = g
    # Validate compatibility independently of the graph renderer.
    a = starts["A"]
    assert lift_graph.lift(code, a, kernels=ks).lean("Query") == lift.trace(code, a, kernels=ks, query=True)
    for name, writes in (("admin_balances", False), ("donate_admin_fees", True)):
        pc = starts[name]
        g = lift_graph.lift(code, pc, effects=writes, arithmetic=False)
        assert g.lean("Remote") == lift_remote.trace(code, pc, effects=writes)
    pc = starts["withdraw_admin_fees"]
    g = lift_graph.lift(code, pc, effects=True, arithmetic=False)
    term = g.lean("Remote.Sequence")
    assert term.count(".move ") == 3 and term.count(".invoke ") == 3
    assert len(term) < len(lift_remote.trace(code, pc, effects=True, mixed=True, fuel=4096)) // 2
    for name, (_, size, joins, reads, moves, off, length) in WRITES.items():
        pc = starts[name]
        g = lift_graph.lift(code, pc, kernels=ks, effects=True)
        count = Counter(n.kind for n in g.nodes)
        assert (len(g.nodes), len(g.joins), count["invoke"], count["move"]) == (size,joins,reads,moves)
        assert count["reason"] == count["log"] == count["done"] == 1
        event = next(n for n in g.nodes if n.kind == "log")
        assert event.stack[-2:] == (length,off) and event.args == (2,)
        tail = event
        for kind in ("next", "go", "next", "done"):
            tail = g.nodes[tail.edges[0]]
            assert tail.kind == kind
        reason = next(n for n in g.nodes if n.kind == "reason")
        assert reason.stack[-2:] in ((100,28), (132,28))
        term = g.lean("Remote.Sequence")
        if name == SINGLE:
            assert term.count(".boundedLoad 20 ") == 2
            assert g.lean("Remote.Sequence",bound_loads=False) == term.replace(".boundedLoad 20 ", ".mload ")
        assert term.count(".move ") == moves and term.count(".invoke ") == reads
        assert term.count("let g") == joins
        refuse(lambda: g.lean("Remote"))
        for node in (event, reason, next(n for n in g.nodes if n.kind == "move")):
            wrong = code[:node.pc] + b"\xfe" + code[node.pc+1:]
            refuse(lambda: lift_graph.lift(wrong, pc, kernels=ks, effects=True))
        result[name] = g
    return result


def history(code):
    """A fresh five-CREATE setup on an independent local chain for each runtime."""
    from experiment.curve import bench
    with bench.anvil("--steps-tracing") as node:
        read, digest = bench.bytecode, bench.keccak256
        try:
            bench.keccak256 = lru_cache(None)(lambda b:bytes.fromhex(node.rpc("web3_sha3", "0x"+b.hex())[2:]))
            if code is None:
                pool, coins, lp, _ = bench.setup(node, "baseline")
            else:
                files = {"pool.init":"0x"+three_pool.creation(code).hex(), "pool.runtime":"0x"+code.hex()}
                bench.bytecode = lambda n: files[n] if n in files else read(n)
                pool, coins, lp, _ = bench.setup(node, "pool")
            units = bench.UNIT
            whole = units[0]
            rows = []

            previous = bench.observe(node, pool, coins, lp)

            def test(name, args=(), ok=True, *, earlier=None):
                nonlocal previous
                payload = bench.data(name+(CASES if name in CASES else WRITES)[name][0], *args)
                receipt = node.tx(pool, payload, success=ok)
                after = bench.observe(node, pool, coins, lp)
                if name in CASES or not ok:
                    assert not receipt["logs"] and after == previous
                previous = after
                wire = node.rpc("debug_traceTransaction", receipt["transactionHash"], {"tracer":"callTracer"})
                assert ("error" in wire) == (not ok)
                if code is None:
                    trace = {"failed":not ok, "returnValue":wire.get("output","0x")}
                else:
                    trace = node.rpc("debug_traceTransaction", receipt["transactionHash"],
                                     {"disableMemory":True, "disableStorage":True})
                    assert trace["failed"] == (not ok)
                    trace["structLogs"] = [(r["pc"], r["op"], tuple(int(x,16) for x in r["stack"]))
                                           for r in trace["structLogs"] if r["depth"] == 1]
                if name in CASES:
                    assert trace["returnValue"] == ("0x" if not ok else node.call(pool, payload))
                trace["calls"] = bench.normalized(wire)["calls"]
                if code is None:
                    # Vyper uses the identity precompile for memory copies.
                    calls = []
                    for sub in trace["calls"]:
                        if int(sub["to"],16) == 4:
                            assert sub["input"] == sub["output"] and sub.get("value", "0x0") == "0x0"
                            assert not sub["calls"] and "error" not in sub
                        else:
                            calls.append(sub)
                    trace["calls"] = calls
                # A few invalid indices are rejected before the first token
                # access, unlike the historic runtime. Keep the discrepancy
                # explicit and check the omitted call rather than ignoring it.
                if earlier:
                    assert not ok
                    to, data = earlier
                    if code is None:
                        sub, = trace["calls"]
                        assert sub["to"] == to and sub["input"] == data and not sub["calls"]
                        assert sub["type"] == ("STATICCALL" if to == lp else "CALL")
                    else:
                        assert not trace["calls"]
                trace["earlier"] = earlier
                trace["pool"] = pool
                trace["events"] = [{k:entry[k] for k in ("address", "topics", "data")} for entry in receipt["logs"]]
                # Historical and lifted pools use different storage layouts.
                # Compare getters across versions, and full storage roots for
                # unchanged state and rollback inside each version above.
                trace["state"] = {**after, "roots":after["roots"][1:],
                                  "public":{k:node.read(pool,k+"()") for k in three_pool.SCALARS},
                                  "coins":[node.read(pool,"coins(uint256)",i) for i in range(3)]}
                rows.append((name, trace))

            supply = lp, bench.data("totalSupply()")
            test(PRICE, (), False)
            test(IMBALANCE, (1,0,0,bench.MAX), False)
            test(ADD, (1, 0, 0, 0), False)
            test(ADD, (*((10**6+i*1337)*u for i,u in enumerate(units)), 0))
            test(PRICE)
            test(TOKENS, (1, 0, 0, 2), False)
            for direction in (0, 1):
                test(TOKENS, (1000*whole, 3*units[1], 0, direction))
                test(TOKENS, (bench.MAX, 0, 0, direction), False)
            for j in range(3):
                test(ONE, (2000*whole, j))
            test(ONE, (1,3), False, earlier=supply)
            test(ONE, (bench.MAX,0), False)
            test(ADD, (1200*whole, 0, 0, bench.MAX), False)
            test(ADD, (1200*whole, 0, 0, 1))
            test(ADD, (0, units[1], units[2], 1))
            transfer = bench.data("transferFrom(address,address,uint256)", node.sender, pool, units[1])
            test(SWAP, (1, 1, units[1], 0), False, earlier=(coins[1],transfer))
            for i in range(3):
                dx, j = 123*units[i], (i+1)%3
                test(SWAP, (i, j, dx, bench.MAX), False)
                test(SWAP, (i, j, dx, 1))
            test(REMOVE, (1000*whole, 0, 0, bench.MAX), False)
            test(REMOVE, (1000*whole, 0, 0, 0))
            test(IMBALANCE, (0, 0, 0, bench.MAX), False)
            test(IMBALANCE, (0, 700*units[1], 0, 0), False)
            test(IMBALANCE, (0, 700*units[1], 0, bench.MAX))
            test(IMBALANCE, (whole, 0, units[2], bench.MAX))
            test(SINGLE, (whole, 3, 0), False, earlier=supply)
            test(SINGLE, (whole, 0, bench.MAX), False)
            for i in range(3):
                test(SINGLE, (2000*whole, i, 1))
            return rows
        finally:
            bench.bytecode, bench.keccak256 = read, digest


def verify_trace(graph, trace):
    """Check the actual outer frame at each node. Kernels are cut points:
    only their entry, continuation, stack suffix and outcome are checked.
    """
    log = trace["structLogs"]
    def words(i):
        return log[i][2]
    n = graph.entry
    index = next(i for i,row in enumerate(log) if row[0] == graph.nodes[n].pc)
    seen, memory = set(), {}
    calls = iter(trace["calls"])
    events = []

    def window(off, size):
        blob = b"".join(memory.get(k, 0).to_bytes(32, "big") for k in range(0,off+size,32))
        return "0x" + blob[off:off+size].hex()

    while True:
        op = graph.nodes[n]
        stack = words(index)
        assert log[index][0] == op.pc, (log[index], op)
        assert len(op.stack) == len(stack)
        assert all(k is None or k == actual for k,actual in zip(op.stack,stack))
        seen.add(n)
        if op.kind == "done":
            assert not trace["failed"] and trace["returnValue"] == "0x"
            assert [r[1] for r in log[index:]] == ["PUSH0", "PUSH0", "TSTORE", "STOP"]
            break
        if op.kind == "reason":
            assert trace["failed"] and index == len(log)-1 and log[index][1] == "REVERT"
            assert trace["returnValue"] == window(stack[-1], stack[-2])
            assert trace["returnValue"].startswith("0x08c379a0")
            break
        if op.kind == "log":
            k, = op.args
            assert log[index][1] == f"LOG{k}"
            topics = [f"0x{v:064x}" for v in stack[:-2][::-1][:k]]
            events.append(dict(address=trace["pool"], topics=topics, data=window(stack[-1], stack[-2])))
        if op.kind == "reply":
            assert not trace["failed"] and index == len(log)-1
            assert trace["returnValue"] == "0x"+memory[0].to_bytes(32, "big").hex()
            break
        if op.kind == "revert":
            assert trace["failed"] and index == len(log)-4 and log[-1][1] == "REVERT"
            break
        next_id = op.edges[int(op.kind == "branch" and stack[-2] != 0)]
        pc = graph.nodes[next_id].pc
        index += 1
        if op.kind == "calc":
            name, reject = op.args
            y, x = stack[-2:]
            out = {"sub": x-y, "add": x+y, "mul": x*y, "div": x//y if y else -1}[name]
            while log[index][1] != "JUMPI":
                index += 1
            index += 1
            if not 0 <= out < 2**256:
                assert log[index][0] == reject and trace["failed"] and index == len(log)-4
                break
            assert words(index) == stack[:-2]+(out,)
        elif op.kind in ("kernel", "invoke", "move"):
            internal = op.kind == "kernel"
            move = op.kind == "move"
            removed = op.args[-1]+1 if internal else (7 + (op.args[0] != ".strict") if move else 6)
            if not internal:
                sub = next(calls)
                assert sub["type"] == log[index][1] == ("CALL" if move else "STATICCALL")
                assert int(sub["to"],16) == stack[-1]
                assert sub["input"] == window(stack[-2-int(move)], stack[-3-int(move)])
                response = bytes.fromhex(sub.get("output","0x")[2:])
                if response:
                    assert len(response) == 32
                    memory[0] = int.from_bytes(response, "big")
            assert stack[-removed] == op.args[2 if move else 1] == pc
            while log[index][0] != pc:
                index += 1
            if move:
                assert words(index) == stack[:-removed]
            else:
                assert words(index)[:-1] == stack[:-removed]
                if not internal:
                    assert words(index)[-1] == memory[0]
        elif op.kind in ("word", "mstore"):
            assert stack[-1] % 32 == 0
            if op.kind == "word":
                assert stack[-1] == 32 * op.args[0]
            memory[stack[-1]] = stack[-2]
            assert words(index) == stack[:-2]
        elif op.kind == "mload":
            assert stack[-1] % 32 == 0
            assert words(index) == stack[:-1]+(memory.get(stack[-1], 0),)
        elif op.kind in ("shl", "mul"):
            y, x = stack[-2:]
            out = (y << x if x < 256 else 0) if op.kind == "shl" else y*x
            assert words(index) == stack[:-2]+(out % 2**256,)
        n = next_id
    assert not list(calls)
    assert events == [e for e in trace["events"] if e["address"] == trace["pool"]]
    return seen


def compare(code, paths, reference):
    coverage = {name:set() for name in paths}
    for (name, trace), (other, original) in zip(history(code), reference, strict=True):
        assert name == other and (trace["failed"], trace["returnValue"]) == (original["failed"], original["returnValue"])
        for key in ("events", "state", "earlier"):
            assert trace[key] == original[key], (name, key, trace[key], original[key])
        if not trace["earlier"]:
            assert trace["calls"] == original["calls"], (name, trace["calls"], original["calls"])
        visited = verify_trace(paths[name], trace)
        coverage[name].update(visited)
        if name in CASES and not trace["failed"]:
            # A changed continuation and a different arithmetic operator
            # must both invalidate the correspondence with the actual trace.
            g = paths[name]
            for kind in ("kernel", "calc"):
                nodes = list(g.nodes)
                node = next(i for i in visited if nodes[i].kind == kind and
                            (kind == "kernel" or nodes[i].args[0] == "mul"))
                a = nodes[node].args
                altered = (a[0], 0, a[2]) if kind == "kernel" else ("div", a[1])
                nodes[node] = replace(nodes[node], args=altered)
                try:
                    verify_trace(lift_graph.Graph(tuple(nodes)), trace)
                except AssertionError:
                    pass
                else:
                    raise AssertionError(f"accepted wrong {kind}")
    # Only collect(0), collect(1), collect(2) have infeasible alternatives.
    # All three go through DUP1 PUSH1 2 EQ PUSH2 target JUMPI. Retain
    # both branches in the hints, and independently account for omissions.
    for name, seen in coverage.items():
        nodes = paths[name].nodes
        if name != ADD:
            assert len(seen) == len(nodes), (name, len(seen), len(nodes))
            continue
        fixed = set()
        for i in seen:
            step = nodes[i]
            if any(e not in seen for e in step.edges):
                pc = step.pc
                assert code[pc-7:pc-2] == bytes.fromhex("8060021461") and step.kind == "branch"
                coin = step.stack[-3]
                assert coin in (0,1,2) and step.edges[int(coin == 2)] in seen
                fixed.add(coin)
        assert fixed == {0,1,2} and len(nodes) - len(seen) == 190
    missing = [name for name,row in reference if row["earlier"]]
    assert missing == [ONE, SWAP, SINGLE]
    print("Anvil", len(code), "bytes:", len(reference), "traces,", sum(map(len,coverage.values())),
          "nodes visited, 190 constant-index alternatives. Earlier refusals:", *missing)


def altered(graph, kind, edit):
    nodes = list(graph.nodes)
    i = next(i for i in reversed(range(len(nodes))) if nodes[i].kind == kind)
    nodes[i] = replace(nodes[i], args=edit(*nodes[i].args))
    return lift_graph.Graph(tuple(nodes))


def replay_source(code, paths, move):
    """Prove byte checks on the selected graphs and their negative controls.

    The alternate image has no module or supplied symbol table. Discover
    and check the new D/y/amplification offsets before checking any graph.
    """
    ns = "FormalEVM.GraphRelocated" if move else "FormalEVM.ThreePool"
    sections = ["""import FormalEVM.IR.Auto.Remote.Table
import FormalEVM.IR.Auto.Remote.Sequence.Table
import FormalEVM.ThreePool.KernelHints
import FormalEVM.ThreePool.Entry
"""]
    methods, targets, starts, mode = catalogue(code)
    if move:
        inv, y = lift_kernel.solvers(code)
        ramp, live, up, reject = lift_kernel.amplification(code)
        assert ramp > min(inv.pc, y.pc) and reject == inv.reject
        anchors = {"getD":inv.pc, "getD.init":inv.start, "solveY":y.pc, "reject":reject}
        text = three_math.binding(ns, anchors, window=True, runtime=code)
        pcs = [targets[tag] for tag,_,_ in methods.values()]
        rows = ", ".join(f"⟨{tag}, {targets[tag]}⟩" for tag,_,_ in methods.values())
        key = f".divisor {mode}" if type(mode) is int else "." + mode
        entry = bucket.fixed_entry(methods, pcs, "ThreePool", route="plan")
        amp = lift_kernel.Kernel(AMP, ramp, reject, 5, 25,
                                 "DSL.ThreePool.Math.ramp", "ThreePool.Math.runRamp", "checkTime")
        sections.extend([text[text.index("namespace "):], f"""
namespace {ns}
open IR.Auto.FrameProof ThreePool.Math EVM IR DSL.Fixed
set_option maxHeartbeats 80000000
set_option maxRecDepth 64000
def plan : Bucket.Plan := {{ mode := {key}, methods := [{rows}], fallback := none }}
{entry}
theorem checkTime : checkRamp code {ramp} {live} {up} {reject} = true := by
  verify_regions destinations from regionStart using
    checkRamp, Ramp.liveCheck, IR.Checked.label, IR.Checked.fork, IR.Checked.finish
{amp.declaration()}
{inv.declaration()}
{y.declaration()}
end {ns}
"""])
    sections.append(f"""namespace {ns}.GraphTests
open IR.Auto.FrameProof EVM
set_option maxHeartbeats 32000000
set_option maxRecDepth 64000
""")
    checks = []
    rules = ["destinations", "Remote.fast_eq", "Remote.cached_eq", "Remote.Sequence.cached_eq"]
    if not move:
        rules.append("Remote.Sequence.fast_eq")
        # Require the imported baseline to be precisely the input to the lifter,
        # including its dead bytes and methods outside the chosen subgraph.
        literal = regions.image(code, min(kernels(code))).split("theorem regionStart")[0]
        sections.append(f"namespace Image\n{literal}end Image")

    def check(name, graph, ok, profile="Remote", *, method=None):
        pc = graph.nodes[graph.entry].pc
        sections.append(f"def {name} : {profile}.Trace := {graph.lean(profile)}")
        if method:
            # The control flow starts at the wire selector. Both the ABI
            # size gate and (on writes) lock acquisition must be present.
            _, argc, view = methods[method]
            assert view == (profile == "Remote")
            signature = method + (CASES | WRITES)[method][0]
            prefix = "Remote.validate" if view else "Remote.Sequence.check"
            tr = f"(true, {name})" if view else name
            goal = f'{prefix} code plan (jumpdests code) (methodID "{signature}") {4+32*argc} {tr}'
        else:
            goal = f"{name}.check code (jumpdests code) {pc}"
        checks.append(f"{goal} = {str(ok).lower()}")

    g = paths[PRICE]
    check("virtualPrice", g, True, method=PRICE)
    check("tokenAmount", paths[TOKENS], True, method=TOKENS)
    check("withdrawOne", paths[ONE], True, method=ONE)
    nodes = list(paths[TOKENS].nodes)
    i = next(i for i, n in enumerate(nodes) if n.kind == "branch")
    nodes[i] = replace(nodes[i], edges=nodes[i].edges[::-1])
    check("swappedArms", lift_graph.Graph(tuple(nodes)), False)
    check("badFormula", altered(g, "calc", lambda op, bad: ("sub" if op == "mul" else "mul", bad)), False)
    check("wrongSolver", altered(g, "kernel", lambda _, ret, n: (Y,ret,n)), False)
    check("badResume", altered(g, "kernel", lambda k, _, n: (k,0,n)), False)
    # A *valid* new graph from a different slot must fail on the old bytes.
    slot = next(n.pc+1 for n in g.nodes if n.kind == "next" and n.args == ("(.push 1 9)",))
    other = code[:slot] + b"\x08" + code[slot+1:]
    check("otherSlot", lift_graph.lift(other, locate(other)[PRICE], kernels=kernels(other)), False)
    for name in WRITES:
        check(name, paths[name], True, "Remote.Sequence", method=name)
    if not move:
        # Confirm a different signature or ABI size cannot select the same proof.
        checks.extend([
            'Remote.validate code plan (jumpdests code) (methodID "get_virtual_price()") 36 (true, virtualPrice) = false',
            'Remote.validate code plan (jumpdests code) (methodID "A()") 4 (true, virtualPrice) = false',
        ])
        # Changing LOG arity and replacing the reason with a plain revert
        # are both well-typed traces. Neither matches this image.
        check("wrongTopics", altered(paths[SINGLE], "log", lambda _: (3,)), False, "Remote.Sequence")
        nodes = tuple(replace(n, kind="revert") if n.kind == "reason" else n
                      for n in paths[REMOVE].nodes)
        check("wrongReason", lift_graph.Graph(nodes), False, "Remote.Sequence")
        start = starts["withdraw_admin_fees"]
        seq = lift_graph.lift(code, start, effects=True, arithmetic=False)
        check("mixed", seq, True, "Remote.Sequence")
        strict = altered(seq, "move", lambda _, bad, ret: (".strict",bad,ret))
        check("wrongAck", strict, False, "Remote.Sequence")
        full = lift_remote.trace(code, start, effects=True, mixed=True, fuel=4096)
        sections.append(f"example : mixed = ({full} : Remote.Sequence.Trace) := by rfl")
    # One kernel reduction per image lets sibling checks share reductions
    # for each cursor page, jump table and callee image comparison.
    goals = " ∧\n    ".join(checks)
    image = "" if move else "code = Image.code ∧ "
    evidence = "" if move else "rfl, "
    sections.append(f"""theorem checked :
    {image}IR.FixedEntry.Checked code plan DSL.ThreePool.abi.methods rows ∧
    {goals} := by
  refine ⟨{evidence}entries, ?_⟩
  simp only [{", ".join(rules)}]
  decide +kernel
#print axioms checked
end {ns}.GraphTests""")
    return "\n".join(sections), {f"{ns}.GraphTests.checked"}, len(checks)


def replay(sources):
    import re
    import subprocess
    from tempfile import TemporaryDirectory
    import verify

    subprocess.run(["lake", "build", "FormalEVM.IR.Auto.Remote.Table",
                    "FormalEVM.IR.Auto.Remote.Sequence.Table", "FormalEVM.ThreePool.KernelHints",
                    "FormalEVM.ThreePool.Entry"],
                   cwd=ROOT, check=True)
    verify.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=verify.WORK) as folder:
        env = verify.environment(folder)

        def run(*cmd):
            p = subprocess.run(cmd, cwd=ROOT, env=env, text=True, capture_output=True)
            if p.returncode:
                raise RuntimeError(p.stdout + p.stderr)
            return p.stdout

        for mod, (source, expected, count) in sources.items():
            src = Path(folder) / (mod+".lean")
            src.write_text(source)
            checked = run("lean", "--trust=0", f"--root={folder}", "-o", src.with_suffix(".olean"), src)
            found = set()
            for name, axioms in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", checked, re.M):
                if set(axioms.split(", ")) - verify.ALLOWED:
                    raise RuntimeError(f"unexpected axioms in {name}: {axioms}")
                found.add(name)
            if expected != found:
                raise RuntimeError(f"unexpected graph theorem set {expected ^ found}\n{checked[:1000]}")
            if f"replaying {mod}" not in run("leanchecker", "-v", mod).splitlines():
                raise RuntimeError(f"missing replay of {mod}")
            print(f"Lean replayed {count} graph checks on {mod}.")


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--replay", action="store_true", help="Lean-check baseline and relocated byte hints")
    p.add_argument("--anvil", action="store_true")
    p.add_argument("--view", type=Path, help="Also test a linked update package.")
    args = p.parse_args()
    controls()
    candidates = [three_pool.runtime()[0], relocated()]
    if args.view:
        candidates.append(bytes.fromhex((args.view/"runtime.hex").read_text()))
    ref = history(None) if args.anvil else None
    probes = {}
    for index, code in enumerate(candidates):
        paths = graphs(code)
        refuse(lambda: catalogue(bytes((code[0] ^ 1,)) + code[1:]))
        print(len(code), "bytes,", {name:g.nodes[g.entry].pc for name,g in paths.items()})
        if args.anvil:
            compare(code, paths, ref)
        if args.replay and index < 2:
            probes["RelocatedGraph" if index else "BaselineGraph"] = replay_source(code, paths, index == 1)
    if args.replay:
        replay(probes)


if __name__ == "__main__":
    main()
