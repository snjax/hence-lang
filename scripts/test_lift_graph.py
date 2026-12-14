"""Exercise shared arithmetic graphs. --anvil compares concrete PCs, stacks, memory and results."""
import argparse
from collections import Counter
from dataclasses import replace
from functools import lru_cache
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import bucket, generate, lift, lift_graph, lift_kernel, lift_remote, three_math, three_pool


# Method, ABI signature, counts of (nodes, joins, branches, checked ops), kernel sequence.
AMP, D, Y = "amplifier", "invariantD", "solveY"
PRICE, TOKENS, ONE = "get_virtual_price", "calc_token_amount", "calc_withdraw_one_coin"
CASES = {
    PRICE: ("()", (70, 0, 0, 5), (AMP, D)),
    TOKENS: ("(uint256[3],bool)", (188, 2, 3, 15), (AMP, D, D)),
    ONE: ("(uint256,int128)", (349, 5, 8, 26), (AMP, D, Y, Y)),
}


def relocated():
    """Place all method bodies and helpers at different PCs, including the two solver loops."""
    methods, events = three_pool.catalogue()
    mode = "high"
    targets = {tag: 0 for tag, _, _ in methods.values()}
    n = len(bucket.prefix(targets, None, mode, gate=True))
    image = generate.Image()
    image.emit("0 " * 56 + "reject: " + "0 " * (n-56+47))
    three_pool.generate_body(image, methods, events)
    # A different order makes simple offset correction insufficient.
    three_math.emit_y(image)
    three_math.emit_quote(image)
    three_math.emit_d(image)
    three_math.emit_ramp(image)
    data = image.link()
    targets = {tag:image.labels[name] for name,(tag,_,_) in methods.items()}
    return bucket.prefix(targets, None, mode, gate=True) + data[n:]


def locate(code):
    """Use only public wire selectors, dispatcher bytes and the guard at each entry."""
    methods, _ = three_pool.catalogue()
    targets, starts = {}, {}
    for name, (tag, argc, _) in methods.items():
        key = bucket.branch(tag, 0)[:8]
        pos = code.index(key)
        pc = int.from_bytes(code[pos+8:pos+10], "big")
        targets[tag] = pc
        guard = b"\x5b\x50\x34"
        if argc:
            guard += generate.push(4 + argc * 32) + b"\x36\x10\x17"
        guard += b"\x60\x38\x57"
        assert code.startswith(guard, pc), (name, pc)
        starts[name] = pc + len(guard)
    assert any(code.startswith(bucket.prefix(targets, None, mode, gate=True)) for mode in bucket.MODES)
    return starts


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
    return result


def history(code):
    """A fresh five-CREATE setup on an independent local chain for each runtime."""
    from experiment.curve import bench
    with bench.anvil("--steps-tracing") as node:
        read, digest = bench.bytecode, bench.keccak256
        try:
            bench.keccak256 = lru_cache(None)(lambda b:bytes.fromhex(node.rpc("web3_sha3", "0x"+b.hex())[2:]))
            if code is None:
                pool, *_ = bench.setup(node, "baseline")
            else:
                files = {"pool.init":"0x"+three_pool.creation(code).hex(), "pool.runtime":"0x"+code.hex()}
                bench.bytecode = lambda n: files[n] if n in files else read(n)
                pool, *_ = bench.setup(node, "pool")
            units = bench.UNIT
            whole = units[0]
            rows = []

            def test(name, args=(), ok=True):
                payload = bench.data(name+CASES[name][0], *args)
                receipt = node.tx(pool, payload, success=ok)
                assert not receipt["logs"]
                trace = node.rpc("debug_traceTransaction", receipt["transactionHash"],
                                 {"disableMemory":True, "disableStorage":True})
                assert trace["failed"] == (not ok)
                assert trace["returnValue"] == ("0x" if not ok else node.call(pool, payload))
                rows.append((name, trace))

            test(PRICE, (), False)
            node.tx(pool, bench.data("add_liquidity(uint256[3],uint256)",
                                    *((10**6+i*1337)*u for i,u in enumerate(units)), 0))
            test(PRICE)
            test(TOKENS, (1, 0, 0, 2), False)
            for direction in (0, 1):
                test(TOKENS, (1000*whole, 3*units[1], 0, direction))
                test(TOKENS, (bench.MAX, 0, 0, direction), False)
            for j in range(3):
                test(ONE, (2000*whole, j))
            test(ONE, (1,3), False)
            test(ONE, (bench.MAX,0), False)
            return rows
        finally:
            bench.bytecode, bench.keccak256 = read, digest


def verify_trace(graph, trace):
    """Check the actual outer frame at each node. Kernels are cut points:
    only their entry, continuation, stack suffix and outcome are checked.
    """
    log = [step for step in trace["structLogs"] if step["depth"] == 1]
    def words(i):
        return tuple(int(x,16) for x in log[i]["stack"])
    n = graph.entry
    index = next(i for i,row in enumerate(log) if row["pc"] == graph.nodes[n].pc)
    seen, memory = set(), {}
    while True:
        op = graph.nodes[n]
        stack = words(index)
        assert log[index]["pc"] == op.pc, (log[index], op)
        assert len(op.stack) == len(stack)
        assert all(k is None or k == actual for k,actual in zip(op.stack,stack))
        seen.add(n)
        if op.kind == "reply":
            assert not trace["failed"] and index == len(log)-1
            assert trace["returnValue"] == "0x"+memory[0].to_bytes(32, "big").hex()
            break
        if op.kind == "revert":
            assert trace["failed"] and index == len(log)-4 and log[-1]["op"] == "REVERT"
            break
        next_id = op.edges[int(op.kind == "branch" and stack[-2] != 0)]
        pc = graph.nodes[next_id].pc
        index += 1
        if op.kind == "calc":
            name, reject = op.args
            y, x = stack[-2:]
            out = {"sub": x-y, "add": x+y, "mul": x*y, "div": x//y if y else -1}[name]
            while log[index]["op"] != "JUMPI":
                index += 1
            index += 1
            if not 0 <= out < 2**256:
                assert log[index]["pc"] == reject and trace["failed"] and index == len(log)-4
                break
            assert words(index) == stack[:-2]+(out,)
        elif op.kind in ("kernel", "invoke"):
            removed = op.args[-1]+1 if op.kind == "kernel" else 6
            if op.kind == "invoke":
                assert log[index]["op"] == "STATICCALL"
            assert stack[-removed] == op.args[1] == pc
            while log[index]["pc"] != pc:
                index += 1
            assert words(index)[:-1] == stack[:-removed]
            if op.kind == "invoke":
                memory[0] = words(index)[-1]
        elif op.kind == "word":
            assert stack[-1] == 32 * op.args[0]
            memory[stack[-1]] = stack[-2]
        elif op.kind == "mload":
            assert stack[-1] % 32 == 0
            assert words(index) == stack[:-1]+(memory.get(stack[-1], 0),)
        elif op.kind in ("shl", "mul"):
            y, x = stack[-2:]
            out = (y << x if x < 256 else 0) if op.kind == "shl" else y*x
            assert words(index) == stack[:-2]+(out % 2**256,)
        n = next_id
    return seen


def compare(code, paths, reference):
    coverage = {name:set() for name in paths}
    for (name, trace), (other, original) in zip(history(code), reference, strict=True):
        assert name == other and (trace["failed"], trace["returnValue"]) == (original["failed"], original["returnValue"])
        visited = verify_trace(paths[name], trace)
        coverage[name].update(visited)
        if not trace["failed"]:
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
    for name, seen in coverage.items():
        assert len(seen) == len(paths[name].nodes), (name, len(seen),len(paths[name].nodes))
    print("Anvil", len(code), "bytes:", len(reference), "traces,", sum(map(len,coverage.values())), "nodes visited")


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--anvil", action="store_true")
    p.add_argument("--view", type=Path, help="Also test a linked update package.")
    args = p.parse_args()
    controls()
    candidates = [three_pool.runtime()[0], relocated()]
    if args.view:
        candidates.append(bytes.fromhex((args.view/"runtime.hex").read_text()))
    ref = history(None) if args.anvil else None
    for code in candidates:
        paths = graphs(code)
        print(len(code), "bytes,", {name:g.nodes[g.entry].pc for name,g in paths.items()})
        if args.anvil:
            compare(code, paths, ref)


if __name__ == "__main__":
    main()
