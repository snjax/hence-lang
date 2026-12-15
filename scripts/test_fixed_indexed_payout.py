"""Regenerate complete indexed quotes and their guarded payout transitions."""
import argparse
from copy import deepcopy
import json
from unittest.mock import patch

from test_fixed_mixed_queries import ROOT, rejected
from backend import checked, fixed, fixed_indexed_pair, fixed_indexed_payout as payout, generate, lift_graph, three_pool

MODULE = "FormalEVM.ThreePool.Storage"


def integrated(helpers, linked):
    ns = "FormalEVM.DSL.ThreePool.Math."
    kernels = {(ns+name, None): (name, n) for name, n in (("ramp", 5), ("getD", 4), ("solveY", 4))}
    plan = payout.load(MODULE, "FormalEVM.DSL.ThreePool.methods", [9, 10], "FormalEVM.ThreePool.storage",
                       kernels, helpers)
    assert plan.reason == "Not enough coins removed" and plan.base == 3
    assert [target for target, _ in plan.sends] == ["redeem", None]
    pair = plan.shared
    generate_body = three_pool.generate_body

    def inferred(image, methods, events):
        assert methods[pair.action][0] == plan.selector
        assert events[plan.log["name"]] == plan.log["tag"]
        generate_body(image, methods, events)
        src, part = image.source, generate.Image()

        def arm(name):
            # Preserve the host's ABI prefix only.
            _, count, view = methods[name]
            assert view == (name == pair.query) and count == len(pair.inputs) + (0 if view else pair.extra)
            part.emit(" ".join(src[src.index(name + ":"):src.index(name+".body:")+1]))
            if not view:
                part.emit("1 0 TSTORE")

        plan.emit(arm, part.emit, lookup=helpers.lookup, call=three_pool.call, pay="pay",
                  send_sites=("burnOne", "sendOne"), done=three_pool.END, failure="few",
                  helper=("amp", "ramp", three_pool.amplification()),
                  sites=("oneAmp", "oneSupply", "oneD", "firstY", "secondY"),
                  branches=("selected", "delta"), entry="single", returns=("oneView", "oneWrite"),
                  scratch=fixed_indexed_pair.Scratch((128, 192, 160, 224, 256, 416, 640), 320, (608, 640)))
        src[src.index(pair.query+":"):src.index("get_dy:")] = part.source

    baseline = three_pool.runtime()
    with patch.object(three_pool, "generate_body", inferred):
        candidate = three_pool.runtime()
    assert candidate == baseline, "different linked bytes, labels or dispatch mode"
    code, labels, _ = candidate
    anchor = min(labels[k] for k in ("getD", "solveY", "ramp"))
    assert three_pool.regions.image(code, anchor) in (ROOT / "FormalEVM/ThreePool/Code.lean").read_text()
    targets = {labels["ramp"]: ("amplifier", 5), labels["getD"]: ("invariantD", 4),
               labels["solveY"]: ("solveY", 4)}
    for method, module, effects in ((pair.query, "SingleHints", False), (pair.action, "SingleWriteHints", True)):
        graph = lift_graph.lift(code, labels[method+".body"], kernels=targets, effects=effects)
        trace = graph.lean("Remote.Sequence" if effects else "Remote")
        assert trace in (ROOT / f"FormalEVM/ThreePool/{module}.lean").read_text()
    if linked:
        fixed._lake("build", "FormalEVM.ThreePool.SingleExit")
    print(f"Matched {len(code)} linked bytes, all labels, dispatch mode and both complete traces")


SOURCE = """
open FormalEVM DSL.Fixed DSL.ThreePool
open scoped DSL.Fixed
def slots (s : Pool) :=
  [s.coins.x,s.coins.y,s.coins.z,s.balances.x,s.balances.y,s.balances.z,
   s.fee,s.adminFee,s.owner,s.token]

def quote (n : Nat) : Flow (Nat × Nat) := do
  let amount ← DSL.Checked.div n 2
  return (amount, ← DSL.Checked.sub n amount)

def entries : List (Endpoint Pool) := api (s,msg) {
  view sample(i: int128, n: uint256) : uint256 => do
    let _k ← index i 2
    return (← quote n).1
  external exitPool(i: int128, n: uint256, least: uint256) => do
    let k ← index i 2
    let (paid, fee) ← quote n
    insist (paid ≥ least) "too low"
    let cut ← DSL.Checked.div (← DSL.Checked.mul fee s.fee) 10
    let after ← DSL.Checked.sub (s.balances.get k) (← DSL.Checked.add paid cut)
    s.redeem msg n
    s.pay msg k paid
    emit {s with balances := s.balances.set k after} Events.withdrawOne [msg.sender,n,paid]
}
def plan := infer_indexed_payout entries selecting [0,1] using slots kernels []
#eval IR.Auto.IndexedPayout.exportPlan plan
"""


def variant(data, helpers, linked):
    from backend import lift
    plan = payout.Plan.parse(data, {}, helpers)
    image = generate.Image()

    def emit(text):
        image.emit(checked.checked(text, "reject"))

    emit("0 TLOAD VALUE OR 68 SIZE LT OR @reject JUMPI 0 LOAD 224 SHR @exitPool JUMPI "
         "@sample JUMP reject: DEST 0 0 REVERT reply: DEST 0 STORE 32 0 RETURN "
         "done: DEST 0 0 TSTORE STOP")

    def arm(name):
        if name == plan.shared.action:
            emit(f"{name}: DEST 100 SIZE LT @reject JUMPI {name}.body: 1 0 TSTORE")
        else:
            emit(f"{name}: DEST {name}.body:")

    # The linked optional reply handler uses two-byte jump targets.
    emit("STOP " * 256)
    helpers.emit(emit, reject="@reject JUMPI", call=three_pool.call, query="query", pay="pay",
                 pull="pull", collect="collect", shared="lp")
    plan.emit(arm, emit, call=three_pool.call, lookup=helpers.lookup, pay="pay",
              done="@done JUMP", failure="low")
    why = plan.reason.encode()
    emit(f"low: DEST 0x08c379a0 0 STORE 32 32 STORE {len(why)} 64 STORE "
         f"0x{why.ljust(32, bytes(1)).hex()} 96 STORE 100 28 REVERT")
    code = image.link()
    pc = image.labels[plan.shared.action+".body"]
    trace = lift_graph.lift(code, pc, effects=True).lean("Remote.Sequence")
    assert trace.count(".move") == 2 and ".reason" in trace and ".log 2" in trace
    if linked:
        first = pc + len(lift.ACQUIRE)
        source = f"""
import FormalEVM.IR.Auto.Remote.Sequence.Replay
open FormalEVM EVM IR.Auto IR.Auto.FrameProof
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
def rt : Bytes := {list(code)}
def body : Remote.Sequence.Trace := {trace}
#guard body.check rt (jumpdests rt) {first}
#guard !(body.check (rt.set {first} 0) (jumpdests rt) {first})
"""
        fixed._lake("env", "lean", "--trust=0", "--stdin", source=source)
    return code, plan


def execute(variants):
    from allowance_fixture import chain, create, encode
    from backend.constructor import creation

    with chain.anvil() as rpc:
        sender = rpc.call("eth_accounts")[0]
        ok = bytes.fromhex("60015f5260205ff3")
        tokens = [int(create(rpc, sender, ok), 16) for _ in range(3)]
        issuer = int(create(rpc, sender, ok), 16)
        refuse = int(create(rpc, sender, bytes.fromhex("5f5ffd")), 16)
        for changed, (code, plan) in enumerate(variants):
            base = 4 if changed else 3
            denominator = 5 if changed else 10
            for denied in (False, True):
                targets = [tokens[0], refuse if denied else tokens[1], tokens[2]]
                values = [*targets, *([2, 90, 90, 90] if changed else [90, 90, 90, 2]), 0, 0, issuer]
                init = creation(code, [], [(i, "lit", v) for i, v in enumerate(values)])
                client = create(rpc, sender, code, init)
                for i, n, least in [(1, 21, 10), (1, 25, 13), (2, 17, 7), (0, 9, 0),
                                    (0, 400, 12), (3, 19, 0), (0, 2**256-1, 0)]:
                    paid = n//2
                    charged = paid + ((n-paid)*2)//denominator
                    tx = {"from": sender, "to": client, "gas": hex(500000),
                          "data": "0x00000001" + encode([i, n, least])}
                    valid = i < (3 if changed else 2)
                    slip = valid and paid < least
                    calls = []
                    if valid and not slip and charged <= values[base+i]:
                        calls = [issuer, targets[i]]
                        if changed:
                            calls.reverse()
                    if refuse in calls:
                        calls = calls[:calls.index(refuse)+1]
                    success = bool(calls) and refuse not in calls
                    detail = rpc.call("debug_traceCall", tx, "latest", {"disableStorage": True})
                    assert [int(op["stack"][-2], 16) for op in detail["structLogs"] if op["op"] == "CALL"] == calls
                    answer = "0x"
                    if slip:
                        why = plan.reason.encode()
                        answer += "08c379a0" + encode([32, len(why)]) + why.ljust(32, bytes(1)).hex()
                    assert rpc.query(tx) == (success, answer)
                    receipt = rpc.send(tx)
                    assert int(receipt["status"], 16) == success and len(receipt["logs"]) == int(success)
                    if success:
                        values[base+i] -= charged
                        event, = receipt["logs"]
                        assert event["topics"] == ["0x"+encode([plan.log["tag"]]), "0x"+encode([sender])]
                        assert event["data"] == "0x"+encode([paid,n] if changed else [n,paid])
                    for k in range(base, base+3):
                        assert int(rpc.call("eth_getStorageAt", client, hex(k), "latest"), 16) == values[k]
    print("Anvil confirmed send order, minimum, rollback, charged reserves and log data")


def synthetic(helpers, linked, anvil):
    changed = (SOURCE.replace("index i 2", "index i 3").replace("too low", "below limit")
               .replace("s.coins.z,s.balances", "s.coins.z,s.fee,s.balances")
               .replace("s.fee,s.adminFee,", "s.adminFee,").replace("s.fee) 10", "s.fee) 5")
               .replace("s.redeem msg n\n    s.pay msg k paid", "s.pay msg k paid\n    s.redeem msg n")
               .replace("[msg.sender,n,paid]", "[msg.sender,paid,n]"))
    changes = [SOURCE, changed, SOURCE.replace("k after}", "k paid}").replace("let after", "let _after"),
               SOURCE.replace("pay msg k paid", "pay msg 0 paid")]
    script = payout.driver(MODULE)
    for i, source in enumerate(changes):
        script += f"namespace Test{i}\n{source}\nend Test{i}\n"
    a, b, bad_update, bad_call = map(json.loads, fixed._lake("env", "lean", "--stdin", source=script).splitlines())
    variants = [variant(data, helpers, linked) for data in (a, b)]
    (first, x), (second, y) = variants
    assert first != second and (x.base, y.base, x.reason, y.reason) == (3, 4, "too low", "below limit")
    assert x.calculations[1][-1] == ("lit", 10) and y.calculations[1][-1] == ("lit", 5)
    assert [label for label, _ in y.sends] == [None, "redeem"]
    rejected(lambda: payout.Plan.parse(bad_update, {}, helpers), "checked result")
    rejected(lambda: payout.Plan.parse(bad_call, {}, helpers), "unbound indexed")
    for value in (0, 9):
        invalid = deepcopy(a)
        for i, (_, post) in enumerate(invalid["tails"]):
            post["writes"][0][0] = value+i
        rejected(lambda: payout.Plan.parse(invalid, {}, helpers), "change a call target")
    invalid = deepcopy(a)
    invalid["tails"][1][0][2][1][2][1] += 1
    rejected(lambda: payout.Plan.parse(invalid, {}, helpers), "divergent indexed effects")
    print("Reinferred reserve layout, fee, limit, bound, calls and log. Rejected inconsistent paths.")
    if anvil:
        execute(variants)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--linked", action="store_true", help="build original proofs and check both variant paths")
    cli.add_argument("--anvil", action="store_true", help="execute both inferred variants on Cancun")
    if not __debug__:
        cli.error("assertions required")
    args = cli.parse_args()
    group = three_pool.external()
    integrated(group, args.linked)
    synthetic(group, args.linked, args.anvil)
