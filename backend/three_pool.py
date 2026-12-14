"""Untrusted candidate for DSL.ThreePool, targeting Cancun."""
import csv

if __package__:
    from . import bucket, generate, regions, three_math, lift, lift_kernel, lift_remote, lift_chain, lift_graph
else:
    import bucket, generate, regions, three_math, lift, lift_kernel, lift_remote, lift_chain, lift_graph


def catalogue():
    methods, events = {}, {}
    with (bucket.ROOT / "bench/results/history/abi-current.tsv").open() as src:
        for row in csv.DictReader(src, delimiter="\t"):
            if row["contract"] != "ThreePool" or row["kind"] == "constructor":
                continue
            name, args = row["signature"][:-1].split("(")
            tag = int(row["selector_or_topic"], 16)
            if row["kind"] == "function":
                args = args.split(",") if args else []
                methods[name] = (tag, sum(3 if a.endswith("[3]") else 1 for a in args),
                                 row["mutability"] == "view")
            else:
                events[name] = tag
    if len(methods) != 38 or len(events) != 11:
        raise ValueError("incomplete ThreePool interface")
    return methods, events


# Slots 0..2 hold coin addresses, 3..5 hold reserves. The final three slots
# without a scalar getter hold the LP address, pause bit and pause deadline.
SCALARS = dict(fee=6, admin_fee=7, owner=8, initial_A=10, future_A=11,
               initial_A_time=12, future_A_time=13, admin_actions_deadline=14,
               transfer_ownership_deadline=15, future_fee=16, future_admin_fee=17,
               future_owner=18)
DAY = 86400
DEN = 10**10
PREC = 10**18
SCALE = 10**12
BAD = "@reject JUMPI"
EXIT = "@reply JUMP"
END = "@done JUMP"
OWNER = f"8 SLOAD CALLER XOR {BAD}"
LIVE = f"19 SLOAD {BAD}"
I = "4 LOAD"
J = "36 LOAD"
DX = "68 LOAD"
LAST = "100 LOAD"
PAIR = f"3 {I} LT ISZERO {BAD} 3 {J} LT ISZERO {BAD} {I} {J} EQ {BAD}"


def call(name, site, *args):
    """Arguments are listed from the top of the stack down."""
    return f"@{site} {' '.join(reversed(args))} @{name} JUMP {site}: DEST"


def creation(code):
    """Append eight ABI words to this init program before deploying."""
    image = generate.Image()
    emit = image.emit
    generate.OPS.setdefault("CODESIZE", 0x38)
    emit(f"256 {len(code)} @runtime ADD ADD CODESIZE XOR VALUE OR @invalid JUMPI")
    emit(f"256 {len(code)} @runtime ADD 0 CODECOPY")
    for i, slot in enumerate((8, 0, 1, 2, 9, 10, 6, 7)):
        emit(f"{32*i} MLOAD")
        if i < 5:
            emit("DUP1 160 SHR @invalid JUMPI")
        if 1 <= i <= 3:
            emit("DUP1 ISZERO @invalid JUMPI")
        if i == 5:
            emit("DUP1 11 SSTORE")
        emit(f"{slot} SSTORE")
    emit(three_math.checked(f"{60*DAY} TIMESTAMP ADD! 20 SSTORE", "invalid"))
    emit(f"{len(code)} DUP1 @runtime 0 CODECOPY 0 RETURN invalid: DEST 0 0 REVERT runtime:")
    return image.link() + code


def generate_body(image, methods, events):
    def emit(text):
        image.emit(three_math.checked(text, "reject"))

    def arm(name, checks=""):
        _, count, view = methods[name]
        size = f"{4+count*32} SIZE LT OR" if count else ""
        emit(f"{name}: DEST POP VALUE {size} {BAD} {name}.body:")
        if checks:
            emit(checks)
        if not view:
            emit("1 0 TSTORE")

    def event(name, words, *topics, offset=0):
        emit(f"{' '.join(reversed(topics))} {events[name]} {words*32} {offset} LOG{1+len(topics)} {END}")

    def error(name, reason):
        b = reason.encode()
        emit(f"{name}: DEST 0x08c379a0 0 STORE 32 32 STORE {len(b)} 64 STORE")
        for off in range(0, len(b), 32):
            emit(f"0x{b[off:off+32].ljust(32,bytes(1)).hex()} {96+off} STORE")
        emit(f"{68+(len(b)+31)//32*32} 28 REVERT")

    emit("reply: DEST 0 STORE 32 0 RETURN done: DEST 0 0 TSTORE STOP")
    for name, slot in SCALARS.items():
        arm(name)
        emit(f"{slot} SLOAD {EXIT}")
    for name, base in (("coins", ""), ("balances", "3 ADD")):
        arm(name)
        emit(f"3 {I} LT ISZERO {BAD} {I} {base} SLOAD {EXIT}")

    amp_args = ("10 SLOAD", "11 SLOAD", "12 SLOAD", "13 SLOAD", "TIMESTAMP")
    arm("A")
    emit("@reply " + " ".join(reversed(amp_args)) + " @ramp JUMP")
    emit("amp: DEST " + " ".join(reversed(amp_args)) + " @ramp JUMP")

    arm("ramp_A")
    emit(f"{OWNER} {DAY} 12 SLOAD ADD! TIMESTAMP LT {BAD} {DAY} TIMESTAMP ADD! {J} LT {BAD}")
    emit(f"{I} ISZERO {BAD} 1000000 {I} LT ISZERO {BAD} {call('amp','current')}")
    # Keep current under min(current, target), max(current, target). Both
    # branches now share the checked multiply, refusal and final writes.
    emit(f"DUP1 {I} DUP2 DUP2 LT @saveRamp JUMPI SWAP1 saveRamp: DEST")
    emit(f"10 MUL! SWAP1 GT {BAD} DUP1 10 SSTORE 0 STORE")
    emit(f"{I} DUP1 11 SSTORE 32 STORE TIMESTAMP DUP1 12 SSTORE 64 STORE {J} DUP1 13 SSTORE 96 STORE")
    event("RampA", 4)
    arm("stop_ramp_A")
    emit(f"{OWNER} {call('amp','stopAmp')} DUP1 10 SSTORE DUP1 11 SSTORE 0 STORE")
    emit("TIMESTAMP DUP1 12 SSTORE DUP1 13 SSTORE 32 STORE")
    event("StopRampA", 2)
    for fee, slot, target in ((True, 14, "new_fee"), (False, 15, "transfer_ownership")):
        arm("commit_" + target, "" if fee else f"{I} 160 SHR {BAD}")
        emit(f"{OWNER} {slot} SLOAD {BAD} {3*DAY} TIMESTAMP ADD! DUP1 {slot} SSTORE")
        if fee:
            emit(f"{DEN//2} {I} GT {BAD} {DEN} {J} GT {BAD}")
            emit(f"{I} DUP1 16 SSTORE 0 STORE {J} DUP1 17 SSTORE 32 STORE")
            event("CommitNewFee", 2, "")
        else:
            emit(f"{I} DUP1 18 SSTORE SWAP1")
            event("CommitNewAdmin", 0, "", "")
        arm("apply_" + target)
        emit(f"{OWNER} TIMESTAMP {slot} SLOAD DUP1 ISZERO {BAD} GT {BAD} 0 {slot} SSTORE")
        if fee:
            emit("16 SLOAD DUP1 6 SSTORE 0 STORE 17 SLOAD DUP1 7 SSTORE 32 STORE")
            event("NewFee", 2)
        else:
            emit("18 SLOAD DUP1 8 SSTORE")
            event("NewAdmin", 0, "")
        arm("revert_" + ("new_parameters" if fee else target))
        emit(f"{OWNER} 0 {slot} SSTORE {END}")
    arm("kill_me")
    emit(f"{OWNER} 20 SLOAD TIMESTAMP LT ISZERO {BAD} 1 19 SSTORE {END}")
    arm("unkill_me")
    emit(f"{OWNER} 0 19 SSTORE {END}")

    # External calls use bytes [0,128). For a read, accept exactly one word.
    # Coin writes can return no data. LP writes must explicitly return true.
    emit("supply: DEST 0x18160ddd 0 STORE 32 0 4 28 9 SLOAD @read JUMP")
    emit("funds: DEST 0x70a08231 0 STORE ADDRESS 32 STORE SLOAD 32 SWAP1 0 SWAP1 36 SWAP1 28 SWAP1")
    emit(f"read: DEST GAS STATICCALL ISZERO {BAD} RETURNDATASIZE 32 XOR {BAD} 0 MLOAD SWAP1 JUMP")
    # [index,receiver-amount,ret] or [amount,ret] for LP.
    emit("pay: DEST SLOAD SWAP1 64 STORE 0xa9059cbb 0 STORE CALLER 32 STORE")
    emit("32 0 68 28 0 DUP6 GAS CALL @coinReply JUMP")
    emit("pull: DEST SLOAD SWAP1 96 STORE 0x23b872dd 0 STORE CALLER 32 STORE ADDRESS 64 STORE")
    emit("32 0 100 28 0 DUP6 GAS CALL coinReply: DEST")
    emit(f"ISZERO {BAD} POP RETURNDATASIZE ISZERO @ack JUMPI @truth JUMP")
    emit("issue: DEST 0x40c10f19 @lp JUMP redeem: DEST 0x79cc6790")
    emit("lp: DEST 0 STORE 64 STORE CALLER 32 STORE 32 0 68 28 0 9 SLOAD GAS CALL")
    emit(f"ISZERO {BAD} truth: DEST RETURNDATASIZE 32 XOR {BAD} 0 MLOAD 1 XOR {BAD} ack: DEST JUMP")
    # [index,n,ret] → [received]. Measure coin 2 before and after the debit.
    emit("collect: DEST DUP1 2 EQ @measure JUMPI DUP2 SWAP2 SWAP1 @taken SWAP2 SWAP1 @pull JUMP")
    emit("taken: DEST SWAP1 JUMP measure: DEST POP")
    emit(f"{call('funds','before','2')} SWAP1 @pulled SWAP1 2 @pull JUMP pulled: DEST")
    emit(f"{call('funds','after','2')} SUB! SWAP1 JUMP")
    arm("admin_balances")
    emit(f"3 {I} LT ISZERO {BAD} {I} 3 ADD SLOAD {call('funds','surplus',I)} SUB! {EXIT}")
    arm("donate_admin_fees")
    emit(OWNER)
    for i in range(3):
        emit(f"{call('funds',f'donation{i}',str(i))} {3+i} SSTORE")
    emit(END)
    arm("withdraw_admin_fees")
    emit(OWNER)
    for i in range(3):
        emit(f"{i+3} SLOAD {call('funds',f'admin{i}',str(i))} SUB! DUP1 ISZERO @skip{i} JUMPI")
        emit(f"@sent{i} SWAP1 {i} @pay JUMP skip{i}: DEST POP sent{i}: DEST")
    emit(END)

    # Persistent scratch across internal calls. All offsets are in bytes.
    AMP, SUPPLY, RATE, D0, D1, SHARES = range(128, 320, 32)
    X, U, FEES, TX = 320, 416, 512, 608

    def mem(p):
        return f"{p} MLOAD"

    def load3(base):
        return [mem(base+32*i) for i in range(3)]

    def load_storage(base):
        return [f"{i+base} SLOAD" for i in range(3)]

    def save3(base, vals):
        for i, val in enumerate(vals):
            emit(f"{val} {base+32*i} STORE")

    def norm(vals):
        return [f"{PREC} {v} {PREC if not i else SCALE*PREC} MUL! DIV" for i, v in enumerate(vals)]

    def calc_d(site, vals, amp=mem(AMP)):
        return call("getD", site, *vals, amp)

    def supply(site):
        return f"{call('supply',site)} {SUPPLY} STORE"

    def rate():
        return f"8 6 SLOAD 3 MUL! DIV {RATE} STORE"

    def amp(site):
        return f"{call('amp',site)} {AMP} STORE"

    arm("get_virtual_price")
    emit(calc_d("virtual", norm(load_storage(3)), call("amp", "virtualA")))
    emit(f"{call('supply','priceSupply')} SWAP1 {PREC} MUL! DIV! {EXIT}")
    arm("calc_token_amount", f"2 {LAST} LT ISZERO {BAD}")
    emit(amp("estimateA"))
    save3(X, load_storage(3))
    emit(f"{calc_d('estimate0',norm(load3(X)))} {D0} STORE {LAST} @plus JUMPI")
    for plus in (False, True):
        if plus:
            emit("plus: DEST")
        save3(U, [f"{4+32*i} LOAD {v} {'ADD!' if plus else 'SUB!'}" for i, v in enumerate(load3(X))])
        if not plus:
            emit("@estimate JUMP")
    emit(f"estimate: DEST {calc_d('estimate1',norm(load3(U)))} {D1} STORE {supply('estimateSupply')}")
    emit(f"{mem(D0)} {mem(SUPPLY)} {mem(D0)} {mem(D1)} {LAST} @lpDifference JUMPI SWAP1")
    emit(f"lpDifference: DEST SUB! MUL! DIV! {EXIT}")

    # Retain the two non-output coins in their original order (integer
    # division makes the order of the product terms observable).
    def yd(site, j):
        emit(f"@{site} {mem(D1)} {mem(AMP)} 2 {j} EQ @{site}01 JUMPI")
        emit(f"{mem(X+64)} {j} ISZERO @{site}12 JUMPI {mem(X)} @solveY JUMP")
        emit(f"{site}01: DEST {mem(X+32)} {mem(X)} @solveY JUMP")
        emit(f"{site}12: DEST {mem(X+32)} @solveY JUMP {site}: DEST")

    def factor(j):
        return f"{j} ISZERO ISZERO {SCALE-1} MUL 1 ADD"

    def at(base, i):
        return f"{i} 5 SHL {base} ADD"

    def charge(val, fee):
        return f"{DEN} {val} {fee} MUL! DIV"

    def payout(val, j):
        return f"{factor(j)} {PREC} MUL {val} {PREC} MUL! DIV"

    def change(index, val):
        return f"{val} {index} 3 ADD SSTORE"

    arm("calc_withdraw_one_coin")
    emit(f"3 {J} LT ISZERO {BAD} @oneView @single JUMP oneView: DEST {mem(TX)} {EXIT}")
    arm("remove_liquidity_one_coin")
    emit(f"{LIVE} 3 {J} LT ISZERO {BAD} @oneWrite @single JUMP oneWrite: DEST")
    emit(f"{DX} {mem(TX)} LT @few JUMPI {charge(mem(TX+32),'7 SLOAD')} {mem(TX)} ADD!")
    emit(f"{J} 3 ADD SLOAD SUB! {change(J,'')}")
    emit(f"{call('redeem','burnOne',I)} {call('pay','sendOne',J,mem(TX))}")
    emit(f"{I} 0 STORE {mem(TX)} 32 STORE")
    event("RemoveLiquidityOne", 2, "CALLER")
    emit(f"single: DEST {amp('oneAmp')} {rate()} {supply('oneSupply')}")
    save3(X, norm(load_storage(3)))
    emit(f"{calc_d('oneD',load3(X))} DUP1 {D0} STORE {mem(SUPPLY)} SWAP1 {I} MUL! DIV!")
    emit(f"{mem(D0)} SUB! {D1} STORE")
    yd("firstY", J)
    emit(f"{U} STORE {factor(J)} {mem(U)} {at(X,J)} MLOAD SUB! DIV {TX+32} STORE")
    for i, x in enumerate(load3(X)):
        emit(f"{DEN} {mem(D0)} {x} {mem(D1)} MUL! DIV! {J} {i} EQ @selected{i} JUMPI")
        emit(f"{x} @delta{i} JUMP selected{i}: DEST {mem(U)} SWAP1 delta{i}: DEST SUB!")
        emit(f"{mem(RATE)} MUL! DIV {x} SUB! {X+32*i} STORE")
    yd("secondY", J)
    emit(f"{at(X,J)} MLOAD SUB! 1 SWAP1 SUB! {factor(J)} SWAP1 DIV DUP1 {TX} STORE")
    emit(f"{mem(TX+32)} SUB! {TX+32} STORE JUMP")

    for suffix, target in (("", "getDy"), ("_underlying", "getDyUnderlying")):
        arm("get_dy" + suffix)
        emit(PAIR)
        # Every standard rate is at least 10^18, and 2^197 * 10^18 ≥ 2^256.
        # Reject a guaranteed multiplication failure before the cold reads.
        if not suffix:
            emit(f"{DX} 197 SHR {BAD}")
        args = (*load_storage(3), call("amp",target+"Amp"), "6 SLOAD", I, J, DX)
        emit("@reply " + " ".join(reversed(args)) + f" @{target} JUMP")
    arm("exchange")
    emit(f"{LIVE} {PAIR} {amp('swapAmp')} {call('collect','received',I,DX)} {TX} STORE")
    emit(f"{call('gross','traded',*load_storage(3),mem(AMP),I,J,mem(TX))} {D0} STORE")
    emit(f"{charge(mem(D0),'6 SLOAD')} {FEES} STORE {payout(mem(FEES)+' '+mem(D0)+' SUB!',J)} {TX+32} STORE")
    emit(f"{payout(charge(mem(FEES),'7 SLOAD'),J)} {LAST} {mem(TX+32)} LT @swapSlip JUMPI")
    emit(f"{mem(TX)} {I} 3 ADD SLOAD ADD! {change(I,'')}")
    emit(f"{mem(TX+32)} {J} 3 ADD SLOAD SUB! SUB! {change(J,'')}")
    emit(call('pay','paid',J,mem(TX+32)))
    emit(f"{I} 0 STORE {DX} 32 STORE {J} 64 STORE {mem(TX+32)} 96 STORE")
    event("TokenExchange", 4, "CALLER")
    arm("remove_liquidity")
    emit(supply("proSupply"))
    for i in range(3):
        emit(f"{mem(SUPPLY)} {3+i} SLOAD {I} MUL! DIV! DUP1 {TX+i*32} STORE")
        emit(f"{36+32*i} LOAD SWAP1 LT @proSlip JUMPI {mem(TX+i*32)} {i+3} SLOAD SUB! {i+3} SSTORE")
        emit(call("pay",f"proPay{i}",str(i),mem(TX+i*32)))
    emit(f"{call('redeem','proRedeemed',I)} {I} {mem(SUPPLY)} SUB! {TX+192} STORE")
    event("RemoveLiquidity", 7, "CALLER", offset=TX)

    arm("add_liquidity")
    emit(f"{LIVE} {rate()} {amp('mintA')} {supply('mintSupply')}")
    save3(X, load_storage(3))
    emit(f"{mem(SUPPLY)} ISZERO @bootstrap JUMPI {calc_d('mintD',norm(load3(X)))} {D0} STORE")
    emit("bootstrap: DEST")
    for i, x in enumerate(load3(X)):
        amount = f"{4+32*i} LOAD"
        emit(f"{amount} @collect{i} JUMPI {mem(SUPPLY)} ISZERO {BAD} 0 @increase{i} JUMP")
        emit(f"collect{i}: DEST {call('collect',f'collected{i}',str(i),amount)}")
        emit(f"increase{i}: DEST {x} ADD! {U+32*i} STORE")
    emit(f"{calc_d('mintUpdated',norm(load3(U)))} DUP1 {D1} STORE {mem(D0)} LT ISZERO {BAD}")
    emit(f"{mem(SUPPLY)} @existing JUMPI")
    for i, x in enumerate(load3(U)):
        emit(f"{x} {i+3} SSTORE")
    emit(f"{mem(D1)} @mint JUMP existing: DEST {call('settle','netMint')}")
    emit(f"{mem(D0)} SWAP1 SUB! {mem(SUPPLY)} MUL! {mem(D0)} SWAP1 DIV!")
    emit(f"mint: DEST DUP1 {SHARES} STORE {LAST} SWAP1 LT @slip JUMPI")
    emit(f"{call('issue','minted',mem(SHARES))} {mem(SUPPLY)} {mem(SHARES)} ADD! {TX+224} STORE")
    emit(f"{events['AddLiquidity']} @changed JUMP")

    arm("remove_liquidity_imbalance")
    emit(f"{LIVE} {supply('burnSupply')} {amp('burnA')} {mem(SUPPLY)} ISZERO {BAD} {rate()}")
    save3(X,load_storage(3))
    save3(U,[f"{4+32*i} LOAD {x} SUB!" for i,x in enumerate(load3(X))])
    emit(f"{calc_d('burnD',norm(load3(X)))} {D0} STORE {calc_d('burnUpdated',norm(load3(U)))} {D1} STORE")
    emit(f"{call('settle','netBurn')} {mem(D0)} SUB! {mem(SUPPLY)} MUL! {mem(D0)} SWAP1 DIV!")
    emit(f"DUP1 ISZERO {BAD} 1 ADD! DUP1 {SHARES} STORE {LAST} SWAP1 GT @slip JUMPI")
    emit(call('redeem','burned',mem(SHARES)))
    for i in range(3):
        amount = f"{4+32*i} LOAD"
        emit(f"{amount} ISZERO @burnPay{i} JUMPI {call('pay',f'burnPay{i}',str(i),amount)}")
    emit(f"{mem(SHARES)} {mem(SUPPLY)} SUB! {TX+224} STORE {events['RemoveLiquidityImbalance']}")
    emit("changed: DEST")
    save3(TX,[I,J,DX])
    save3(TX+96,load3(FEES))
    emit(f"{mem(D1)} {TX+192} STORE CALLER SWAP1 256 {TX} LOG2 {END}")

    emit("settle: DEST")
    for i,(x,u) in enumerate(zip(load3(X),load3(U))):
        emit(f"{DEN} {mem(D0)} {mem(D1)} {x} MUL! DIV! {u} DUP2 DUP2 GT @abs{i} JUMPI SWAP1")
        emit(f"abs{i}: DEST SUB {mem(RATE)} MUL! DIV DUP1 {FEES+32*i} STORE")
        emit(f"{u} SUB! {X+32*i} STORE {charge(mem(FEES+32*i),'7 SLOAD')} {u} SUB! {i+3} SSTORE")
    emit(f"{calc_d('priced',norm(load3(X)))} SWAP1 JUMP")
    error("slip","Slippage screwed you")
    error("swapSlip","Exchange resulted in fewer coins than expected")
    error("few","Not enough coins removed")
    error("proSlip","Withdrawal resulted in fewer coins than expected")


def runtime(*, updates=None):
    generate.OPS.setdefault("LOG1", 0xa1)
    methods, events = catalogue()
    tags = [v[0] for v in methods.values()]
    mode = bucket.choose(tags, False)
    stub = bucket.prefix(dict.fromkeys(tags, 0), None, mode, gate=True)
    image = generate.Image()
    image.emit("0 " * 56 + "reject: " + "0 " * (len(stub)-56))
    generate_body(image, methods, events)
    three_math.emit_ramp(image)
    three_math.emit_quote(image)
    inv, out = updates or (None, None)
    three_math.emit_d(image, update=inv)
    three_math.emit_y(image, update=out)
    data = image.link()
    targets = {tag:image.labels[name] for name,(tag,_,_) in methods.items()}
    prefix = bucket.prefix(targets, None, mode, gate=True)
    if len(prefix) != len(stub) or len(data) > 24576:
        raise ValueError("invalid layout")
    return prefix + data[len(stub):], image.labels, mode


def artifacts():
    runtime_code, labels, mode = runtime()
    init = creation(runtime_code)
    methods, _ = catalogue()
    rows = ",\n    ".join(f"⟨0x{tag:08x}, {labels[n]}⟩" for n,(tag,_,_) in methods.items())
    group = bucket.groups([x[0] for x in methods.values()],mode)
    bound = max(map(len,group))
    key = f".divisor {mode}" if type(mode) is int else "."+mode
    code = generate.lean_module("ThreePool",runtime_code,init,labels["reject"])
    code = code.replace("threepool.py","three_pool.py").replace("12000 in","64000 in").replace(
        "3000000 in","16000000 in")
    first, last = code.index("def code"), code.index("def init")
    anchor = min(labels[k] for k in ("getD", "solveY", "ramp"))
    code = code[:first] + regions.image(runtime_code, anchor) + code[last:]
    ns = "FormalEVM.ThreePool"
    ramp, live, up, reject = lift_kernel.amplification(runtime_code)
    solvers = three_math.binding(ns,labels,window=True).replace(f"import {ns}.Math",f"import {ns}.Math.Ramp\nimport {ns}.Math")
    solvers = solvers.replace(f"end {ns}",f"""theorem checkTime :
    checkRamp code {ramp} {live} {up} reject = true := by
  verify_regions destinations from regionStart using
    checkRamp, Ramp.liveCheck, IR.Checked.label, IR.Checked.fork, IR.Checked.finish

end {ns}""")
    pcs = [labels[name] for name in methods]
    bindings = bucket.fixed_entry(methods, pcs, "ThreePool", route="plan", router="checked", prove_route=False)
    entry = f"""-- Generated by backend/three_pool.py.
import FormalEVM.ThreePool.Table
import FormalEVM.IR.Checked.Gates

namespace FormalEVM.ThreePool
open EVM IR DSL.Fixed
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000

{bindings}

end FormalEVM.ThreePool
"""
    # The order is the DSL interface order. The independent binding to each
    # storage field and the required coverage live in ThreePool/Reads.lean.
    hints = lift.module(ns, runtime_code, [labels[n+".body"] for n in ("coins","balances",*SCALARS)])
    local = ("revert_new_parameters", "revert_transfer_ownership", "kill_me", "unkill_me")
    writes = lift.effects_module(ns, runtime_code, [labels[n+".body"] for n in local])
    changes = ("apply_new_fee", "apply_transfer_ownership")
    events = lift.effects_module(ns, runtime_code, [labels[n+".body"] for n in changes], name="changes")
    scheduled = ("commit_new_fee", "commit_transfer_ownership")
    proposals = lift.guarded_module(ns, runtime_code, [labels[n+".body"] for n in scheduled],
                                    name="proposals")
    amp = lift_kernel.Kernel("amplifier", ramp, reject, 5, 25,
                             "DSL.ThreePool.Math.ramp", "Math.runRamp", "checkTime")
    calls = lift_kernel.module(ns, runtime_code, [amp, *lift_kernel.solvers(runtime_code)],
                               imports=[f"{ns}.Solvers"],
                               queries={"ampReads": [labels["A.body"]]},
                               actions={"ampStops": [labels["stop_ramp_A.body"]],
                                        "ampChanges": [labels["ramp_A.body"]]})
    remote = lift_remote.module(ns, runtime_code, {
        "surplusBody": (labels["admin_balances.body"], False),
        "donationBody": (labels["donate_admin_fees.body"], True)})
    sequence = lift_remote.module(ns, runtime_code, {
        "withdrawBody": (labels["withdraw_admin_fees.body"], True)}, mixed=True)
    remove = lift_remote.module(ns, runtime_code, {
        "removeBody": (labels["remove_liquidity.body"], True)}, mixed=True, arithmetic=True)
    targets = {k.pc: (k.name,k.arity) for k in lift_kernel.solvers(runtime_code)}
    def remote_trace(method, name, *, effects=False, extra=None):
        entries = {**targets, ramp: ("amplifier",5)}
        if extra:
            entries.update(extra)
        imported = "TradeKernel" if extra else "KernelHints"
        profile = 'Remote.Sequence' if effects else 'Remote'
        body = lift_graph.lift(runtime_code, labels[method + '.body'],
                               kernels=entries, effects=effects).lean(profile)
        return f"""-- Generated by backend/lift_graph.py from the final bytes.
import FormalEVM.IR.Auto.{profile}.Trace
import {ns}.{imported}

namespace {ns}
open IR.Auto.FrameProof

def {name} : {profile}.Trace :=
  {body}

end {ns}
"""

    remote_hints = {"VirtualHints": remote_trace("get_virtual_price", "virtualBody"),
                  "EstimateHints": remote_trace("calc_token_amount", "estimateBody"),
                  "SingleHints": remote_trace("calc_withdraw_one_coin", "singleBody"),
                  "SingleWriteHints": remote_trace("remove_liquidity_one_coin", "singleWriteBody", effects=True)}
    remote_hints["TradeHints"] = remote_trace("exchange", "tradeBody", effects=True,
                                             extra={labels["gross"]: ("tradeKernel",7)})
    for module, method, body in (("DepositHints", "add_liquidity", "depositBody"),
                                 ("ImbalanceHints", "remove_liquidity_imbalance", "imbalanceBody")):
        remote_hints[module] = remote_trace(method, body, effects=True)
    chains = f"""-- Generated from the final bytes by backend/lift_chain.py.
import FormalEVM.IR.Auto.Chain
import {ns}.KernelHints

namespace {ns}
open IR.Auto.FrameProof

"""
    for name,entry_label,arity in (("dy","getDy",8),("underlying","getDyUnderlying",8),
                                   ("beforeFee","gross",7)):
        pc = labels[entry_label]
        body = lift_chain.lift(runtime_code,pc,arity,reject,targets)
        chains += f"def {name} : Chain := {body.lean()}\n\ndef {name}PC : Nat := {pc}\n\n"
    chains += f"end {ns}\n"
    query_targets = {ramp: ("amplifier",5), labels["getDy"]: ("dyKernel",8),
                     labels["getDyUnderlying"]: ("underlyingKernel",8)}
    queries = ",\n".join(lift.trace(runtime_code, labels[n+".body"], query=True, kernels=query_targets)
                           for n in ("get_dy","get_dy_underlying"))
    quote_hints = f"""-- Generated by backend/three_pool.py from the final bytes.
import {ns}.Quotes

namespace {ns}
open IR.Auto.FrameProof

def quoteReads : List Query.Trace := [
{queries}]

end {ns}
"""
    return {**remote_hints,"RemoveHints":remove,"SequenceHints":sequence,"QuoteHints":quote_hints,"ChainHints":chains,"RemoteHints":remote,"KernelHints":calls,"ProposalHints":proposals,"EventHints":events,"FlowHints":writes,"ReadHints":hints,"Code":code,"Solvers":solvers,"Entry":entry,"Table":f"""-- Generated by backend/three_pool.py.
import FormalEVM.ThreePool.Code
import FormalEVM.IR.Checked.Dispatch
import FormalEVM.DSL.ThreePool.Contract
import FormalEVM.Examples.ThreePoolRouter

namespace FormalEVM.ThreePool
open EVM IR DSL.Fixed
set_option maxRecDepth 64000
set_option maxHeartbeats 80000000

def plan : Bucket.Plan := {{
  mode := {key}
  methods := [
    {rows}]
  fallback := none }}

theorem checked : GatedBucket.check code plan = true := by verify_gated_router destinations

theorem wired : (DSL.ThreePool.abi.methods.map (fun h => methodID h.canonical)).Perm
    (plan.methods.map Bucket.Method.tag) := by
  have same : (DSL.ThreePool.abi.methods.map Header.canonical).Perm
      Examples.ThreePoolRouter.signatures := by decide +kernel
  have h := same.map methodID
  rw [List.map_map,← Examples.ThreePoolRouter.wired] at h
  exact h.trans (by decide +kernel)

theorem installed : World.Execution.Gate.Installed code reject :=
  GatedBucket.installed checked

theorem bounded : Bucket.bounded plan {bound} = true := by decide +kernel

end FormalEVM.ThreePool
"""}


def main():
    import argparse
    parser = argparse.ArgumentParser()
    flags = parser.add_mutually_exclusive_group()
    flags.add_argument("--write",action="store_true")
    flags.add_argument("--check",action="store_true")
    opts = parser.parse_args()
    code, labels, mode = runtime()
    print(f"runtime {len(code)}, creation {len(creation(code))}, mode {mode}")
    if opts.write or opts.check:
        for name, text in artifacts().items():
            p = bucket.ROOT / f"FormalEVM/ThreePool/{name}.lean"
            if opts.write:
                if not p.exists() or p.read_text() != text:
                    p.write_text(text)
            elif p.read_text() != text:
                raise SystemExit(f"stale artifact {p}")


if __name__ == "__main__":
    main()
