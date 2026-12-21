"""Untrusted StableSwap profile. Exact 512-bit predicates check all pricing proposals."""
import argparse
import hashlib
from itertools import permutations
import json
import re

import bucket

from generate import HERE, Image, SUPPLY, lean_module

A, B, C, POOL = 30, 40, 50, 257
SCALE, CAP = 10**12, 2**241
ASSETS = {"A": A, "B": B, "C": C}
METHODS = {
    "reserves(address)": 0xd66bd524,
    "adminFees(address)": 0x60d755fe,
    "totalShares()": 0x3a98ef39,
    "seed(uint256)": 0x95564837,
    "swapAB(uint256,uint256)": 0x2bdd2b73,
    "swapAC(uint256,uint256)": 0x61bb484f,
    "swapBA(uint256,uint256)": 0xf29d245a,
    "swapBC(uint256,uint256)": 0xfb3e50b8,
    "swapCA(uint256,uint256)": 0xf9f584bc,
    "swapCB(uint256,uint256)": 0x6705a7dd,
}
SEED = "0x0dc749e345b2caa65962a98c3fb1fc462f67ae5e14663e1dfa11bd4f53ece31e"
EXCHANGE = "0x16d94ace70d6e9ab47e817e2cd3d17c6cf7c776701148391492116d13e173a69"
# Bottom to top. [a,b] -> [lo,hi] and [xl,xh,yl,yh] -> [x >= y].
WIDE = "0 NOT DUP3 DUP3 MULMOD SWAP2 MUL DUP1 DUP3 LT SWAP1 DUP1 SWAP3 SUB SUB"
GE = "DUP3 DUP2 LT SWAP3 EQ SWAP2 SWAP3 LT ISZERO AND OR"
SAT_SUB = "DUP2 DUP2 GT SWAP2 SWAP1 SUB MUL"  # [b,a] -> [max(a-b,0)]
LOW = "128 SHL 128 SHR"

# Scratch. [0,128) can be reused for token calldata once quotes are final.
X, Y, Z, DL, IN, OUT, PX, PY, UNIT = range(0, 288, 32)
D, U, UZ, WL, WH, S, DH, AUX = range(288, 544, 32)
PAID, ADMIN = D, UZ


# Offset from the low bit of the total slot and physical width.
SCALARS = {"shares": ("uint256", 0, 96), "provider": ("address", 96, 160)}


def extract(getter):
    if getter.field not in SCALARS or getter.output != SCALARS[getter.field][0]:
        raise ValueError("unsupported Stable scalar or ABI return type")
    _, offset, bits = SCALARS[getter.field]
    return [(shift, op) for shift, op in ((256-offset-bits, "SHL"), (256-bits, "SHR")) if shift]


def getter_size(getter):
    # Header, optional PUSH1 4 SIZE LT OR, PUSH0 NOT SLOAD, shifts, jump, ALIGN2.
    header = 10 if getter.selector % 256 else 15
    return (header + 3 + 3*len(extract(getter)) + 3 + 1) & ~1


def dispatch(getters=()):
    rows = [(s.split("(")[0], s, tag) for s, tag in METHODS.items()]
    names = {name for name, _, _ in rows}
    previous = -1
    for i, g in enumerate(getters):
        extract(g)
        if (type(g.index) is not int or not previous < g.index <= len(rows) or
                not re.fullmatch("[a-zA-Z_][a-zA-Z_0-9]*", g.name) or g.name in names):
            raise ValueError("invalid Stable getter order or name")
        previous = g.index
        names.add(g.name)
        # Source names never enter assembler labels or generated Lean identifiers.
        rows.insert(g.index, (f"getter{i}", g.name + "()", g.selector))
    tags = [tag for _, _, tag in rows]
    if len(set(tags)) != len(tags):
        raise ValueError("duplicate Stable selector")
    if any(type(tag) is not int or not 0 <= tag < 2**32 for tag in tags):
        raise ValueError("Stable compact router requires four-byte selectors")
    mode = bucket.choose(tags, False, max_depth=1, sized_arms=True) if getters else "low"
    methods = {}
    table = ["reject"] * 32
    for name, signature, selector in rows:
        args = signature[:-1].split("(")[1]
        size = 4 + 32 * len(args.split(",")) if args else 4
        slot = bucket.index(mode, selector)
        if table[slot] != "reject":
            raise ValueError("Stable selector collision")
        table[slot] = name
        methods[name] = dict(signature=signature, selector=selector, slot=slot, size=size)
    return methods, table, mode


def check_limits(rate=6000):
    r = SUPPLY * SCALE
    word = 2**256
    if not (r < 2**128 and 3*SUPPLY < 2**96 and (6*r)**2 < word
            and (6*r)**4 < word**2 and rate*3*r*27*r**3 < word**2
            and rate*(CAP+3*r) < word and 27*r*r < word
            and 27*2**121*r < word and rate*(2**121+2*r)*r < word
            and (rate//2)*27*CAP**2 > (6*r)**4):
        raise ValueError("inconsistent profile constants")


def schedules():
    """All minimum-length paths through the six permutations of three words.

    Each edge swaps the top with the second or third word. Repeating the
    same swap would immediately revisit a vertex, so edges alternate.
    """
    for start in permutations("ABC"):
        for first in (1, 2):
            path = []
            for i in range(6):
                stack = list(start)
                # Each new edge is prepended to the existing shared suffix.
                for j in reversed(range(i)):
                    k = 1 + (first - 1 + j) % 2
                    stack[0], stack[k] = stack[k], stack[0]
                path.append("".join(stack[:2]))
            yield tuple(path), start, first


def schedule(weights):
    weights = weights or {}
    names = {"swap" + a + b for a, b in permutations("ABC", 2)}
    if any(name not in names or type(w) is not int or w < 0 for name, w in weights.items()):
        raise ValueError("Stable --call-weight requires swap method names and nonnegative counts")

    def cost(row):
        return sum(i * weights.get("swap" + pair, 0) for i, pair in enumerate(row[0]))

    return min(schedules(), key=cost)


def runtime(hints=True, *, assets=None, pool=POOL, rate=6000, fee=2500, admin=2, getters=(), weights=None):
    A, B, C = assets if assets is not None else ASSETS.values()
    coins = dict(zip("ABC", (A, B, C)))
    if (any(type(n) is not int for n in (rate, fee, admin)) or
            not (512 <= rate <= 24856 and rate % 2 == 0 and 2 <= fee < 65536 and 2 <= admin < 256)):
        raise ValueError("unsupported Stable arithmetic layout")
    check_limits(rate)
    slope = rate - 1
    methods, table, mode = dispatch(getters)
    code = Image()
    emit = code.emit

    def method(name):
        m = methods[name]
        emit(f"ALIGN2 {name}: DEST")
        code.source.append(b"\x63" + m["selector"].to_bytes(4, "big"))
        emit("XOR")
        if m["size"] > 4 or m["selector"] % 256 == 0:
            emit(f"{m['size']} SIZE LT OR")
        emit(f"@reject JUMPI {name}.body:")

    def call(name, size, target):
        emit(f"@{name}.ok 32 0 {size} 28 0 {target} @token JUMP {name}.ok: DEST")

    def guess(name, initial, update):
        # Overflows or nonconvergence here only affect the trial point.
        emit(f"{initial} 10 {name}.newton: DEST SWAP1")
        emit(update)  # [remaining,t] -> [remaining,t,next]
        emit(f"DUP2 DUP2 LT ISZERO @{name}.stop JUMPI")
        emit(f"SWAP1 POP SWAP1 1 SWAP1 SUB DUP1 @{name}.newton JUMPI POP 1 ADD @probe JUMP")
        emit(f"{name}.stop: DEST POP SWAP1 POP 1 ADD")

    def solve(name, upper, initial, update):
        emit(f"@{name}.end @{name}.test")
        if hints:
            emit(f"2 0 {upper}")
            guess(name, initial, update)
            emit("@probe JUMP")
        else:
            emit(f"0 0 {upper} @loop JUMP")
        emit(f"{name}.end: DEST")

    def solver():
        # [end,test,tries,lo,hi] holds a false and a true endpoint. For Y,
        # y is a synthetic true sentinel. Returning y implies no payout.
        if hints:
            emit("probe: DEST DUP1 ISZERO @drop JUMPI DUP2 DUP2 LT @test JUMPI")
            emit("POP 1 DUP2 SUB DUP1 @test JUMPI drop: DEST POP")
        emit("loop: DEST 1 DUP3 DUP3 SUB GT ISZERO @end JUMPI")
        emit("DUP2 DUP2 ADD 1 SHR test: DEST DUP5 JUMP")
        emit("D.test: DEST")
        test_d()
        emit("@compare JUMP Y.test: DEST")
        test_y()
        emit(f"compare: DEST {GE} result: DEST @yes JUMPI SWAP2 POP")
        if hints:
            # Once all neighbouring trials are spent, resume bisection directly.
            emit("DUP3 ISZERO @loop JUMPI DUP2 1 ADD @near JUMP")
            emit("yes: DEST SWAP1 POP DUP3 ISZERO @loop JUMPI 1 DUP2 SUB")
            emit("near: DEST SWAP3 1 SWAP1 SUB SWAP3")
            emit("DUP3 DUP2 EQ DUP3 DUP3 EQ OR @drop JUMPI @test JUMP")
        else:
            emit("@loop JUMP yes: DEST SWAP1 POP @loop JUMP")
        emit("end: DEST SWAP1 POP SWAP2 POP POP SWAP1 JUMP")

    def test_d():
        # t^4 >= max(rate*S-slope*t,0) * (27*x*y*z)
        emit(f"DUP1 DUP1 MUL DUP1 {WIDE}")
        emit(f"DUP3 {slope} MUL {S} MLOAD {SAT_SUB}")
        emit(f"DUP1 {WL} MLOAD {WIDE} SWAP1 SWAP2 {WH} MLOAD MUL ADD")

    def test_y():
        # max(rate*(u+z+t)-slope*d,0) * (27*u*t*z) >= d^4
        emit(f"{D} MLOAD {slope} MUL DUP2 {rate} MUL {UZ} MLOAD ADD {SAT_SUB}")
        emit(f"{U} MLOAD 121 SHR @Y.large JUMPI DUP2 MUL {WL} MLOAD {WIDE} @Y.cmp JUMP")
        # Beyond 121 bits use three limbs. Any nonzero top limb guarantees
        # the comparison without materializing an overflowing 512-bit value.
        emit(f"Y.large: DEST DUP2 {Z} MLOAD MUL 27 MUL {WIDE}")
        emit(f"{U} MLOAD {WIDE} @Y.overflow JUMPI")
        emit(f"SWAP1 {U} MLOAD {WIDE} SWAP1 SWAP2 DUP2 ADD DUP1 SWAP2 GT ISZERO @Y.cmp JUMPI")
        emit("Y.overflow: DEST POP POP 1 @result JUMP")
        emit(f"Y.cmp: DEST {DL} MLOAD {DH} MLOAD")

    emit("0 TLOAD VALUE OR @reject JUMPI")
    if mode != "low" and type(mode) is not int:
        raise ValueError("unsupported Stable index expression")
    pick = "DUP2 31 AND" if mode == "low" else f"{mode} DUP3 MOD"
    emit(f"0 LOAD 224 SHR TABLE {pick} BYTE 1 SHL JUMP")
    emit("ALIGN2 reject: DEST 0 0 REVERT")
    method("adminFees")
    emit("4 LOAD DUP1 160 SHR @reject JUMPI SLOAD 128 SHR @reply JUMP")
    method("reserves")
    emit(f"4 LOAD DUP1 160 SHR @reject JUMPI SLOAD {LOW} @reply JUMP")
    # Coin keys are valid addresses. The all-ones slot is disjoint.
    method("totalShares")
    emit("0 NOT SLOAD 160 SHL 160 SHR reply: DEST 0 STORE 32 0 RETURN")
    for a, i in coins.items():
        for b, j in coins.items():
            if i != j:
                method(f"swap{a}{b}")
                if assets is None:
                    emit(f"{A+B+C-i-j} {j} {i} @exchange JUMP")
                else:
                    emit(f"@order{a}{b} @coins JUMP")

    for i, getter in enumerate(getters):
        method(f"getter{i}")
        emit("0 NOT SLOAD")
        for shift, op in extract(getter):
            emit(f"{shift} {op}")
        emit("@reply JUMP")

    method("seed")
    emit("0 NOT SLOAD 4 LOAD ISZERO OR CALLER ADDRESS EQ OR @reject JUMPI")
    emit("1 0 seed.lock: TSTORE")
    # ABI fit is checked when forming the first call, after the static guard.
    emit(f"{SCALE} 0 NOT DIV 4 LOAD GT @reject JUMPI")
    emit("0x23b872dd 0 STORE CALLER 32 STORE ADDRESS 64 STORE")
    emit(f"4 LOAD {SCALE} MUL DUP1 96 STORE")
    call("seedA", 100, A)
    emit("0x23b872dd 0 STORE 4 LOAD 96 STORE")
    call("seedB", 100, B)
    emit("0x23b872dd 0 STORE")
    call("seedC", 100, C)
    emit(f"DUP1 {A} SSTORE DUP1 {B} SSTORE DUP1 {C} SSTORE")
    emit("3 MUL DUP1 0 STORE CALLER 96 SHL OR 0 NOT SSTORE")
    emit(f"CALLER {SEED} 32 0 LOG2 0 0 seed.release: TSTORE STOP")

    emit("token: DEST GAS CALL ISZERO 32 RETURNDATASIZE LT OR 0 MLOAD 1 XOR OR @reject JUMPI JUMP")

    if assets is not None:
        # SWAP3 puts the continuation above the initial address triple.
        order, (x, y, z), first = schedule(weights)
        emit(f"coins: DEST {coins[y]} {coins[x]} {coins[z]} SWAP3 JUMP")
        for i in range(5, 0, -1):
            emit(f"order{order[i]}: DEST SWAP{1 + (first + i - 2) % 2}")
        emit(f"order{order[0]}:")
    emit("exchange: DEST 4 LOAD ISZERO 36 LOAD ISZERO OR CALLER ADDRESS EQ OR @reject JUMPI")
    emit(f"DUP1 {IN} STORE SLOAD DUP1 {PX} STORE {LOW} DUP1 ISZERO @reject JUMPI {X} STORE")
    emit(f"DUP1 {OUT} STORE SLOAD DUP1 {PY} STORE {LOW} DUP1 ISZERO @reject JUMPI {Y} STORE")
    emit(f"SLOAD {LOW} DUP1 ISZERO @reject JUMPI {Z} STORE")
    emit(f"1 {OUT} MLOAD {A} EQ @unit JUMPI POP {SCALE} unit: DEST {UNIT} STORE")
    emit(f"{IN} MLOAD {A} EQ @native JUMPI")
    emit(f"{SCALE} 0 NOT 15 SHR DIV 4 LOAD GT @huge JUMPI 4 LOAD {SCALE} MUL @scaled JUMP")
    emit("native: DEST 4 LOAD 241 SHR @huge JUMPI 4 LOAD")
    emit(f"scaled: DEST {X} MLOAD ADD {U} STORE")
    emit(f"{X} MLOAD {Y} MLOAD ADD {Z} MLOAD ADD {rate} MUL {S} STORE")
    emit(f"27 {X} MLOAD MUL {Y} MLOAD MUL {Z} MLOAD {WIDE} {WH} STORE {WL} STORE")
    # Newton update p=t^4/(27*x*y*z), next=t*(rate*S+3*p)/(slope*t+4*p).
    solve("D", f"{rate//2} {S} MLOAD DIV", f"{rate} {S} MLOAD DIV",
          f"{Z} MLOAD 3 MUL {Y} MLOAD 3 MUL {X} MLOAD 3 MUL DUP4 DUP1 MUL DIV DUP4 MUL DIV DUP3 MUL DIV "
          f"DUP1 4 MUL DUP3 {slope} MUL ADD SWAP1 3 MUL {S} MLOAD ADD DUP3 MUL DIV")
    emit(f"DUP1 {D} STORE DUP1 MUL DUP1 {WIDE} {DH} STORE {DL} STORE")
    emit(f"{U} MLOAD {Z} MLOAD ADD {rate} MUL {UZ} STORE")
    emit(f"{U} MLOAD {Z} MLOAD MUL 27 MUL {WL} STORE")
    if hints:
        # Approximate d^4/(27*u*z) only for the Newton hint.
        emit(f"3 {Z} MLOAD 3 MUL {U} MLOAD 3 MUL {D} MLOAD DUP1 MUL DIV")
        emit(f"{D} MLOAD MUL DIV {D} MLOAD MUL DIV {AUX} STORE")
    solve("Y", f"{Y} MLOAD", f"{Y} MLOAD",
          f"{D} MLOAD {slope} MUL DUP2 {2*rate} MUL {UZ} MLOAD ADD SUB "
          f"DUP2 DUP1 MUL {rate} MUL {AUX} MLOAD ADD DIV")
    emit("@payout JUMP huge: DEST 1")
    emit(f"payout: DEST {Y} MLOAD SUB")
    # Preserve the same proof region for small and large divisors.
    code.source.append(b"\x61" + fee.to_bytes(2, "big"))
    emit("DUP2 DIV")
    emit(f"{UNIT} MLOAD {admin} MUL DUP2 DIV {ADMIN} STORE SWAP1 SUB {UNIT} MLOAD SWAP1 DIV")
    emit(f"DUP1 36 LOAD GT @reject JUMPI {PAID} STORE")
    emit("1 0 swap.lock: TSTORE")
    emit("0x23b872dd 0 STORE CALLER 32 STORE ADDRESS 64 STORE 4 LOAD 96 STORE")
    call("collect", 100, f"{IN} MLOAD")
    emit(f"0xa9059cbb 0 STORE {PAID} MLOAD 64 STORE")
    call("send", 68, f"{OUT} MLOAD")
    # Certified transferFrom implies amount <= SUPPLY. The huge branch cannot commit.
    emit(f"{PX} MLOAD 128 SHR 128 SHL {U} MLOAD OR {IN} MLOAD SSTORE")
    emit(f"{PAID} MLOAD {ADMIN} MLOAD ADD {UNIT} MLOAD MUL")
    emit(f"{PY} MLOAD {ADMIN} MLOAD 128 SHL ADD SUB {OUT} MLOAD SSTORE")
    emit(f"{OUT} MLOAD {IN} MLOAD {PAID} MLOAD 128 STORE {ADMIN} MLOAD 160 STORE")
    emit(f"CALLER {EXCHANGE} 96 96 LOG4 0 0 swap.release: TSTORE 32 128 RETURN")

    solver()
    raw = code.link(table)
    return raw, dict(methods=methods, table=table, labels=code.labels, pool=pool, assets=[A, B, C],
                     supply=SUPPLY, scale=SCALE, scaled_cap=CAP, shift=0, hints=hints,
                     **({"mode": mode} if getters else {}))


def artifacts(hints=True, *, assets=None, pool=POOL, rate=6000, fee=2500, admin=2, getters=(), weights=None):
    raw, metadata = runtime(hints, assets=assets, pool=pool, rate=rate, fee=fee, admin=admin, getters=getters, weights=weights)
    loader = Image()
    loader.emit(f"VALUE @reject JUMPI {len(raw)} DUP1 @runtime 0 CODECOPY 0 RETURN")
    loader.emit("reject: DEST 0 0 REVERT runtime:")
    init = loader.link() + raw
    metadata.update(constructor=loader.labels, runtime_sha256=hashlib.sha256(raw).hexdigest(),
                    creation_sha256=hashlib.sha256(init).hexdigest())
    return {"../Hence/Stable/Code.lean": lean_module("Stable", raw, init, metadata["labels"]["reject"]),
            "stable.creation.hex": "0x" + init.hex() + "\n", "stable.runtime.hex": "0x" + raw.hex() + "\n",
            "stable.json": json.dumps(metadata, indent=2) + "\n"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for name, data in artifacts().items():
        path = HERE / name
        if args.write:
            path.write_text(data)
        elif data != path.read_text():
            raise ValueError("stale artifact " + name)
