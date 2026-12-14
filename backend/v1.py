"""Untrusted Cancun code generator for the two-Token V1 deployment profile."""
import argparse
import hashlib
import json

from generate import HERE, Image, SUPPLY, lean_module


POOL, A, B = 256, 30, 40
METHODS = {
    "seed(uint256,uint256)": 0x166a00e4,
    "reservesA()": 0x9f31edd5,
    "reservesB()": 0x9a79f031,
    "totalShares()": 0x3a98ef39,
    "balanceOf(address)": 0x70a08231,
    "swapA(uint256,uint256)": 0x95fbc11e,
    "swapB(uint256,uint256)": 0x219ca7e8,
    "buyA(uint256,uint256)": 0xd16e97ab,
    "buyB(uint256,uint256)": 0xbe70310e,
}
SWAP = "0xfa2dda1cc1b86e41239702756b13effbc1a092b5c57e3ad320fbe4f3b13fe235"
SEED = "0xcfbc75cbfc5b8b5055f9bbb6b60bdf5394eb8dc9a09770d5deedd7d4f82d7916"
SHIFT = 25
CAP = 161


def dispatch(signatures=METHODS, shift=SHIFT):
    methods = {}
    table = ["reject"] * 32
    for signature, selector in signatures.items():
        name, args = signature[:-1].split("(")
        size = 4 + 32 * len(args.split(",")) if args else 4
        slot = selector >> shift & 31
        if table[slot] != "reject" or not selector % 256:
            raise ValueError(f"selector precondition failed for {signature}")
        table[slot] = name
        methods[name] = dict(signature=signature, selector=selector, slot=slot, size=size)
    return methods, table


def emit_method(emit, methods, name):
    m = methods[name]
    emit(f"ALIGN2 {name}: DEST {m['selector']} XOR")
    # Every selector ends with a nonzero byte, ruling out calls shorter than four bytes.
    if m["size"] > 4:
        emit(f"{m['size']} SIZE LT OR")
    emit(f"@reject JUMPI {name}.body:")


def emit_call(emit, name, size, target):
    # [28..32) contains the selector and [32..32+args) whole ABI words.
    # Only the first word of the reply is required. Extra bytes are ignored.
    emit(f"32 0 {size} 28 0 {target} GAS {name}.call: CALL")
    emit(f"ISZERO 32 RETURNDATASIZE LT OR 0 MLOAD 1 XOR OR @reject JUMPI {name}.ok:")


def share_constants(a, b):
    # Full addresses dominate deployment cost. Share one literal between
    # the two price entries and reuse it for selected seed transfers.
    return min(a, b) >= 2**152


def emit_prices(emit, method, a, b):
    for name, flag, token in [("swapA", 0, a), ("swapB", 0, b), ("buyB", 1, a), ("buyA", 1, b)]:
        method(name)
        label = "constA" if token == a else "constB"
        if not share_constants(a, b):
            emit(f"{flag} {token} @quote JUMP")
        elif flag:
            emit(f"1 @quote {label}: DEST {token} SWAP1 JUMP")
        else:
            emit(f"0 @quote @{label} JUMP")


def seed_target(a, b, side):
    if share_constants(a, b):
        return f"@ret{side} @const{side} JUMP ret{side}: DEST"
    return a if side == "A" else b


def emit_trades(emit, call, a=A, b=B, *, net_permille=997):
    # Only the two dispatch literals reach either orientation test.
    # A bit present in A alone selects the same edge at both sites.
    bits = a & ~b & 255
    select = f"{bits & -bits} AND" if bits and a > 255 else f"{a} EQ"
    # Stack in comments is bottom to top. For swaps flag=0, for buys flag=1.
    emit(f"quote: DEST 0 SLOAD DUP1 128 SHR SWAP1 128 SHL 128 SHR DUP3 {select} @ordered JUMPI SWAP1")
    emit("ordered: DEST DUP1 ISZERO CALLER ADDRESS EQ OR @reject JUMPI DUP4 @buy JUMPI")
    # flag, inputAsset, y, x. For dx >= 2^161, exactIn = y-1 for positive y.
    # Clamp only the quote. The token sees the full unmodified amount.
    emit(f"36 LOAD ISZERO @reject JUMPI 4 LOAD DUP1 {CAP} SHR @clamp JUMPI")
    emit(f"net: DEST {net_permille} MUL DUP1 DUP3 1000 MUL ADD DUP4 DUP3 MUL DIV SWAP1 POP")
    emit("36 LOAD DUP2 LT @reject JUMPI 4 LOAD @settle JUMP")
    emit(f"clamp: DEST POP 1 {CAP} SHL @net JUMP")

    emit("buy: DEST 4 LOAD DUP1 ISZERO DUP4 DUP3 LT ISZERO OR @reject JUMPI")
    # flag, inputAsset, y, x, dy. V1 adds one even on exact division.
    emit(f"DUP1 DUP4 SUB {net_permille} MUL DUP2 DUP4 MUL 1000 MUL DIV 1 ADD 36 LOAD DUP2 GT @reject JUMPI")

    # flag, inputAsset, y, x, dy, dx. Keep the lock through both external calls.
    emit("settle: DEST 1 0 trade.lock: TSTORE")
    emit("0x23b872dd 0 STORE CALLER 32 STORE ADDRESS 64 STORE DUP1 96 STORE")
    call("collect", 100, "DUP10")
    emit("0xa9059cbb 0 STORE DUP2 64 STORE")
    call("send", 68, f"DUP10 {a ^ b} XOR")
    emit(f"DUP1 32 STORE DUP5 CALLER {SWAP} 64 32 LOG3")
    emit(f"SWAP1 SWAP2 ADD SWAP2 SUB DUP3 {select} @pack JUMPI SWAP1")
    # flag, inputAsset, reserveA, reserveB. Both <= SUPPLY by the certified Token profile.
    emit("pack: DEST 128 SHL OR 0 SSTORE POP 0 0 trade.release: TSTORE")
    emit("32 SWAP1 5 SHL 64 SUB RETURN")


def validate_pool(pool, asset_a, asset_b):
    links = (pool, asset_a, asset_b)
    if len(set(links)) != 3 or not all(10 < n < 2**160 for n in links):
        raise ValueError('expected distinct addresses outside the Cancun precompile range')


def runtime(pool=POOL, asset_a=A, asset_b=B, *, net_permille=997):
    validate_pool(pool, asset_a, asset_b)
    methods, table = dispatch()
    code = Image()
    emit = code.emit

    def method(name):
        emit_method(emit, methods, name)

    def call(name, size, target):
        emit_call(emit, name, size, target)

    if type(net_permille) is not int or not 0 < net_permille < 1000:
        raise ValueError("expected a positive fee and net input")
    if not (1000 * SUPPLY**2 < net_permille * 2**CAP and net_permille * 2**CAP * SUPPLY < 2**256
            and 1000 * SUPPLY + net_permille * 2**CAP < 2**256 and 1000 * SUPPLY**2 < 2**256
            and SUPPLY < 2**128):
        raise ValueError("invalid bound for the fixed asset profile")

    emit("0 TLOAD VALUE OR @reject JUMPI")
    emit(f"0 LOAD 224 SHR TABLE DUP2 {SHIFT} SHR 31 AND BYTE 1 SHL JUMP")
    emit("ALIGN2 reject: DEST 0 0 REVERT")

    # Only one provider can ever be issued units. Its owner is stored in slot 2.
    method("balanceOf")
    emit("4 LOAD DUP1 160 SHR @reject JUMPI 2 SLOAD EQ @shares JUMPI 0 @reply JUMP")
    method("totalShares")
    emit("shares: DEST 1 SLOAD 128 SHL 128 SHR 0 STORE 32 0 RETURN")
    method("reservesB")
    emit("0 SLOAD 128 SHR @reply JUMP")
    method("reservesA")
    emit("0 SLOAD 128 SHL 128 SHR reply: DEST 0 STORE 32 0 RETURN")

    emit_prices(emit, method, asset_a, asset_b)

    method("seed")
    # An issued pool can reject a second seed before loading either amount.
    emit("1 SLOAD @reject JUMPI")
    emit("4 LOAD ISZERO 36 LOAD ISZERO OR CALLER ADDRESS EQ OR @reject JUMPI")
    emit("1 0 seed.lock: TSTORE")
    emit("0x23b872dd 0 STORE CALLER 32 STORE ADDRESS 64 STORE 4 LOAD 96 STORE")
    call("seedA", 100, seed_target(asset_a, asset_b, "A"))
    emit("0x23b872dd 0 STORE 36 LOAD 96 STORE")
    # Keep B inline to avoid a second jump on the single-provider seed path.
    call("seedB", 100, asset_b)
    emit("4 LOAD DUP1 0 STORE 36 LOAD DUP1 32 STORE 128 SHL OR")
    emit("DUP1 0 SSTORE 1 SSTORE CALLER 2 SSTORE")
    emit(f"CALLER {SEED} 64 0 LOG2 0 0 seed.release: TSTORE STOP")

    emit_trades(emit, call, asset_a, asset_b, net_permille=net_permille)
    raw = code.link(table)
    return raw, dict(methods=methods, table=table, labels=code.labels, pool=pool, assets=[asset_a, asset_b],
                     supply=SUPPLY, quote_cap=2**CAP, shift=SHIFT)


def artifacts(pool=POOL, asset_a=A, asset_b=B, *, net_permille=997):
    raw, metadata = runtime(pool, asset_a, asset_b, net_permille=net_permille)
    loader = Image()
    loader.emit(f"VALUE @reject JUMPI {len(raw)} DUP1 @runtime 0 CODECOPY 0 RETURN")
    loader.emit("reject: DEST 0 0 REVERT runtime:")
    init = loader.link() + raw
    metadata.update(constructor=loader.labels, runtime_sha256=hashlib.sha256(raw).hexdigest(),
                    creation_sha256=hashlib.sha256(init).hexdigest())
    return {"../FormalEVM/V1/Code.lean": lean_module("V1", raw, init, metadata["labels"]["reject"]),
            "v1.creation.hex": "0x" + init.hex() + "\n", "v1.runtime.hex": "0x" + raw.hex() + "\n",
            "v1.json": json.dumps(metadata, indent=2) + "\n"}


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
