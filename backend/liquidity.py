"""Untrusted Cancun emitter for the two-asset pool with transferable LP shares."""
import argparse
import hashlib
import json

from generate import HERE, Image, SUPPLY, TRANSFER, lean_module
from v1 import A, B, CAP, METHODS as ORIGINAL, POOL, SEED, dispatch, emit_call, emit_method, emit_trades
import v1

METHODS = {
    **ORIGINAL,
    "provide(uint256,uint256,uint256)": 0x27f83cd3,
    "remove(uint256,uint256,uint256)": 0x7ed72fda,
    "transfer(address,uint256)": 0xa9059cbb,
}
PROVIDED = "0x55d5f53f933eb2cf9823f7274a6ad3e9b023119b87bd438ee22082ac34c164b6"
REMOVED = "0xbcb7a68487c2844b2b3592fcced046a995de2d449f918b5a490fa95ad078a97f"
SHIFT = 23
LIMIT = 10**36
ADDRESS = "4 LOAD DUP1 160 SHR @reject JUMPI"


def runtime(pool=POOL, asset_a=A, asset_b=B):
    links = (pool, asset_a, asset_b)
    if len(set(links)) != 3 or not all(10 < n < 2**160 for n in links):
        raise ValueError('expected distinct addresses outside the Cancun precompile range')
    methods, table = dispatch(METHODS, SHIFT)
    code = Image()
    emit = code.emit

    def method(name):
        emit_method(emit, methods, name)

    def call(name, size, target):
        emit_call(emit, name, size, target)

    if not (SUPPLY * LIMIT + LIMIT < 2**256 and SUPPLY < LIMIT < 2**128):
        raise ValueError("invalid share/reserve arithmetic bounds")

    emit("0 TLOAD VALUE OR @reject JUMPI")
    emit(f"0 LOAD 224 SHR TABLE DUP2 {SHIFT} SHR 31 AND BYTE 1 SHL JUMP")
    emit("ALIGN2 reject: DEST 0 0 REVERT")

    method("balanceOf")
    emit(f"{ADDRESS} 2 ADD SLOAD @reply JUMP")
    method("totalShares")
    emit("1 SLOAD @reply JUMP")
    method("reservesB")
    emit("0 SLOAD 128 SHR @reply JUMP")
    method("reservesA")
    emit("0 SLOAD 128 SHL 128 SHR reply: DEST 0 STORE 32 0 RETURN")

    for name, flag, token in [("swapA", 0, asset_a), ("swapB", 0, asset_b), ("buyB", 1, asset_a), ("buyA", 1, asset_b)]:
        method(name)
        emit(f"{flag} {token} @quote JUMP")

    method("seed")
    emit("1 SLOAD @reject JUMPI 4 LOAD ISZERO 36 LOAD ISZERO OR @reject JUMPI @initial JUMP")
    method("provide")
    emit("@deposit JUMP")
    method("remove")
    emit("@withdraw JUMP")
    method("transfer")
    emit(ADDRESS)
    emit("DUP1 ISZERO DUP2 ADDRESS EQ OR CALLER ISZERO OR @reject JUMPI")
    emit("36 LOAD DUP1 ISZERO @lp.log JUMPI")
    emit("CALLER 2 ADD DUP1 SLOAD DUP1 DUP4 GT @reject JUMPI")
    # [recipient, units, source slot, amount]. Self-transfers still check solvency and emit.
    emit("SWAP2 DUP4 CALLER EQ @lp.log JUMPI")
    emit("DUP1 SWAP3 SUB SWAP1 SSTORE DUP2 2 ADD DUP1 SLOAD DUP3 ADD SWAP1 SSTORE")
    emit(f"lp.log: DEST 0 STORE 4 LOAD CALLER {TRANSFER} 32 0 LOG3")
    emit("1 0 STORE 32 0 RETURN")
    emit("ALIGN2")
    emit_trades(emit, call, asset_a, asset_b)

    emit("initial: DEST CALLER ISZERO CALLER ADDRESS EQ OR @reject JUMPI")
    emit("1 0 seed.lock: TSTORE")
    emit("0x23b872dd 0 STORE CALLER 32 STORE ADDRESS 64 STORE 4 LOAD 96 STORE")
    call("seedA", 100, asset_a)
    emit("0x23b872dd 0 STORE 36 LOAD 96 STORE")
    call("seedB", 100, asset_b)
    emit("4 LOAD DUP1 0 STORE DUP1 36 LOAD DUP1 32 STORE 128 SHL OR")
    emit("0 SSTORE DUP1 1 SSTORE CALLER 2 ADD SSTORE")
    emit(f"CALLER {SEED} 64 0 LOG2 0 0 seed.release: TSTORE STOP")

    for incoming in (True, False):
        name = "provide" if incoming else "remove"
        if incoming:
            emit("deposit: DEST 1 SLOAD DUP1 ISZERO 4 LOAD ISZERO OR @reject JUMPI")
            emit(f"DUP1 {LIMIT} SUB 4 LOAD GT @reject JUMPI")
            emit("CALLER ISZERO CALLER ADDRESS EQ OR @reject JUMPI 0 SLOAD")
        else:
            emit("withdraw: DEST 4 LOAD ISZERO CALLER ISZERO OR CALLER ADDRESS EQ OR @reject JUMPI")
            emit("CALLER 2 ADD SLOAD DUP1 4 LOAD GT @reject JUMPI 1 SLOAD 0 SLOAD")

        # Bottom to top: [lp (remove only), shares, packed]. Quotients round
        # up for deposits, down for withdrawals. Both use pre-call reserves.
        emit(f"{name}.quote: DUP2 DUP2 128 SHL 128 SHR 4 LOAD MUL")
        if incoming:
            emit("DUP4 ADD 1 SWAP1 SUB")
        emit("DIV 36 LOAD DUP2")
        emit(("GT" if incoming else "LT") + " @reject JUMPI")
        emit("DUP3 DUP3 128 SHR 4 LOAD MUL")
        if incoming:
            emit("DUP5 ADD 1 SWAP1 SUB")
        emit("DIV 68 LOAD DUP2")
        emit(("GT" if incoming else "LT DUP2 DUP4 OR ISZERO OR") + " @reject JUMPI")

        # [lp?, shares, packed, a, b]. Both token transfers are mandatory,
        # including an individual zero payout on a one-sided withdrawal.
        emit(f"1 0 {name}.lock: TSTORE")
        selector, recipient, offset = (("0x23b872dd", "ADDRESS 64 STORE", 96) if incoming
                                       else ("0xa9059cbb", "", 64))
        # Retain the selector and request size for the second leg. Both paths
        # call A then B, with transferFrom using 100 bytes and transfer 68.
        emit(f"{selector} DUP1 0 STORE CALLER 32 STORE {recipient} DUP3 {offset} STORE {offset+4}")
        if incoming:
            emit("dual: DEST")
            call("pairedA", "DUP3", asset_a)
            emit("SWAP1 0 STORE DUP2 4 DUP3 SUB STORE")
            call("pairedB", "DUP3", asset_b)
            emit("68 EQ @burn JUMPI")
        else:
            emit("@dual JUMP burn: DEST")

        # Successful calls to the specified assets imply that both halves
        # fit 128 bits before and after the packed addition or subtraction.
        emit("4 LOAD 0 STORE DUP2 32 STORE DUP1 64 STORE 128 SHL OR")
        if incoming:
            emit("ADD 0 SSTORE 4 LOAD ADD 1 SSTORE")
            emit("CALLER 2 ADD DUP1 SLOAD 4 LOAD ADD SWAP1 SSTORE")
        else:
            emit("SWAP1 SUB 0 SSTORE 4 LOAD SWAP1 SUB 1 SSTORE")
            emit("4 LOAD SWAP1 SUB CALLER 2 ADD SSTORE")
        emit(f"CALLER {PROVIDED if incoming else REMOVED} 96 0 LOG2 0 0 {name}.release: TSTORE STOP")

    raw = code.link(table)
    old, meta = v1.runtime()
    start = meta["labels"]["quote"]
    if (asset_a, asset_b) == (A, B) and (code.labels["reject"] != meta["labels"]["reject"] or code.labels["quote"] != start
            or old[start:] != raw[start:len(old)]):
        raise ValueError(f"V1 PC or quote/settlement drifted: {code.labels}")
    return raw, dict(methods=methods, table=table, labels=code.labels, pool=pool, assets=[asset_a, asset_b],
                     supply=SUPPLY, max_shares=LIMIT, quote_cap=2**CAP, shift=SHIFT)


def artifacts(pool=POOL, asset_a=A, asset_b=B):
    raw, metadata = runtime(pool, asset_a, asset_b)
    loader = Image()
    loader.emit(f"VALUE @reject JUMPI {len(raw)} DUP1 @runtime 0 CODECOPY 0 RETURN")
    loader.emit("reject: DEST 0 0 REVERT runtime:")
    init = loader.link() + raw
    metadata.update(constructor=loader.labels, runtime_sha256=hashlib.sha256(raw).hexdigest(),
                    creation_sha256=hashlib.sha256(init).hexdigest())
    return {"../FormalEVM/Liquidity/Code.lean": lean_module("Liquidity", raw, init, metadata["labels"]["reject"]),
            "liquidity.creation.hex": "0x" + init.hex() + "\n", "liquidity.runtime.hex": "0x" + raw.hex() + "\n",
            "liquidity.json": json.dumps(metadata, indent=2) + "\n"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for name, data in artifacts().items():
        path = HERE / name
        if args.write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(data)
        elif data != path.read_text():
            raise ValueError("stale artifact " + name)
