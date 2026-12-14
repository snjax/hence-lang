"""Propose specialized Curve LP runtime, initcode and straight-line proof blocks."""
import argparse
import json

from generate import Image, TRANSFER, dispatch, lean_module
import lp
from segments import render

ROOT = lp.ROOT
PROFILE = b"Curve.fi DAI/USDC/USDT", b"3Crv", 18, 0
# Direct balance slots end at 2^160+1, allowance hashes start at 2^161.
META, NAME, EXTRA, SYMBOL = [f"{n} 157 SHL" for n in (9, 10, 11, 12)]
FAIL = "@reject JUMPI"


def entries():
    table, rows = dispatch()
    for name, tag, size in [
        ("set_minter", 0x1652e9fc, 36), ("set_name", 0xe1430e06, 68),
        ("minter", 0x07546172, 4), ("mint", 0x40c10f19, 68), ("burnFrom", 0x79cc6790, 68),
    ]:
        rows[name] = dict(selector=tag, size=size)
        i = tag >> 27
        if name == "minter":
            assert table[i] == "name"
            table[i] = "split"
        elif table[i] == "reject":
            table[i] = name
        else:
            raise ValueError("unexpected selector collision")
    return table, rows


def creation(rt, name, symbol, digits, quantity):
    if type(name) is not bytes or len(name) > 64 or type(symbol) is not bytes or len(symbol) > 32:
        raise ValueError("name and symbol require at most 64 and 32 bytes")
    if type(digits) is not int or not 0 <= digits <= 77:
        raise ValueError("scale exceeds one word")
    if type(quantity) is not int or not 0 <= quantity * 10**digits < 2**256:
        raise ValueError("initial issuance exceeds one word")
    image = Image()
    emit = image.emit
    emit("VALUE @deny JUMPI CALLER 0 SSTORE")
    meta = digits | (len(name) << 8) | (len(symbol) << 16)
    if meta:
        emit(f"{meta} {META} SSTORE")
    for key, string in [(NAME, name[:32]), (EXTRA, name[32:]), (SYMBOL, symbol)]:
        if n := int.from_bytes(string, "big"):
            emit(f"{n}")
            if len(string) < 32:
                emit(f"{8*(32-len(string))} SHL")
            emit(f"{key} SSTORE")
    if quantity:
        emit(f"{quantity*10**digits} DUP1 1 SSTORE DUP1 CALLER 2 ADD SSTORE 0 STORE")
    emit(f"CALLER 0 {TRANSFER} 32 0 LOG3")
    emit(f"{len(rt)} DUP1 @runtime 0 CODECOPY 0 RETURN deny: DEST 0 0 REVERT runtime:")
    return image.link() + rt


def access(emit):
    emit(f"4 LOAD DUP1 160 SHR DUP2 ISZERO OR {FAIL}")
    emit(f"0 SLOAD CALLER XOR {FAIL} 36 LOAD")


def issue(emit):
    emit("doMint: DEST")
    access(emit)
    emit(f"1 SLOAD DUP1 DUP3 ADD DUP2 DUP2 LT {FAIL} 1 SSTORE POP")
    emit("DUP2 2 ADD DUP1 SLOAD DUP3 ADD SWAP1 SSTORE SWAP1 0 @sent JUMP")
    emit("doBurn: DEST")
    access(emit)
    emit(f"DUP2 2 ADD DUP1 SLOAD DUP3 DUP2 LT {FAIL} DUP3 SWAP1 SUB SWAP1 SSTORE")
    emit("1 SLOAD DUP2 SWAP1 SUB 1 SSTORE SWAP1 0 SWAP1 @sent JUMP")
    emit(f"reassign: DEST 4 LOAD DUP1 160 SHR {FAIL} 0 SLOAD CALLER XOR {FAIL} 0 SSTORE STOP")


def readers(emit):
    # The first word of the reply is always the offset of the length field.
    def prefix(key, bits):
        emit(f"32 0 STORE {META} SLOAD {bits} SHR 255 AND DUP1 32 STORE")
        emit(f"DUP1 ISZERO @emptyText JUMPI {key} SLOAD 64 STORE")
    emit("readName: DEST")
    prefix(NAME, 8)
    emit(f"32 LT ISZERO @oneWord JUMPI {EXTRA} SLOAD 96 STORE 128 0 RETURN")
    emit("readSymbol: DEST")
    prefix(SYMBOL, 16)
    emit("POP oneWord: DEST 96 0 RETURN emptyText: DEST 64 0 RETURN")


def rename(emit):
    # Each offset is relative to byte 4. Accept unaligned/overlapping strings,
    # extra bytes and dirty right padding. Neither offset nor length may wrap.
    emit("rename: DEST")
    for off, bound in [(4, 64), (36, 32)]:
        emit(f"{off} LOAD DUP1 64 SHR {FAIL} 4 ADD DUP1 LOAD DUP1 {bound} LT {FAIL}")
        emit(f"SWAP1 32 ADD SWAP1 DUP2 DUP2 ADD SIZE LT {FAIL}")
    # Stack is now [symbolLength, symbolData, nameLength, nameData].
    # Resolve owner via STATICCALL before any write, using only 32 bytes of memory.
    emit("0x8da5cb5b 224 SHL 0 STORE 32 0 4 0 0 SLOAD ownerGas: GAS STATICCALL")
    emit(f"ISZERO 32 RETURNDATASIZE LT OR 0 MLOAD CALLER XOR OR {FAIL}")
    emit(f"DUP1 16 SHL DUP4 8 SHL OR {META} SLOAD 255 AND OR {META} SSTORE")
    emit(f"8 MUL 256 SUB SWAP1 LOAD DUP2 SHR SWAP1 SHL {SYMBOL} SSTORE")
    emit("DUP1 32 LT @wide JUMPI")
    emit(f"8 MUL 256 SUB SWAP1 LOAD DUP2 SHR SWAP1 SHL {NAME} SSTORE STOP")
    emit(f"wide: DEST DUP2 LOAD {NAME} SSTORE")
    emit(f"8 MUL 512 SUB SWAP1 32 ADD LOAD DUP2 SHR SWAP1 SHL {EXTRA} SSTORE STOP")


def runtime():
    table, rows = entries()
    img = Image()
    emit = img.emit

    def method(name, aligned=True):
        row = rows[name]
        if aligned:
            emit("ALIGN2")
        emit(f"{name}: DEST {row['selector']} XOR VALUE OR")
        if row["size"] > 4:
            emit(f"{row['size']} SIZE LT OR")
        emit(f"{FAIL} {name}.body:")

    emit("0 LOAD 224 SHR TABLE DUP2 27 SHR BYTE 1 SHL JUMP")
    emit("ALIGN2 reject: DEST 0 0 REVERT reply: DEST 0 STORE 32 0 RETURN")
    emit(f"ALIGN2 split: DEST DUP1 {rows['name']['selector']} EQ @name JUMPI")
    method("minter", aligned=False)
    emit("0 SLOAD @reply JUMP")
    method("decimals")
    emit(f"{META} SLOAD 255 AND @reply JUMP")
    for name, target in (("name", "readName"), ("symbol", "readSymbol"),
                         ("set_name", "rename"), ("set_minter", "reassign"),
                         ("mint", "doMint"), ("burnFrom", "doBurn")):
        method(name)
        emit(f"@{target} JUMP")
    lp.ledger(emit, method,
              before_approval=f"DUP1 readOld: SLOAD reset: ISZERO DUP3 ISZERO OR ISZERO {FAIL}",
              before_spend="0 issuer: SLOAD delegated: CALLER EQ @sent JUMPI checkLimit:",
              after_limit="full: DUP1 NOT ISZERO @infinite JUMPI")
    emit("infinite: DEST POP POP @sent JUMP infiniteEnd:")
    issue(emit)
    readers(emit)
    rename(emit)
    return img.link(table), img.labels


def artifacts():
    rt, labels = runtime()
    init = creation(rt, *PROFILE)
    yield "backend/curve_lp.runtime.hex", rt.hex() + "\n"
    yield "backend/curve_lp.creation.hex", init.hex() + "\n"
    yield "backend/curve_lp.json", json.dumps(labels, indent=2) + "\n"
    code = lean_module("CurveLP", rt, init, labels["reject"])
    yield "FormalEVM/CurveLP/Code.lean", code.replace("curvelp.py", "curve_lp.py")
    yield "FormalEVM/CurveLP/Binding.lean", lp.binding("FormalEVM.CurveLP", labels, shared=True)
    def path(name, start, end, stack="", memory=()):
        return name, labels[start], labels[end], stack, memory
    fragments = lp.ledger_paths(labels, guarded=True) + [
        path("reset", "reset", "approveWrite", "v k n n a b", ["a", "b"]),
        path("issuer", "spend", "issuer", "a b n"),
        path("bypass", "delegated", "checkLimit", "v a b n"),
        path("maximum", "full", "allowed", "v k a b n", ["x", "y"]),
        path("infinite", "infinite", "infiniteEnd", "v k a b n", ["x", "y"]),
    ]
    yield "FormalEVM/CurveLP/Segments.lean", render(
        "FormalEVM.CurveLP.Paths", fragments, code=rt,
        imports=["FormalEVM.CurveLP.Code", "FormalEVM.Proof.Blocks"])

    def block(name, specs):
        return f"FormalEVM/CurveLP/{name}.lean", render(
            "FormalEVM.CurveLP.Paths", [(*s, ()) if len(s) == 4 else s for s in specs], code=rt,
            imports=["FormalEVM.CurveLP.Code", "FormalEVM.Proof.Blocks"])

    yield block("IssueBlocks", [
        ("mintEntry", 205, 209, ""), ("mintGuard", 653, 667, ""),
        ("mintLoad", 667, 668, "a"), ("mintAuth", 669, 674, "v a"),
        ("getSupply", 674, 679, "a"), ("mintLimit", 680, 689, "v n a"),
        ("putSupply", 689, 691, "u v n a"), ("getOwner", 692, 698, "v n a"),
        ("putOwner", 699, 702, "v k n a"), ("mintLog", 703, 709, "n a"),
        ("burnEntry", 227, 231, ""), ("burnGuard", 709, 723, ""),
        ("burnLoad", 723, 724, "a"), ("burnAuth", 725, 730, "v a"),
        ("getHolder", 730, 738, "a"), ("burnLimit", 739, 745, "v k n a"),
        ("putHolder", 745, 749, "v k n a"), ("readSupply", 750, 752, "n a"),
        ("cutSupply", 753, 758, "v n a"), ("burnLog", 759, 766, "n a"),
        ("setEntry", 183, 187, ""), ("setGuard", 766, 777, ""),
        ("setLoad", 777, 778, "a"), ("setAuth", 779, 784, "v a"),
        ("setOwner", 784, 785, "a")
    ])
    yield block("ReadBlocks", [
        ("minterKey", 83, 84, ""), ("minterWord", 85, 88, "v"),
        ("precisionKey", 100, 105, ""), ("precisionWord", 106, 112, "v"),
        ("nameEntry", 124, 128, ""), ("nameLoad", 787, 797, ""),
        ("nameLength", 798, 814, "v", ["a"]), ("nameHead", 814, 819, "n", ["a", "b"]),
        ("nameSize", 820, 831, "v n", ["a", "b"]), ("nameTail", 831, 836, "", ["a", "b", "x"]),
        ("namePair", 837, 843, "y", ["a", "b", "x"]),
        ("symbolEntry", 140, 144, ""), ("symbolLoad", 844, 854, ""),
        ("symbolLength", 855, 871, "v", ["a"]), ("symbolHead", 871, 876, "n", ["a", "b"]),
        ("symbolDone", 877, 881, "v n", ["a", "b"]),
        ("shortText", 881, 885, "", ["a", "b", "x"]), ("emptyText", 886, 890, "n", ["a", "b"])
    ])
    yield block("RenameBlocks", [
        ("renameEntry", 161, 165, ""),
        ("firstOffset", 891, 902, ""), ("firstSize", 902, 914, "d"),
        ("firstEnd", 914, 927, "n o"), ("secondOffset", 927, 937, "u x"),
        ("secondSize", 937, 949, "d u x"), ("secondEnd", 949, 962, "n o u x"),
        ("ownerInput", 962, 979, "v y u x"),
        ("headerLoad", 996, 1010, "v y u x", ["a"]),
        ("headerWrite", 1011, 1020, "d l v y u x", ["a"]),
        ("symbolWrite", 1021, 1039, "v y u x", ["a"]),
        ("checkWide", 1040, 1048, "u x", ["a"]),
        ("singleWrite", 1048, 1066, "u x", ["a"]),
        ("firstWrite", 1068, 1076, "u x", ["a"]),
        ("lastWrite", 1077, 1098, "u x", ["a"])
    ])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for rel, expected in artifacts():
        path = ROOT / rel
        if args.check:
            if path.read_text() != expected:
                raise SystemExit("outdated " + rel)
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
