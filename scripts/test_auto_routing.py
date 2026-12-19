"""Full selector checks across sparse dispatch tables and short calldata."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from test_auto import ROOT, WORK, auto, checked_image, literal, parse, trial

# Each of these selectors ends in 00. The last one is exactly 00000000.
CASES = [
    ("v156()", [], 93),
    ("arm1(address)", [2**160-1], 2**160-1),
    ("arm398(uint256)", [2**256-1], 2**256-1),
    ("arm288(bool)", [1], 1),
    ("read36(bool,address)", [0, 37], 37),
    ("blockHashAddendsInexpansible(uint256)", [29], 29),
]


def source(count):
    assert count >= len(CASES)
    more = "\n".join(f"  external pure fee{i}() = {i}" for i in range(count-len(CASES)))
    return f"""contract Catalogue {{
  external pure v156() = 93
  external pure arm1(a: address) = a
  external pure arm398(x: Nat) = x
  external pure arm288(b: bool) = b
  external pure read36(b: bool, a: address) = a
  external pure blockHashAddendsInexpansible(x: Nat) = x
{more}
}}
""".encode()


def shorten(image):
    code = bytearray(image.runtime)
    pc = image.entries[0]
    assert code[pc:pc+4] == bytes.fromhex("5b600436")
    code[pc+2] = 3
    image.runtime = bytes(code)


def alter(image):
    code = bytearray(image.runtime)
    pc = code.index(bytes.fromhex("80633b3c14001461"))
    code[pc+5] = 1
    image.runtime = bytes(code)


def duplicate(base):
    # Independent ABI signatures with the same selector must never compile.
    raw = source(12).replace(b"fee0()", b"buyAndFree22457070633(x: Nat)")
    data = parse(raw)
    assert data["selectors"].count(0) == 2
    try:
        auto.prepare(base, raw, data)
    except ValueError as error:
        assert "distinct selectors" in str(error)
    else:
        raise AssertionError("accepted ambiguous ABI")


def anvil(folder, count):
    sys.path.insert(0, str(ROOT/"bench"))
    from run import chain, toolchain, word
    toolchain.activate()
    init = literal(folder, "creation.hex", 49152)
    with chain.anvil() as rpc:
        sender = rpc.call("eth_accounts")[0]
        tx = rpc.send({"from": sender, "gas": hex(5_000_000), "data": "0x"+init.hex()})
        assert tx["status"] == "0x1"
        address = tx["contractAddress"]
        requests = 0

        def check(data, value=0, result=None):
            nonlocal requests
            out = rpc.query({"from": sender, "to": address, "value": hex(value), "data": "0x"+data.hex()})
            expected = (False, "0x") if result is None else (True, "0x"+word(result).hex())
            assert out == expected, (data, value, out, expected)
            requests += 1

        for j, (signature, args, result) in enumerate(
                CASES + [(f"fee{i}()", [], i) for i in range(count-len(CASES))]):
            tag = bytes.fromhex(rpc.keccak(signature.encode())[2:10])
            if j < len(CASES):
                assert tag[-1] == 0
            data = tag+b"".join(map(word, args))
            for size in range(len(data)):
                check(data[:size])
            check(data, 1)
            check(data, result=result)
            check(data+b"\xef", result=result)
            check(data+word(1), result=result)
            check(tag[:3]+bytes([tag[-1]^1])+data[4:])
            for i, ty in enumerate(signature[signature.index("(")+1:-1].split(",")):
                if ty in ("address", "bool"):
                    dirty = args.copy()
                    dirty[i] = 2**160 if ty == "address" else 2
                    check(tag+b"".join(map(word, dirty)))
        print(f"Anvil   {requests} selector, width, payment and trailing-data checks")


def main(args):
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        root = Path(tmp)
        duplicate(root)
        count = 36 if args.stress else 12
        folder = root/"mixed"
        if args.stress:
            # Also replay the generated proof against an independent request
            # over the source and actual code images via leanchecker.
            path = root/"Catalogue.hence"
            path.write_bytes(source(count))
            auto.build(path, folder)
            image = checked_image(folder, parse(source(count)))
        else:
            image = trial(folder, f"{count} mixed selectors", source(count))
        assert image.mode not in ("linear", "compact", "fused", "local")
        assert all(a+12 == b for a, b in zip(image.entries[:len(CASES)], image.starts))
        from backend import bucket
        try:
            bucket.prefix({0: 99}, None, "high")
        except ValueError as error:
            assert "size guard" in str(error)
        else:
            raise AssertionError("unguarded public table admitted padded short calldata")
        if args.anvil:
            anvil(folder, count)
        for label, mutation in (("Truncated selector accepted", shorten), ("Wrong tag", alter)):
            trial(root/label, label, source(6), reject=True, reason="false", fault=mutation)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stress", action="store_true",
                        help="36 methods plus leanchecker replay of the delivery proof")
    parser.add_argument("--anvil", action="store_true")
    main(parser.parse_args())
