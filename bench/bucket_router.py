"""Measure selector dispatch only, with distinct constant-return bodies on Cancun Anvil."""
import argparse
from pathlib import Path
import sys

from run import chain, check_gas_schedule, execute, intrinsic, isolated, toolchain, word

sys.path.insert(0, str(toolchain.ROOT / "backend"))
import bucket

OUT = Path(__file__).resolve().parent / "results/router"
ADDRESS = "0x" + "00" * 18 + "feed"


def linear(bodies, fallback):
    # No size/value checks at this stage, exactly as for the bucket router.
    size = 5 + 11 * len(bodies) + (6 if fallback else 0) + 3
    positions, tail = {}, bytearray()
    for tag, body in bodies.items():
        positions[tag] = size + len(tail)
        tail += b"\x5b" + body
    pc = None
    if fallback:
        pc = size + len(tail)
        tail += b"\x5b" + fallback
    front = bytes.fromhex("5f3560e01c") + b"".join(bucket.branch(t, p) for t, p in positions.items())
    if fallback:
        front += b"\x36\x15\x61" + pc.to_bytes(2, "big") + b"\x57"
    front += b"\x5f\x5f\xfd"
    assert len(front) == size
    return bucket.Image("linear", positions, pc, front + tail, size)


def misses(mode, tags):
    if mode == "linear":
        yield 0xffffffff
        return
    for k in range(mode if type(mode) is int else 32):
        if mode == "high":
            tag = (k << 27) + 1
        else:
            tag = k + (mode if type(mode) is int else 32) * 123456
        assert bucket.index(mode, tag) == k and tag not in tags
        yield tag


def measure(rpc, image, markers):
    sender = rpc.call("eth_accounts")[0]
    rpc.call("anvil_setCode", ADDRESS, "0x" + image.code.hex())
    assert rpc.call("eth_getCode", ADDRESS, "latest") == "0x" + image.code.hex()
    fallback = image.fallback is not None
    plain = image.mode == "linear"
    if plain:
        predicted = {t: 11 + 22*j for t, j in markers.items()}
    else:
        predicted = bucket.score(image.targets, fallback, image.mode)["hits"]
        groups = bucket.groups(image.targets, image.mode)

    def trial(data, value=0):
        tag = int.from_bytes(data[:4].ljust(4, b"\0"), "big")
        marker = markers.get(tag, 255 if not data and fallback else None)
        if tag in markers:
            fee = predicted[tag]
        elif plain:
            fee = 11 + 22 * len(markers) + (18 if fallback else 0)
        else:
            n = len(groups[bucket.index(image.mode, tag)])
            fee = (42 if type(image.mode) is int else 40) + (12 + 22*n if n else 0) + (19 if fallback else 0)
        tx = {"to": ADDRESS, "from": sender, "data": "0x"+data.hex(), "gas": hex(100000), "value": hex(value)}
        expected = (False, "0x") if marker is None else (True, "0x"+word(marker).hex())
        receipt = execute(rpc, tx, expected)
        # Marker: JUMPDEST PUSH1 PUSH0 MSTORE PUSH1 PUSH0 RETURN including memory expansion.
        overhead = 17 if marker is not None else 4 if plain else 5
        used = int(receipt["gasUsed"], 16) - intrinsic(data) - overhead
        assert used == fee, (image.mode, data.hex(), used, fee)
        return used

    paid = {}
    for tag in markers:
        data = tag.to_bytes(4, "big")
        paid[tag] = trial(data)
        if not plain:
            assert trial(data + bytes.fromhex("abcd"), 1) == paid[tag]
    failed = [trial(t.to_bytes(4, "big")) for t in misses(image.mode, markers)]
    for n in (1, 2, 3):
        trial(bytes.fromhex("ff") * n)
    empty = trial(b"")
    assert trial(b"", 1) == empty
    return paid, max(failed), empty


def compare(rpc):
    summaries = ["abi\tmode\tselected\tbytes\tmatched_count\tmatched_sum\tmean\tmatched_max\tunknown_max\tempty"]
    methods = ["abi\tmode\tsignature\tselector\tpc\tgas"]
    for name in bucket.EXAMPLES:
        signatures, bodies, fallback = bucket.example(name)
        for tag, signature in signatures.items():
            assert int(rpc.keccak(signature.encode())[:10], 16) == tag
        chosen = bucket.link(bodies, fallback)
        lean = toolchain.ROOT / f"FormalEVM/Examples/{name}Router.lean"
        assert bucket.lean(name, signatures, chosen).encode() == lean.read_bytes()
        markers = {tag: i for i, tag in enumerate(bodies, 1)}
        images = [linear(bodies, fallback)]
        images.extend(bucket.link(bodies, fallback, mode=m) for m in ("low", "high", 30, 31))
        assert chosen in images
        for image in images:
            with isolated(rpc):
                fees, worst, empty = measure(rpc, image, markers)
            mode = image.mode if type(image.mode) is str else f"mod{image.mode}"
            mean = sum(fees.values()) / len(fees)
            metrics = [name, mode, int(chosen == image), image.size, len(fees), sum(fees.values()),
                       f"{mean:.2f}", max(fees.values()), worst, empty]
            summaries.append("\t".join(map(str, metrics)))
            for tag, price in fees.items():
                row = [name, mode, signatures[tag], f"0x{tag:08x}", image.targets[tag], price]
                methods.append("\t".join(map(str, row)))
    return {"summary.tsv": "\n".join(summaries)+"\n", "methods.tsv": "\n".join(methods)+"\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("run without Python -O")
    print("Anvil", toolchain.activate()["anvil"])
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        tables = compare(rpc)
    print(tables["summary.tsv"], end="")
    for name, table in tables.items():
        if args.write:
            OUT.mkdir(parents=True, exist_ok=True)
            (OUT / name).write_text(table)
        elif args.check and (OUT / name).read_bytes() != table.encode():
            raise SystemExit(f"{name} differs")


if __name__ == "__main__":
    main()
