"""Exercise the same stateful ABI corpus on both Hence linkers and the fastest published solc/Solar builds."""
import csv
import gzip
import json
from hashlib import sha256

from atomic_factory import (CREATE, GET, RESULTS, SETUP, build, chain, check_gas_schedule, child_address,
                            execute, hexfile, images, isolated, raw, toolchain, word)

HIGH = 1 << 159
TOKENS = (1, HIGH, HIGH + 1, 0xabcd, HIGH + 0xabcd, 2 * HIGH - 1)


def variants(init):
    with (RESULTS / "gas.tsv").open() as src:
        rows = list(csv.DictReader(src, delimiter="\t"))

    def gas(row):
        return sum(int(row[field]) for field in ("deploy", "lookupEmpty", "create", "lookupFull", "duplicate"))

    winners = {}
    for compiler in ("solc", "solar"):
        best = min((r for r in rows if r["build"].startswith(compiler + "/")), key=gas)
        winners[best["build"]] = best["initSHA256"], best["runtimeSHA256"]
    profiles = {tuple(label.split("/")[-2:]) for label in winners}
    yield "Hence/default", build(init)
    for label, pair in images(init, profiles=profiles):
        if label in winners:
            assert tuple(sha256(b).hexdigest() for b in pair) == winners.pop(label), label
        elif label != "Hence/compact":
            continue
        yield label, pair
        if not winners:
            break
    assert not winners, winners


def malformed():
    for method in (GET, CREATE):
        # Truncating this word at 35 bytes leaves a valid address after zero padding.
        for end in range(36):
            yield (method + word(HIGH))[:end]
        for bit in range(32):
            tag = (int.from_bytes(method, "big") ^ (1 << bit)).to_bytes(4, "big")
            yield tag + word(HIGH)


def probe(rpc, base, label):
    queries = [dict(id=i, jsonrpc="2.0", method="eth_call", params=[dict(base, data=raw(data)), "latest"])
               for i, data in enumerate(malformed())]
    replies = sorted(rpc.request(queries), key=lambda r: r["id"])
    for query, reply in zip(queries, replies, strict=True):
        error = reply["error"]
        assert reply["id"] == query["id"] and error["code"] == 3, (label, query, reply)
        assert error["message"] == "execution reverted" and error["data"] == "0x", (label, query, reply)


def corpus():
    yield GET + word(0), 0
    yield CREATE + word(0), 0
    yield CREATE + word(1), 0
    for method in (GET, CREATE):
        yield (method + word(HIGH))[:-1], 0
        yield bytes([method[0] ^ 1]) + method[1:] + word(HIGH), 0
        # Try occupied and unoccupied keys, so a duplicate guard cannot hide a decoder bug.
        for token in (1, HIGH):
            for bit in (160, 191, 192, 223, 224, 255):
                yield method + word(token | (1 << bit)), 0
            for value in (1, 1 << 64):
                yield method + word(token), value
    tails = (b"\0", b"\xff" * 31, word(1), b"\xab" * 33, CREATE + word(1) + bytes(range(256)))
    for token, tail in zip(TOKENS[1:], tails, strict=True):
        yield GET + word(token) + tail, 0
        yield CREATE + word(token) + tail, 0
        yield CREATE + word(token), 0
        yield GET + word(token) + tail, 0
    for token in reversed(TOKENS):
        yield CREATE + word(token) + GET + word(HIGH), 0
        yield GET + word(token), 0


def check_state(rpc, host, code, registry, runtime, children, case):
    # On Anvil 1.4.4 even SLOAD of an absent slot can insert a zero in eth_getProof's
    # storageHash. Compare all nonzero words from the node instead.
    data = bytes.fromhex(rpc.call("anvil_dumpState")[2:])
    accounts = json.loads(gzip.decompress(data))["accounts"]

    def account(address, expected_code, nonce, slots):
        state = accounts[address]
        assert state["code"] == raw(expected_code) and state["nonce"] == nonce, (case, address)
        assert int(state["balance"], 16) == 0, (case, address)
        values = {int(k, 16): int(v, 16) for k, v in state["storage"].items() if int(v, 16)}
        assert values == slots, (case, address, values, slots)

    account(host, code, 1 + len(registry), {token: int(addr, 16) for token, addr in registry.items()})
    for token, child in registry.items():
        account(child, runtime, 1, {0: token, 3 << 159: int(host, 16)})
    assert children[len(registry)] not in accounts, case


def replay(rpc, label, pair, init, runtime):
    senders = rpc.call("eth_accounts")[:3]
    boot, code = pair
    base = {"from": senders[0], "gas": hex(1_200_000)}
    host = execute(rpc, dict(base, data=raw(boot)), (True, raw(code)))["contractAddress"]
    children = [child_address(rpc, host, n) for n in range(1, len(TOKENS) + 2)]
    registry = {}
    check_state(rpc, host, code, registry, runtime, children, label)
    probe(rpc, dict(base, to=host), label)
    for n, (data, value) in enumerate(corpus()):
        sender = senders[n % len(senders)]
        case = (label, n, raw(data), value)
        tag, token = data[:4], int.from_bytes(data[4:36], "big")
        valid = len(data) >= 36 and value == 0 and token < 2**160
        create = valid and tag == CREATE and token != 0 and token not in registry
        success = create or (valid and tag == GET)
        if create:
            registry[token] = children[len(registry)]
        expected = raw(word(int(registry.get(token, "0x0"), 16))) if success else "0x"

        tx = {"from": sender, "to": host, "data": raw(data), "value": hex(value), "gas": base["gas"]}
        receipt = rpc.send(tx)
        trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        assert receipt["status"] == hex(int(success)) and not receipt["logs"], case
        assert trace["from"] == sender and trace["to"] == host and trace["input"] == raw(data), case
        assert int(trace["value"], 16) == value, case
        assert trace.get("error") == (None if success else "execution reverted"), case
        assert trace.get("output", "0x") == expected, case
        calls = trace.get("calls", [])
        assert len(calls) == (2 if create else 0), case
        if create:
            child = registry[token]
            for frame in calls:
                assert frame["from"] == host and frame["to"] == child and int(frame["value"], 16) == 0, case
                assert not frame.get("error") and not frame.get("calls"), case
            deployed, setup = calls
            assert deployed["type"] == "CREATE" and deployed["input"] == raw(init), case
            assert deployed["output"] == raw(runtime), case
            assert setup["type"] == "CALL" and setup["input"] == raw(SETUP + word(token)), case
            assert setup.get("output", "0x") == "0x", case
        check_state(rpc, host, code, registry, runtime, children, case)
    assert set(registry) == set(TOKENS), label
    return senders, host, registry


def main():
    toolchain.activate()
    init = hexfile(toolchain.ROOT / "backend/market.creation.hex")
    runtime = hexfile(toolchain.ROOT / "backend/market.runtime.hex")
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        baseline = None
        for label, pair in variants(init):
            with isolated(rpc):
                result = replay(rpc, label, pair, init, runtime)
                if baseline is None:
                    baseline = result
                assert result == baseline, label
            print(label, len(list(malformed())), "probes,", len(list(corpus())), "mined calls,",
                  len(TOKENS), "created exchanges")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("This check requires Python assertions")
    main()
