"""Compare ABI-only STATICCALL adapters on a fresh local Cancun node."""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path

from audit import fields
from placement import check_exit, trace
from pool_math import digest
from report import FAMILIES, check_report, snapshot
from run import (MAX, cases, chain, check_gas_schedule, execute, hexfile, intrinsic,
                 isolated, toolchain, word)

TARGET = "0x" + "22" * 20
SIGNATURE = "quote(uint256,uint256)"
LIMIT = 100_000
LONG_LIMIT = 300_000
LONG_SIZE = 128 * 1024
REVERT = "execution reverted"


@dataclass(frozen=True)
class Reply:
    code: bytes
    data: bytes = b""
    error: str | None = None

    @property
    def expected(self):
        ok = self.error is None and len(self.data) >= 32
        return ok, "0x" + self.data[:32].hex() if ok else "0x"


def answer(n, *, revert=False):
    # The first and second words differ, and a short reply cannot be confused
    # with a complete zero word. Keep the producer's first two writes constant.
    buf = bytes(range(1, 65))
    code = b"\x7f" + buf[:32] + b"\x5f\x52\x7f" + buf[32:] + b"\x60\x20\x52"
    code += bytes([0x60, n, 0x5f, 0xfd if revert else 0xf3])
    return Reply(code, buf[:n], REVERT if revert else None)


def callback():
    # For x != 0, re-enter the caller's quote(0,y). For x = 0 return y.
    # Both the returning view and its second oracle lookup must be static.
    test = bytes.fromhex("6004351560")
    body = bytes.fromhex("60445f5f375f60045260205f60445f335afa")
    body += bytes.fromhex("5060205ff3")
    leaf = bytes.fromhex("5b6024355f5260205ff3")
    return Reply(test + bytes([len(test)+2+len(body), 0x57]) + body + leaf, word(3))


def vectors(selector):
    spec = None, "canonical", None, [(7, 3), (0, 0), (MAX, MAX)], []
    for label, data, value in cases(selector, spec):
        yield label, data, value, answer(32), False
    canonical = selector + word(7) + word(3)
    for warm in (False, True):
        for n in (0, 31, 32, 33, 64):
            for revert in (False, True):
                label = ("revert" if revert else "return") + str(n)
                yield label + (".warm" if warm else ""), canonical, 0, answer(n, revert=revert), warm
    for revert in (False, True):
        code = bytes.fromhex("60015f52620200005f") + bytes([0xfd if revert else 0xf3])
        reply = Reply(code, word(1) + bytes(LONG_SIZE-32), REVERT if revert else None)
        yield "revertLong" if revert else "returnLong", canonical, 0, reply, False
    for label, reply in [
        ("empty", Reply(b"")),
        ("zero", Reply(bytes.fromhex("60205ff3"), word(0))),
        ("callback", callback()),
        ("invalid", Reply(b"\xfe", error="invalid opcode: INVALID")),
        ("write", Reply(bytes.fromhex("60015f5500"), error="StateChangeDuringStaticCall")),
        ("loop", Reply(bytes.fromhex("5b5f56"), error="out of gas")),
    ]:
        yield label, canonical, 0, reply, False


def check_call(child, sender, target, data, reply):
    assert child["type"] == "STATICCALL"
    assert child["from"].lower() == sender and child["to"].lower() == target
    assert int(child.get("value", "0x0"), 16) == 0
    assert child["input"] == "0x" + data.hex()
    assert child.get("output", "0x") == "0x" + reply.data.hex()
    assert child.get("error") == reply.error, child
    if reply.error not in (None, REVERT):
        assert int(child["gasUsed"], 16) == int(child["gas"], 16)
    return int(child["gasUsed"], 16)


def check_child(parent, data, reply, nested=False):
    child, = parent["calls"]
    adapter = parent["to"].lower()
    cost = check_call(child, adapter, TARGET, data[:68], reply)
    if nested:
        second, = child["calls"]
        leaf, = second["calls"]
        payload = data[:4] + word(0) + word(3)
        check_call(second, TARGET, adapter, payload, reply)
        check_call(leaf, adapter, TARGET, payload, reply)
        assert not leaf.get("calls")
    else:
        assert not child.get("calls")
    return cost


def underfunded(rpc, tx, gas, children):
    low = rpc.send(dict(tx, gas=hex(gas)))
    assert low["status"] == "0x0" and int(low["gasUsed"], 16) == gas
    frame = trace(rpc, low)
    assert frame.get("error") == "out of gas", frame
    assert len(frame.get("calls", [])) == children
    return frame


def deploy(rpc, init, code, meter):
    sender = rpc.call("eth_accounts")[0]
    create = {"from": sender, "gas": hex(300_000), "data": "0x" + init.hex()}
    with isolated(rpc):
        refused = execute(rpc, dict(create, value="0x1"), (False, "0x"))
    if meter:
        with isolated(rpc):
            underfunded(rpc, create, meter["deployment"] - 1, 0)
        with isolated(rpc):
            exact = execute(rpc, dict(create, gas=hex(meter["deployment"])), (True, "0x" + code.hex()))
            assert int(exact["gasUsed"], 16) == meter["deployment"]
    receipt = execute(rpc, create, (True, "0x" + code.hex()))
    addr = receipt["contractAddress"].lower()
    assert rpc.call("eth_getCode", addr, "latest") == "0x" + code.hex()
    paid = int(receipt["gasUsed"], 16)
    if meter:
        assert meter["creationIntrinsic"] == intrinsic(init) + 32000 + 2*((len(init)+31)//32)
        assert meter["deployment"] == paid
    groups = {"creation_B": [len(init)], "runtime_B": [len(code)], "deploy": [paid],
              "deploy.value": [int(refused["gasUsed"], 16)]}
    return sender, addr, groups


def probe_grant(rpc, tx, data, reply, child_cost):
    # Immediately before STATICCALL, at zero grant and on both sides of
    # the responder's 28 gas threshold. The outer frame still fails.
    edge = intrinsic(data) + 89 + 2600
    underfunded(rpc, tx, edge - 1, 0)
    for grant in (0, child_cost - 1, child_cost):
        probe = underfunded(rpc, tx, edge + grant, 1)
        assert int(probe["calls"][0]["gas"], 16) == grant
        outcome = Reply(reply.code, error="out of gas") if grant < child_cost else reply
        check_child(probe, data, outcome)


def probe_long(rpc, tx, data, reply, used):
    # Report gas exhaustion separately from the matched, higher-budget calls.
    narrow = rpc.send(dict(tx, gas=hex(LIMIT)))
    probe = trace(rpc, narrow)
    check_child(probe, data, reply)
    paid = int(narrow["gasUsed"], 16)
    if probe.get("error", "").startswith("out of gas"):
        assert narrow["status"] == "0x0" and paid == LIMIT
        return dict(outcome="OOG", used=paid)
    assert narrow["status"] == hex(int(reply.expected[0])) and paid == used
    check_exit(probe, reply.expected)
    return dict(outcome="return" if reply.expected[0] else "revert", used=paid)


def probe_limit(rpc, tx, data, reply, used):
    expected = reply.expected if reply else (False, "0x")
    exact = rpc.send(dict(tx, gas=hex(used)))
    assert exact["status"] == hex(int(expected[0])) and int(exact["gasUsed"], 16) == used
    proof = trace(rpc, exact)
    check_exit(proof, expected)
    if reply:
        check_child(proof, data, reply)
    else:
        assert not proof.get("calls")
    underfunded(rpc, tx, used - 1, int(reply is not None))


def measure(rpc, init, code, selector, meter=None):
    sender, addr, groups = deploy(rpc, init, code, meter)
    probes = set()
    budget = {}
    current = None
    for label, data, value, reply, warm in vectors(selector):
        if current != reply.code:
            current = reply.code
            rpc.call("anvil_setCode", TARGET, "0x" + current.hex())
            assert rpc.call("eth_getCode", TARGET, "latest") == "0x" + current.hex()
        limit = LONG_LIMIT if len(reply.data) == LONG_SIZE else LIMIT
        tx = {"from": sender, "gas": hex(limit), "to": addr,
              "data": "0x" + data.hex(), "value": hex(value)}
        if warm:
            tx["accessList"] = [{"address": TARGET, "storageKeys": []}]
        accepted = not value and len(data) >= 68 and data[:4] == selector
        expected = reply.expected if accepted else (False, "0x")
        assert rpc.query(tx) == expected, (label, expected, tx)
        row = rpc.send(tx)
        assert row["status"] == hex(int(expected[0]))
        parent = trace(rpc, row)
        check_exit(parent, expected)
        base = intrinsic(data) + (2400 if warm else 0)
        used = int(row["gasUsed"], 16)
        frame = used - base
        assert int(parent["gasUsed"], 16) == used
        child_cost = 0
        if accepted:
            child_cost = check_child(parent, data, reply, nested=label == "callback")
            if meter:
                available = limit - base - 89 - (100 if warm else 2600)
                assert int(parent["calls"][0]["gas"], 16) == available - available//64
        else:
            assert not parent.get("calls")
        if meter:
            expected_cost = 89 + (100 if warm else 2600) + (30 if expected[0] else 29)
            assert frame == (child_cost + expected_cost if accepted else 51), (label, frame)
        groups.setdefault(label, []).append(used)
        if label in ("return32", "revert32", "return32.warm", "revert32.warm", "callback",
                     "invalid", "write", "loop"):
            assert len(groups[label]) == 1
            groups[label + ".frame"] = [frame]
            groups[label + ".adapter"] = [frame - child_cost]
        if label == "return32":
            underfunded(rpc, tx, base + 2599, 0)
            if meter:
                probe_grant(rpc, tx, data, reply, child_cost)
        if limit == LONG_LIMIT:
            budget[label] = probe_long(rpc, tx, data, reply, used)
        # EIP-150 can make the minimum starting gas larger than the receipt.
        regular = limit == LIMIT and label not in ("invalid", "loop", "write", "callback")
        if meter and regular and label not in probes:
            probes.add(label)
            probe_limit(rpc, tx, data, reply if accepted else None, used)
    assert int(rpc.call("eth_getStorageAt", TARGET, "0x0", "latest"), 16) == 0
    return dict(creation_sha256=digest(init), runtime_sha256=digest(code), groups=groups, budget=budget)


def files(folder, selector, source):
    init, rt = (hexfile(folder / f"{key}.hex") for key in ("creation", "runtime"))
    meter = json.loads((folder / "meter.json").read_text())
    assert meter["target"].lower() == TARGET and meter["assumed"] is False
    assert meter["selector"].lower() == "0x" + selector.hex()
    arg = dict(type="uint256", name="")
    abi = [dict(type="function", name="quote", inputs=[arg, arg], outputs=[arg], stateMutability="view")]
    assert json.loads((folder / "abi.json").read_text()) == abi
    proof = (folder / "Certificate.lean").read_text()
    payload = fields(proof, r"^def raw : List Nat := (\[[0-9, ]+\])$")
    assert bytes(json.loads(payload)) == source.read_bytes()
    assert fields(proof, r"^def dest : World\.Address := ⟨(0x[0-9a-f]+),by decide \+kernel⟩$") == TARGET
    terms = fields(proof, r"^theorem certified : OracleClient\.Delivery raw dest init rt (\d+) (\d+) (\d+) false :=$")
    assert list(map(int, terms)) == [int.from_bytes(selector, "big"), meter["creationIntrinsic"], meter["deployment"]]
    for name, value in (("init", init), ("rt", rt)):
        payload = fields(proof, rf"^def {name} : Bytes := (\[[0-9, ]+\])$")
        assert bytes(json.loads(payload)) == value
    paths = [source, toolchain.HERE / "Quote.sol", toolchain.HERE / "Quote.lithe",
             *(folder / name for name in ("abi.json", "Certificate.lean", "meter.json"))]
    return (init, rt), meter, {p.name: digest(p.read_bytes()) for p in paths}


def benchmark(folder, source):
    tools = toolchain.activate()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        selector = bytes.fromhex(rpc.keccak(SIGNATURE.encode())[2:10])
        candidate, meter, hashes = files(folder, selector, source)
        variants = {candidate: ["candidate"]}
        for label, (init, code, methods) in toolchain.builds("Quote"):
            assert methods == {SIGNATURE: selector.hex()}
            variants.setdefault((bytes.fromhex(init), bytes.fromhex(code)), []).append(label)
        results = []
        for image, settings in variants.items():
            print(", ".join(settings), flush=True)
            with isolated(rpc):
                result = measure(rpc, *image, selector, meter if image == candidate else None)
            results.append(dict(settings=settings, **result))
    return dict(tools=tools, fork="cancun", sha256=hashes, meter=meter,
                limit=LIMIT, long_limit=LONG_LIMIT, long_size=LONG_SIZE, results=results)


def table(report):
    check_report(report)
    first = report["results"][0]["groups"]
    rows = [["metric", "count", "wins", "ties", "losses", "candidate", *FAMILIES, "max_delta"]]
    for key, actual in first.items():
        by_family = [[r["groups"][key] for r in report["results"]
                      if family in {s.split("/")[0] for s in r["settings"]}] for family in FAMILIES]
        minima = [min(map(sum, group)) for group in by_family]
        deltas = [v-min(rest) for v, *rest in zip(actual, *sum(by_family, []), strict=True)]
        rows.append([key, len(actual), sum(d < 0 for d in deltas), deltas.count(0),
                     sum(d > 0 for d in deltas), sum(actual), *minima, max(deltas)])
    return "".join("\t".join(map(str, line)) + "\n" for line in rows)


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("folder", type=Path)
    cli.add_argument("--source", type=Path, default=toolchain.ROOT / "examples/oracle/Quote.hence")
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--write", type=Path)
    mode.add_argument("--check", type=Path)
    args = cli.parse_args()
    report = benchmark(args.folder, args.source)
    tsv = table(report)
    print(tsv, end="")
    for suffix, body in (("json", snapshot(report)), ("tsv", tsv)):
        name = "quote." + suffix
        if args.write:
            args.write.mkdir(parents=True, exist_ok=True)
            (args.write / name).write_text(body)
        if args.check and (args.check / name).read_text() != body:
            raise ValueError(f"Changed measurements from {args.check / name}")


if __name__ == "__main__":
    main()
