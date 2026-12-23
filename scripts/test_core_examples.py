#!/usr/bin/env python3
"""Run the examples of a report on Anvil with exactly the gas that the report asks for.

    python3 -B scripts/test_core_examples.py [SOURCE ...]

A reader takes two things from a report without looking at the theorem: that the example calls succeed,
and that the gas bound of a method is enough. So a client has to agree. The creation gets its bound and
the cost of the transaction. A call also gets what the called contracts used, since the bound does not
cover them. Those run the same code as in the search of Lean (Hence/Core/Exec/Tries.lean), written here
once more. Without arguments: contracts with calls back, loans, tables, times, children and strings, and
three whose callee has to answer with the caller or with the contract itself.
"""
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "untrusted")]
from backend.core import chain, texts
from core_small import MARKS, build

SOURCES = [ROOT / f"{x}.hence" for x in (
    "tests/core/small/NestedOffer", "tests/core/small/Season", "tests/core/small/Shapes", "tests/core/small/Pause",
    "tests/core/small/DeskVisits", "tests/core/small/NotSelf", "tests/core/small/Asker", "examples/core/CurveLP", "examples/core/Lender", "examples/auto/Limits", "examples/auto/Rewards", "examples/fixed/Token")]
# Where Lean puts the contract. Here the sender and its nonce decide about that.
PLACE = 0xc0de00000000000000000001
MOST = 2**24
WORD = 2**256


def words(numbers):
    return b"".join((n % WORD).to_bytes(32, "big") for n in numbers)


def encode(inputs, numbers):
    """The standard encoding of arguments. The report has one number for each, also for a string and for each part of an array."""
    kinds = [m[1] for x in inputs for m in [re.fullmatch(r"(.*?)(?:\[(\d+)\])?", x["type"])] for _ in range(int(m[2] or 1))]
    assert len(kinds) == len(numbers), (kinds, numbers)
    head, tail = [], b""
    for kind, n in zip(kinds, numbers):
        if kind == "string":
            text = bytes(texts.unpack(n))
            head.append(32 * len(kinds) + len(tail))
            tail += words([len(text)]) + text + bytes(-len(text) % 32)
        else:
            head.append(n)
    return words(head) + tail


def push(data):
    return bytes([0x5f + len(data)]) + data


def partner(answer, back):
    """The code of a called contract. `back` is the input of its call back and the ether that it adds, or None."""
    # The word goes to memory four times: DUP1, PUSH offset, MSTORE.
    reply = push(words([answer])) + b"\x80\x5f\x52\x80\x60\x20\x52\x80\x60\x40\x52\x60\x60\x52\x60\x80\x5f\xf3"
    if back is None:
        return reply
    data, more = back
    store = b"".join(push(data[i:i + 32].ljust(32, b"\0")) + push(i.to_bytes(2, "big")) + b"\x52" for i in range(0, len(data), 32))
    pays = b"\x5f" if more is None else push(bytes([more])) + b"\x34\x01"
    ask = b"\x60\x01\x5f\x5d" + store + b"\x5f\x5f" + push(len(data).to_bytes(2, "big")) + b"\x5f" + pays + b"\x33\x5a\xf1"
    there = push((len(ask) + 13).to_bytes(2, "big"))
    return b"\x5f\x5c" + there + b"\x57" + ask + there + b"\x57\x5f\x5f\xfd\x5b" + reply


def calldata(data):
    return sum(16 if b else 4 for b in data)


def floor(data):
    """Anvil charges the least price of calldata from Prague also with `--hardfork cancun`."""
    return 21000 + 10 * sum(4 if b else 1 for b in data)


class Chain:
    def __init__(self, node):
        self.node = node

    def send(self, sender, to, data, value, time, gas):
        """The receipt of a transaction, or None if it fails."""
        self.node.many([("anvil_impersonateAccount", chain.address(sender)), ("anvil_setBalance", chain.address(sender), hex(10**40))])
        self.node.rpc("evm_setNextBlockTimestamp", hex(time))
        tx = {"from": chain.address(sender), "data": "0x" + data.hex(), "value": hex(value), "gas": hex(gas), "gasPrice": "0x0"}
        receipt = self.node.receipt(self.node.rpc("eth_sendTransaction", tx | ({} if to is None else {"to": chain.address(to)})))
        return receipt if int(receipt["status"], 16) else None

    def foreign(self, receipt):
        """The gas of the contracts that ours called, what they called included."""
        top = self.node.rpc("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        return sum(int(x["gasUsed"], 16) for x in top.get("calls", ()) if x["type"] != "CREATE")


def replay(node, report, creation, founding):
    """Every example of a report on a new chain. How many calls ran, and what went wrong."""
    client, methods, wrong, ran = Chain(node), {m["signature"]: m for m in report["methods"]}, [], 0

    def inputs(x, name, me):
        selector = bytes.fromhex(methods[name]["selector"][2:]) if name != "receive()" else b""
        return selector + encode(methods[name]["inputs"], [me if n == PLACE else n for n in x["arguments"]])

    def install(places, code):
        if places:
            node.many([("anvil_setCode", chain.address(a), "0x" + code.hex()) for a in places])

    for goal, row in methods.items():
        x = row["example"]
        if x is None:
            continue
        start = node.rpc("evm_snapshot")
        made = x["creation"] or report["example"]
        init = creation + encode(founding, made["arguments"])
        base = 53000 + calldata(init) + 2 * ((len(init) + 31) // 32)
        receipt = client.send(made["sender"], None, init, made["value"], made["time"], max(floor(init), base + report["constructor"]["gas"]))
        if receipt is None:
            wrong.append(f"{goal}: the creation fails with its bound of {report['constructor']['gas']}")
        else:
            me = int(receipt["contractAddress"], 16)
            for name, call in [(y["method"], y) for y in x["after"]] + [(goal, x)] * (not x["inside"]):
                ran += 1
                data, others = inputs(call, name, me), []
                if call["others"]:
                    back, answer = call["others"]["callsBack"], call["others"]["answer"]
                    code = partner(me if answer == PLACE else answer, back and (inputs(back, back["method"], me), back["pays"]))
                    others = call["others"]["at"]
                    install(others, code)
                bound = 21000 + calldata(data) + methods[name]["gas"]
                before = node.rpc("evm_snapshot")
                receipt = client.send(call["sender"], me, data, call["value"], call["time"], MOST)
                if receipt is None:
                    wrong.append(f"{goal}: {name} fails")
                    break
                most = bound + client.foreign(receipt)
                if int(receipt["gasUsed"], 16) > max(most, floor(data)):
                    wrong.append(f"{goal}: {name} uses {int(receipt['gasUsed'], 16)}, but {most} was promised")
                node.rpc("evm_revert", before)
                if client.send(call["sender"], me, data, call["value"], call["time"], max(floor(data), most)) is None:
                    wrong.append(f"{goal}: {name} fails with the promised gas {most}")
                    break
                install(others, b"")
        node.rpc("evm_revert", start)
    return ran, wrong


def main():
    bad = total = 0
    (ROOT / ".work").mkdir(exist_ok=True)
    for source in [Path(x).resolve() for x in sys.argv[1:]] or SOURCES:
        mark = re.match(MARKS, source.read_text())
        with TemporaryDirectory(dir=ROOT / ".work", prefix="examples-") as tmp:
            linked, report = build(source, Path(tmp), 600, mark[3].split() if mark and mark[3] else ())
            if report["status"] != "verified":
                raise SystemExit(f"{source.stem} is rejected: {report['reason']}")
            creation = bytes.fromhex((linked[source] / "creation.hex").read_text().strip().removeprefix("0x"))
            selectors = {m["signature"]: m["selector"] for m in json.loads((linked[source] / "hints.json").read_text())["methods"]}
            abi = json.loads((linked[source] / "abi.json").read_text())
        entries = {f["name"]: f["inputs"] for f in abi if f["type"] == "function"}
        founding = next((f["inputs"] for f in abi if f["type"] == "constructor"), [])
        for m in report["methods"]:
            m["selector"], m["inputs"] = selectors.get(m["signature"]), entries.get(m["signature"].split("(")[0], [])
        with chain.anvil() as node:
            ran, wrong = replay(node, report, creation, founding)
        total, bad = total + ran, bad + len(wrong)
        print(f"{source.stem}: {ran} calls", *wrong, sep="\n  ", flush=True)
        if not ran:
            raise SystemExit(f"{source.stem} has no example of a call")
    print(f"{total} calls with the promised gas, {bad} wrong")
    return bool(bad)


if __name__ == "__main__":
    raise SystemExit(main())
