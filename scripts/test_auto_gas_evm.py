"""Exercise Auto's certified frame limits on real Cancun transactions before refunds.

Run python3 -B scripts/test_auto_gas_evm.py with the Anvil from bench/toolchain.py.
"""
from contextlib import closing
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "bench"), str(ROOT)]
from run import MAX, chain, check_gas_schedule, hexfile, intrinsic, toolchain
from scenario import signature, word
from static_forward import create
from experiment.curve.bench import anvil


def build(name, folder):
    print(f'Checking Auto gas limits for {name}', flush=True)
    source = ROOT / f'examples/auto/{name}.hence'
    output = subprocess.check_output([
        sys.executable, "-B", "scripts/hence_alpha.py", "build", source,
        folder, "--engine", "auto", "--gas"], cwd=ROOT, text=True)
    prefix = "Frame gas  "
    report, = [json.loads(line[len(prefix):]) for line in output.splitlines() if line.startswith(prefix)]
    assert report["sourceSha256"] == sha256(source.read_bytes()).hexdigest()
    assert report["trust"] == "kernel"
    return report


class Client:
    def __init__(self, rpc, folder, report):
        self.rpc = rpc
        self.sender, self.other = rpc.call("eth_accounts")[:2]
        code = hexfile(folder / "runtime.hex")
        assert sha256(code).hexdigest() == report["runtimeSha256"]
        abi = json.loads((folder / "abi.json").read_text())
        self.digests = {row["name"]: rpc.keccak(signature(row).encode()) for row in abi}
        methods = [row["name"] for row in abi if row["type"] == "function"]
        assert sorted(report["methods"]) == sorted(methods)
        self.limits = {**report["methods"], None: report["unmatched"]}
        assert all(type(cap) is int and cap > 0 for cap in self.limits.values())
        self.address = create(rpc, self.sender, code, hexfile(folder / "creation.hex"))
        self.peak = {}

    def encode(self, name, *args):
        return self.digests[name][:10] + "".join(map(word, args))

    def event(self, name, indexed=(), data=()):
        return {"address": self.address, "data": "0x" + "".join(map(word, data)),
                "topics": [self.digests[name], *("0x" + word(a) for a in indexed)]}

    def send(self, name, *args, sender=None, result=None, revert=None, events=(), refund=False):
        payload = self.encode(name, *args)
        expected = revert if revert is not None else "0x" + ("" if result is None else word(result))
        self.transaction(name, payload, success=revert is None, expected=expected,
                         events=events, refund=refund, sender=sender)

    def transaction(self, name, payload, *, success=False, expected="0x",
                    events=(), refund=False, sender=None, value=0):
        cap = self.limits[name]
        base = intrinsic(bytes.fromhex(payload[2:]))
        receipt = self.rpc.send({"from": sender or self.sender, "to": self.address,
                                 "data": payload, "value": hex(value), "gas": hex(base + cap)})
        trace = self.rpc.call("debug_traceTransaction", receipt["transactionHash"], {
            "disableMemory": True, "disableStack": True, "disableStorage": True})
        steps = trace["structLogs"]
        assert steps[0]["gas"] == cap and all(step["depth"] == 1 for step in steps)
        assert steps[-1]["op"] in (("STOP", "RETURN") if success else ("REVERT",)), (name, steps[-1])
        assert receipt["status"] == hex(int(success)) and trace["failed"] == (not success)
        assert trace["returnValue"] == expected, (name, trace["returnValue"], expected)
        assert chain.logs(receipt) == list(events), (name, chain.logs(receipt), events)
        # Sum the opcode costs, including any final memory expansion. A cleared
        # slot can make the receipt charge strictly smaller than execution.
        spent = sum(step["gasCost"] for step in steps)
        assert spent == cap - steps[-1]["gas"] + steps[-1]["gasCost"]
        assert 0 < spent <= cap, (name, spent, cap)
        paid = int(receipt["gasUsed"], 16) - base
        assert (0 < paid < spent if refund else paid == spent), (name, paid, spent)
        self.peak[name] = max(self.peak.get(name, 0), spent)


def registration(c):
    c.transaction(None, c.encode("ping"), value=1)
    c.send("reserve", 7, 9, result=9, events=(
        c.event("Changed", (c.sender, 7), (0, 9)), c.event("Noted", (c.sender,))))
    c.send("reserve", 8, 10000, revert=c.encode("Full", 9991))
    c.send("cancel", 7, 9, events=(c.event("Cancelled", (c.sender, 7, 9)),), refund=True)
    c.send("ping", events=(c.event("Checked"),))


def points(c):
    c.transaction(None, c.encode("pointsOf", 1 << 160))
    c.send("grant", c.other, 11)
    c.send("pointsOf", c.sender, result=0)
    c.send("pointsOf", c.other, result=11)
    c.send("grant", c.other, MAX, revert="0x")
    c.send("redeem", 12, sender=c.other, revert="0x")
    c.send("redeem", 11, sender=c.other, refund=True)
    c.send("pointsOf", c.other, result=0)


def booking(c):
    c.transaction(None, c.encode("book", 1)[:-2])
    c.send("available", result=10000)
    c.send("book", 0, revert=c.encode("ZeroAmount"))
    c.send("book", 8, result=8)
    c.send("book", 10001, revert=c.encode("NoRoom", c.sender, 10001, 9992))
    c.send("cancel", 11, revert=c.encode("Shortfall", 3))
    c.send("available", result=9992)
    c.send("cancel", 8, refund=True)
    c.send("available", result=10000)


EXAMPLES = {"Registration": registration, "Points": points, "Booking": booking}


def check_frame(rpc, name, folder, report):
    c = Client(rpc, folder, report)
    for data in ("0x", "0xffffffff"):
        c.transaction(None, data)
    EXAMPLES[name](c)
    assert c.peak.keys() == c.limits.keys()
    for method, cap in c.limits.items():
        print(f"{name}.{method or 'unmatched'} max frame {c.peak[method]}, limit {cap}")


def exercise(packages, check=check_frame):
    with anvil("--steps-tracing") as node:
        rpc = chain.RPC(node.conn.port)
        with closing(rpc.conn):
            check_gas_schedule(rpc)
            for name, (folder, report) in packages.items():
                check(rpc, name, folder, report)


def run_examples(examples, check):
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    toolchain.verify(toolchain.BIN / "anvil", toolchain.TOOLS["anvil"][1])
    os.environ["PATH"] = str(toolchain.BIN) + os.pathsep + os.environ["PATH"]
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        exercise({name: (root / name, build(name, root / name)) for name in examples}, check)


if __name__ == "__main__":
    run_examples(EXAMPLES, check_frame)
