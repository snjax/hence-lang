"""Compare replayed Fixed ramp bounds with Anvil on both linked layouts."""
import json
import os
import shutil
import subprocess
import sys
from contextlib import closing
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from gas_meter import intrinsic

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "bench"), str(ROOT)]
import schedule
from backend import lift_kernel


def command(action, folder):
    return [sys.executable, "-B", "scripts/hence_alpha.py", action,
            ROOT / "examples/fixed/Schedule.lean", folder, "--engine", "fixed", "--gas"]


def package(folder, active):
    """Replay without the build profile. Check the same bytes before measuring."""
    forecast = ["--call-weight", "current=5000"] if active else []

    def run(action, *options):
        output = subprocess.check_output([*command(action, folder), *options], cwd=ROOT)
        return json.loads(output.splitlines()[-1])["gas"]

    report = run("build", *forecast)
    assert report == run("verify")
    assert ("Ramp.runActive" in (folder / "Certificate.lean").read_text()) == active
    init, code = (bytes.fromhex((folder / (name + ".hex")).read_text())
                  for name in ("creation", "runtime"))
    assert report["runtime"] == {"bytes": len(code), "sha256": sha256(code).hexdigest()}
    rows = {m["signature"]: m for m in report["methods"]}
    assert rows.keys() == set(schedule.SIGNATURES)
    for m in rows.values():
        assert m["status"] == "conditional"
        assert m["frame"] == m["entryFee"] + m["body"] + (0 if m["view"] else 105)
    if active:
        reject_changed(folder, init, code)
    return init, code, rows


def reject_changed(folder, init, code):
    # Keep deployment and runtime consistent but replace a subtraction
    # in the shared branch. No method may inherit the old gas result.
    bad = shutil.copytree(folder, folder.with_name("changed"))
    _, _, up, _ = lift_kernel.amplification(code, allow_active=True)
    assert code[up + 3] == 0x03 and init.endswith(code)
    altered = code[:up + 3] + b"\x01" + code[up + 4:]
    (bad / "runtime.hex").write_text(altered.hex() + "\n")
    (bad / "creation.hex").write_text((init[:-len(code)] + altered).hex() + "\n")
    result = subprocess.run(command("verify", bad), cwd=ROOT, capture_output=True, text=True)
    assert result.returncode and "unrecognized runtime image" in result.stderr, result
    assert '"gas":' not in result.stdout


class Capped(schedule.chain.RPC):
    """Run the unchanged benchmark scenarios with the certified limit at frame entry."""

    cases = None

    def send(self, tx):
        if self.cases is None or not tx.get("to"):
            return super().send(tx)
        label, case = next(self.cases)
        assert case["input"] == tx["data"]
        row = self.limits[tx["data"][:10]]
        data = bytes.fromhex(tx["data"][2:])
        if case["value"] or len(data) < row["minCalldataBytes"]:
            return super().send(tx)
        limit = row["frame"]
        receipt = super().send(dict(tx, gas=hex(intrinsic(data) + limit)))
        trace = self.call("debug_traceTransaction", receipt["transactionHash"], {
            "disableMemory": True, "disableStack": True, "disableStorage": True})
        # Count execution before refunds. All three methods have a single frame.
        steps = trace["structLogs"]
        assert steps[0]["gas"] == limit and all(step["depth"] == 1 for step in steps)
        used = sum(step["gasCost"] for step in steps)
        assert 0 < used <= limit, (label, used, limit)
        if row["view"]:
            assert used == int(receipt["gasUsed"], 16) - intrinsic(data)
        self.costs[label] = used
        return receipt


def check(rpc, init, code, rows):
    users = rpc.call("eth_accounts")[:2]
    ids = {sig: rpc.keccak(sig.encode())[2:10] for sig in schedule.SIGNATURES}
    assert all(row["selector"] == "0x" + ids[sig] for sig, row in rows.items())
    rpc.limits = {m["selector"]: m for m in rows.values()}
    rpc.costs = {}
    expected = set()
    for overflow in (False, True):
        rate = schedule.MAX if overflow else 101
        initial, cases = schedule.history(rpc, ids, users[0], rate, overflow=overflow)
        expected.update(cases)
        with schedule.isolated(rpc):
            rpc.cases = iter(cases.items())
            schedule.replay(rpc, users, init, code, initial, cases, "fixed")
            assert next(rpc.cases, None) is None
            rpc.cases = None
    assert rpc.costs.keys() == expected - {"current.value", "schedule.short"}
    assert {"current.rise", "current.fall", "current.deadline", "current.overflow",
            "schedule.rise", "schedule.overflow", "schedule.unauthorized", "schedule.tooSoon",
            "freeze.midway", "freeze.overflow", "freeze.unauthorized"} <= rpc.costs.keys()
    return rpc.costs


def main():
    if not __debug__:
        raise SystemExit("Run this check with assertions enabled")
    tools = schedule.toolchain
    tools.verify(tools.BIN / "anvil", tools.TOOLS["anvil"][1])
    os.environ["PATH"] = str(tools.BIN) + os.pathsep + os.environ["PATH"]
    with TemporaryDirectory() as tmp:
        images = {name: package(Path(tmp) / name, name == "active") for name in ("full", "active")}
    with schedule.anvil("--steps-tracing") as node:
        rpc = Capped(node.conn.port)
        with closing(rpc.conn):
            schedule.check_gas_schedule(rpc)
            for name, image in images.items():
                costs = check(rpc, *image)
                for signature, row in image[2].items():
                    prefix = signature.split("(")[0] + "."
                    calls = [v for k, v in costs.items() if k.startswith(prefix)]
                    print(f"{name} {signature}, {len(calls)} calls, max {max(calls)}, limit {row['frame']}")


if __name__ == "__main__":
    main()
