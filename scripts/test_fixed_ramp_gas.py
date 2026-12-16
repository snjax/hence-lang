"""Compare replayed Fixed ramp bounds with Anvil on both linked layouts."""
import json
import os
import subprocess
import sys
from contextlib import closing
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from gas_meter import intrinsic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "bench"))
import schedule


def package(folder, active):
    """Replay without the build profile. Check the same bytes before measuring."""
    cli = [sys.executable, "-B", "scripts/fem.py"]
    args = [ROOT / "examples/fixed/Schedule.lean", folder, "--engine", "fixed", "--gas"]
    forecast = ["--call-weight", "current=5000"] if active else []

    def run(command, *options):
        output = subprocess.check_output([*cli, command, *args, *options], cwd=ROOT)
        return json.loads(output.splitlines()[-1])["gas"]

    report = run("build", *forecast)
    assert report == run("verify")
    assert ("Ramp.runActive" in (folder / "Certificate.lean").read_text()) == active
    init, code = (bytes.fromhex((folder / (name + ".hex")).read_text())
                  for name in ("creation", "runtime"))
    assert report["runtime"] == {"bytes": len(code), "sha256": sha256(code).hexdigest()}
    row, = (m for m in report["methods"] if m["signature"] == "current()")
    assert row["status"] == "conditional" and row["frame"] == row["body"] + row["entryFee"]
    return init, code, row["frame"]


def check(rpc, init, code, limit):
    users = rpc.call("eth_accounts")[:2]
    ids = {sig: rpc.keccak(sig.encode())[2:10] for sig in schedule.SIGNATURES}
    costs = {}
    for overflow in (False, True):
        rate = schedule.MAX if overflow else 101
        initial, cases = schedule.history(rpc, ids, users[0], rate, overflow=overflow)
        with schedule.isolated(rpc):
            result = schedule.replay(rpc, users, init, code, initial, cases, "fixed")
        for label, case in cases.items():
            if case["mode"] != "view" or case["value"]:
                continue
            # These calls do not write persistent state, so no refund applies.
            data = bytes.fromhex(case["input"][2:])
            used = result["gas"][label] - intrinsic(data)
            assert 0 < used <= limit, (label, used, limit)
            costs[label] = used
    assert {"current.rise", "current.fall", "current.deadline", "current.overflow"} <= costs.keys()
    return costs


def main():
    if not __debug__:
        raise SystemExit("Run this check with assertions enabled")
    tools = schedule.toolchain
    tools.verify(tools.BIN / "anvil", tools.TOOLS["anvil"][1])
    os.environ["PATH"] = str(tools.BIN) + os.pathsep + os.environ["PATH"]
    with TemporaryDirectory() as tmp:
        images = {name: package(Path(tmp) / name, name == "active") for name in ("full", "active")}
    with schedule.anvil("--steps-tracing") as node:
        rpc = schedule.chain.RPC(node.conn.port)
        with closing(rpc.conn):
            schedule.check_gas_schedule(rpc)
            for name, image in images.items():
                costs = check(rpc, *image)
                print(f"{name} ramp, {len(costs)} eligible calls, max {max(costs.values())}, limit {image[2]}")


if __name__ == "__main__":
    main()
