"""Replay inline arithmetic through the CLI and run the certified bytes on Cancun."""
from contextlib import closing
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import fixed_views as views
from gas_meter import intrinsic
from test_fixed_ramp_gas import ROOT, schedule

SINGLE = """import FormalEVM.DSL.Fixed.Arithmetic
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Scale (s, msg) {
  state unit : Nat
  constructor(x : uint256) => pure { unit := x }
  view difference(n : uint256) : uint256 => do
    let upper ← checked (s.unit + n)
    let lower ← checked (s.unit - n)
    let z ← checked (upper - lower)
    let ignored ← checked (msg.time - n)
    return z
}
"""

REPEATED = """import FormalEVM.DSL.Fixed.Arithmetic
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Repeat (s, _msg) {
  state a, b : Nat
  constructor(x : uint256, y : uint256) => pure { a := x, b := y }
  view square(x : uint256) : uint256 => checked ((s.a + x) * (s.a + x))
  view distance(x : uint256) : uint256 => checked ((s.a - x) - (s.a - x))
  view ratio() : uint256 => checked ((s.a + s.b) / (s.b + s.a))
  view nested(x : uint256) : uint256 => checked (((s.a * x) + s.b) * ((x * s.a) + s.b))
  view mix(x : uint256) : uint256 => checked ((s.a + x) * (s.a - x))
  view slot() : uint256 => checked (s.b * s.b)
}
"""


def package(path, out):
    def run(command):
        text = subprocess.check_output([sys.executable, "-B", "scripts/fem.py", command,
                                        path, out, "--engine", "fixed", "--gas"], cwd=ROOT)
        result = json.loads(text.splitlines()[-1])
        assert result["trust"]["policy"] == "kernel"
        return result["gas"]

    report = run("build")
    expected = views.generate_package("build", path, out, None, path.read_text())
    assert {p.name: p.read_text() for p in out.iterdir()} == expected
    assert run("verify") == report
    assert {p.name: p.read_text() for p in out.iterdir()} == expected
    init, code = (bytes.fromhex(expected[key+".hex"]) for key in ("creation", "runtime"))
    assert report["runtime"] == {"bytes": len(code), "sha256": sha256(code).hexdigest()}
    bounds = {}
    for row in report["methods"]:
        assert row["status"] == "conditional"
        bounds[row["signature"]] = row["frame"]
    print(f"{path.stem}: {len(code)} bytes, {len(bounds)} checked gas bounds", flush=True)
    return init, code, bounds


def changed_model(out, before, after):
    # Keep the old bytecode, ABI, generated proof and claimed read schedule.
    # Replay the real certificate against a DSL with one operation replaced.
    files = {p.name: p.read_text() for p in out.iterdir()}
    changed = files["Expected.lean"].replace(before, after, 1)
    assert files["Expected.lean"] != changed
    files["Expected.lean"] = changed
    try:
        views.replay(files, None)
    except SystemExit as exc:
        assert "Certificate.lean" in str(exc) and "obligations" in str(exc), exc
    else:
        raise AssertionError("stale proof accepted after changing a checked operation")


def deploy(rpc, image, *initial):
    init, code, bounds = image
    base = {"from": rpc.call("eth_accounts")[0]}
    creation = init + b"".join(map(schedule.word, initial))
    address = schedule.execute(rpc, dict(base, gas=hex(2_000_000), data="0x" + creation.hex()),
                               (True, "0x" + code.hex()))["contractAddress"]
    assert rpc.call("eth_getCode", address, "latest") == "0x" + code.hex()

    def check(sig, expected, *args):
        selector = bytes.fromhex(rpc.keccak(sig.encode())[2:10])
        data = selector + b"".join(map(schedule.word, args))
        # Exactly the certified frame gas plus transaction intrinsic cost.
        budget = bounds[sig] + intrinsic(data)
        tx = dict(base, to=address, gas=hex(budget), data="0x" + data.hex())
        receipt = schedule.execute(rpc, tx, (expected is not None, expected or "0x"))
        used = int(receipt["gasUsed"], 16) - intrinsic(data)
        assert 0 < used <= bounds[sig]
        print(f"{sig} {'return' if expected is not None else 'revert'} {used}/{bounds[sig]}")
    return check


def check_chain(rpc, mixed, single):
    maximum, word = schedule.MAX, schedule.raw
    call = deploy(rpc, mixed, 10, 3)
    call("baseValue()", word(10))
    call("total()", word(13))
    call("left(uint256)", word(0), 10)
    call("left(uint256)", None, 11)
    scaled = "scaled(uint256,uint256)"
    call(scaled, word(7), 5, 2)
    call(scaled, None, 1, 0)
    call(scaled, None, maximum, 3)  # product overflows even if quotient would fit
    call("setRate(uint256)", "0x", maximum)
    call("total()", None)
    call(scaled, word(maximum), 1, 1)
    call(scaled, word(0), 0, 1)
    difference = "difference(uint256)"
    call = deploy(rpc, single, 2**80)
    call(difference, word(6), 3)
    call(difference, None, 2**70)  # only the unused time subtraction fails
    call(difference, None, 2**81)
    call(difference, None, maximum)


def check_repeated(rpc, repeated):
    maximum, word = schedule.MAX, schedule.raw
    call = deploy(rpc, repeated, 3, 4)
    call("square(uint256)", word(16), 1)
    call("square(uint256)", None, 2**128)  # only the square overflows
    call("distance(uint256)", word(0), 2)
    call("distance(uint256)", None, 4)  # subtracting a term from itself can still fail
    call("ratio()", word(1))
    call("nested(uint256)", word(100), 2)
    call("nested(uint256)", None, maximum)
    call("mix(uint256)", word(5), 2)
    call("mix(uint256)", None, 4)
    call("mix(uint256)", None, maximum)  # overflow before the second use of the cached words
    call("slot()", word(16))
    call = deploy(rpc, repeated, 0, 0)
    call("mix(uint256)", word(0), 0)  # in-frame cache cannot carry values over to this deployment
    call("ratio()", None)  # x / x is partial even if both operands were shared


def repeated_package(folder):
    path = folder / "Repeat.lean"
    path.write_text(REPEATED)
    out = folder / "repeat"
    image = package(path, out)
    traces = [line for line in (out / "Certificate.lean").read_text().splitlines()
              if line.startswith("def path")]
    assert [line.count(".calc ") for line in traces] == [2, 2, 2, 3, 3, 1]
    assert [line.count(".load ") for line in traces] == [1, 1, 2, 2, 1, 1]
    # The sum and difference use both a common SLOAD and common calldata.
    assert traces[4].count(".input ") == 1
    changed_model(out, "s.a + x", "s.a - x")
    return image


def main():
    if not __debug__:
        raise SystemExit("Run this check with assertions enabled")
    tools = schedule.toolchain
    tools.verify(tools.BIN / "anvil", tools.TOOLS["anvil"][1])
    os.environ["PATH"] = str(tools.BIN) + os.pathsep + os.environ["PATH"]
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        path = folder / "Scale.lean"
        path.write_text(SINGLE)
        repeated = repeated_package(folder)
        mixed = package(ROOT / "examples/fixed/Amounts.lean", folder / "mixed")
        single = package(path, folder / "single")
        changed_model(folder / "single", "upper - lower", "upper + lower")
    with schedule.anvil("--steps-tracing") as node:
        rpc = schedule.chain.RPC(node.conn.port)
        with closing(rpc.conn):
            schedule.check_gas_schedule(rpc)
            check_repeated(rpc, repeated)
            check_chain(rpc, mixed, single)


if __name__ == "__main__":
    main()
