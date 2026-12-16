"""Keep action reads across guards, checked operations and simultaneous writes."""
from contextlib import closing
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from test_fixed_calculations import changed_model, intrinsic, package, schedule, views
from test_fixed_views import priced

ENVELOPE = """import FormalEVM.DSL.Fixed.Contract
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Envelope (s, _msg) {
  state centre, low, high : Nat
  constructor(c : uint256) => return { centre := c }
  view lower() : uint256 => s.low
  view upper() : uint256 => s.high
  external expand(radius : uint256) => do
    let hi ← DSL.Checked.add s.centre radius
    let lo ← DSL.Checked.sub s.centre radius
    update s { low = lo, high = hi }
}
"""

RESERVE = """import FormalEVM.DSL.Fixed.Contract
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Reserve (s, _msg) {
  state liquid, previous : Nat
  constructor(n : uint256) => return { liquid := n }
  view available() : uint256 => s.liquid
  view snapshot() : uint256 => s.previous
  external spend(n : uint256) => do
    require (0 < n ∧ n < s.liquid)
    update s { liquid -= n, previous = s.liquid }
}
"""


def plans():
    retain = views.fixed_updates.retained_reads
    reject = "@reject JUMPI"
    slot, arg = ["slot", 1], ["arg", 0]
    guard = ["lt", ["lit", 0], slot]
    row = dict(tests=[guard], writes=[[1, arg]], logs=[])
    assert retain(row, reject) is None
    # The event reads the pre-state after the slot was overwritten. Keep
    # one snapshot across the guard, write, data and indexed topic.
    event = dict(tag=123, args=[[False, slot], [True, slot]])
    parts = retain(dict(row, logs=[event]), reject)
    assert " ".join(parts).count("SLOAD") == 1
    assert parts[-1] == "123 32 0 LOG2"
    # A retained slot must not push a result beyond the DUP window.
    wide = dict(row, tests=[guard] + [["add", slot, arg]] * 16, writes=[[1, ["temp", 15]]])
    assert retain(wide, reject) is None


def compare(folder, name, source, mutation, loads):
    path = folder / (name + ".lean")
    path.write_text(source)
    old, new = folder / (name + "-archive"), folder / name
    image = package(path, new)
    changed_model(new, *mutation)

    # Emit an archive without the new scheduling pass. Replay that exact
    # image with today's generator, verifier and gas tables.
    with patch.object(views.fixed_updates, "retained_reads", return_value=None):
        files = views.generate_package("build", path, old, None, source)
    old.mkdir()
    for key, data in files.items():
        (old / key).write_text(data)
    report = priced("verify", path, old, set(image[2]))
    archive = (bytes.fromhex(files["creation.hex"]), bytes.fromhex(files["runtime.hex"]),
               {m["signature"]: m["frame"] for m in report["methods"]})
    for out, count in ((old, loads), (new, 1)):
        trace, = (line for line in (out / "Certificate.lean").read_text().splitlines()
                  if line.startswith("def changes"))
        assert trace.count(".load ") == count
    assert len(image[1]) < len(archive[1])
    assert all(image[2][key] <= bound for key, bound in archive[2].items())
    assert image[2] != archive[2]
    return archive, image


def measure(rpc, image, action, failures, getters):
    init, code, bounds = image
    base = {"from": rpc.call("eth_accounts")[0]}
    creation = dict(base, gas=hex(2_000_000), data="0x" + (init + schedule.word(10)).hex())
    receipt = schedule.execute(rpc, creation, (True, "0x" + code.hex()))
    address = receipt["contractAddress"]
    assert rpc.call("eth_getCode", address, "latest") == "0x" + code.hex()
    gas = {"deploy": int(receipt["gasUsed"], 16)}

    def call(sig, expected, *args):
        data = bytes.fromhex(rpc.keccak(sig.encode())[2:10]) + b"".join(map(schedule.word, args))
        budget = intrinsic(data) + bounds[sig]
        tx = dict(base, to=address, data="0x" + data.hex(), gas=hex(budget))
        receipt = schedule.execute(rpc, tx, (expected is not None, expected or "0x"))
        used = int(receipt["gasUsed"], 16) - intrinsic(data)
        assert 0 < used <= bounds[sig]
        return used

    for i, arg in enumerate(failures):
        gas[f"reject{i}"] = call(action, None, arg)
    gas["success"] = call(action, "0x", 3)
    for name, value in getters.items():
        gas[name] = call(name, schedule.raw(value))
    return gas


def check(rpc, images, action, failures, getters):
    old, new = (measure(rpc, image, action, failures, getters) for image in images)
    print(action, "archive", old, "current", new)
    assert new["success"] < old["success"] and new["deploy"] < old["deploy"]
    assert all(old[k] == new[k] for k in getters)
    # Saving guard operands can use up to two extra DUPs before a revert.
    assert all(new[k] <= old[k] + 6 for k in old if k.startswith("reject"))


def check_chain(envelope, reserve):
    tools = schedule.toolchain
    tools.verify(tools.BIN / "anvil", tools.TOOLS["anvil"][1])
    os.environ["PATH"] = str(tools.BIN) + os.pathsep + os.environ["PATH"]
    with schedule.anvil("--steps-tracing") as node:
        rpc = schedule.chain.RPC(node.conn.port)
        with closing(rpc.conn):
            schedule.check_gas_schedule(rpc)
            check(rpc, envelope, "expand(uint256)", [schedule.MAX, 11], {"lower()": 7, "upper()": 13})
            check(rpc, reserve, "spend(uint256)", [0, 10], {"available()": 7, "snapshot()": 10})


def main():
    if not __debug__:
        raise SystemExit("Run this check with assertions enabled")
    plans()
    with TemporaryDirectory() as tmp:
        envelope = compare(Path(tmp), "Envelope", ENVELOPE,
                           ("DSL.Checked.sub s.centre radius", "DSL.Checked.sub radius s.centre"), 2)
        reserve = compare(Path(tmp), "Reserve", RESERVE, ("previous = s.liquid", "previous = n"), 3)
    check_chain(envelope, reserve)


if __name__ == "__main__":
    main()
