"""Verify generated CALL clients and reject recompilations with unsound plans."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

import fixed_views as compiler
from fixed_fixture import fixed_builds

ROOT = compiler.fixed.ROOT
BASE = ROOT / "examples/fixed"


def reject(src, dest, name, **changes):
    emit = compiler.fixed_update_image.compile_runtime

    def wrong(*args, **kwargs):
        rows = kwargs["sends"]
        assert any(r["name"] == name for r in rows)
        kwargs["sends"] = [r | changes if r["name"] == name else r for r in rows]
        return emit(*args, **kwargs)

    with patch.object(compiler.fixed_update_image, "compile_runtime", wrong):
        try:
            compiler.run("build", src, dest, "native")
        except SystemExit as error:
            if "Certificate.lean:" not in str(error):
                raise
            assert not dest.exists()
            print(f"Lean rejected {name} with changed {list(changes)}")
            return
    raise AssertionError(f"certified changed {name} plan {changes}")


def check_direct(files):
    code = bytes.fromhex(files["runtime.hex"])
    pc = code.index(bytes.fromhex("5af15f51600114163d602014161560"))
    assert code[pc+16] == 0x57 and code[pc+17] != 0x5b
    assert ".move .direct " in files["Certificate.lean"]


def typed_write(folder):
    # Reordered ABI addresses + caller check + recording an argument after success.
    source = folder / "Payout.lean"
    source.write_text("""import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Send
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Payout (s, msg) {
  state asset, manager, last : Nat
  invariant s.asset < 2^160
  constructor(token : address) => return {asset := token, manager := msg.sender}
  view stored() : uint256 => s.last
  external pay(dst : address, amount : uint256, src : address) => do
    require (msg.sender = s.manager)
    transferFrom s.asset src dst amount
    update s { last = amount }
}
""")
    files = compiler.run("build", source, folder / "payout", "native")
    check_direct(files)
    call, = json.loads(files["assumptions.json"])["calls"]
    assert call["args"] == ["arg2", "arg0", "arg1"] and call["caller"] == 1
    assert call["writes"] == [[2, "arg1"]]
    reject(source, folder / "changedWrite", "pay", writes=[[2, "arg2"]])


def check(folder, name):
    src, package = BASE / (name + ".lean"), folder / name
    files = compiler.run("build", src, package, "native")
    note = json.loads(files["assumptions.json"])
    assert note["profile"] == "abi-only" and note["requires"] == "Coverage.SupportedSeries"
    assert note["acknowledgement"] == "true-only"
    assert "Timed.TotalWithPeers " in files["Expected.lean"]
    if len(note["calls"]) == 1 and not note["calls"][0].get("following"):
        check_direct(files)
    if os.environ.get("FIXED_ANVIL") == "1":
        subprocess.run([sys.executable, "-B", f"scripts/test_fixed_{name.lower()}.py", package],
                       check=True, cwd=ROOT)
    return src, {r["name"]: r for r in note["calls"]}


def sequence_checks(folder):
    src, calls = check(folder, "BatchPay")
    split = calls["split"]
    assert split["args"] == ["sender", "arg0", "arg2"]
    second = {"tag": 0x23b872dd, "target": 0, "args": ["sender", "arg1", "arg3"]}
    sig = "transferFrom(address,address,uint256)"
    assert split["signature"] == sig and split["following"] == [second | {"signature": sig}]
    assert split["writes"] == [[1, "arg3"]]
    reject(src, folder / "missingSecond", "split", following=[])
    first = second | {"args": split["args"]}
    reject(src, folder / "swappedOrder", "split", args=second["args"], following=[first])
    reject(src, folder / "duplicatedFirst", "split", following=[first])


def main():
    with fixed_builds() as plans, TemporaryDirectory() as tmp:
        folder = Path(tmp)
        src, calls = check(folder, "Collection")
        collect = calls["collect"]
        assert collect["args"] == ["sender", "self", "arg0"] and collect["tag"] == 0x23b872dd
        assert collect["writes"] == [[1, "arg0"]]
        reject(src, folder / "wrongRecipient", "collect", args=["self", "sender", "arg0"])
        reject(src, folder / "forgetWrite", "collect", writes=[])
        typed_write(folder)
        src, calls = check(folder, "Treasury")
        assert calls["fund"]["writes"] == [[2, "arg0"]]
        pay = calls["pay"]
        assert pay["tag"] == 0xa9059cbb and pay["args"] == ["arg0", "arg1"]
        assert pay["types"] == ["address", "uint256"] and pay["caller"] == 1
        reject(src, folder / "wrongManager", "withdraw", caller=0)
        reject(src, folder / "dirty", "pay", types=["uint256", "uint256"])
        sequence_checks(folder)
        stats = plans()
        assert (stats.misses, stats.hits) == (4, 8), stats


if __name__ == "__main__":
    main()
