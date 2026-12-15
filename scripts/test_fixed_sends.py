"""Verify generated CALL clients and reject recompilations with unsound plans."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

import fixed_views as compiler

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


def check(folder, name):
    src, package = BASE / (name + ".lean"), folder / name
    files = compiler.run("build", src, package, "native")
    note = json.loads(files["assumptions.json"])
    assert note["profile"] == "abi-only" and note["requires"] == "Coverage.SupportedSeries"
    assert note["acknowledgement"] == "true-only"
    assert "Timed.TotalWithPeers " in files["Expected.lean"]
    if os.environ.get("FIXED_ANVIL") == "1":
        subprocess.run([sys.executable, "-B", f"scripts/test_fixed_{name.lower()}.py", package],
                       check=True, cwd=ROOT)
    return src, {r["name"]: r for r in note["calls"]}


def sequence_checks(folder):
    src, calls = check(folder, "BatchPay")
    split = calls["split"]
    assert split["args"] == ["sender", "arg0", "arg2"]
    second = {"tag": 0x23b872dd, "target": 0, "args": ["sender", "arg1", "arg3"]}
    assert split["following"] == [second]
    assert split["writes"] == [[1, "arg3"]]
    reject(src, folder / "missingSecond", "split", following=[])
    first = second | {"args": split["args"]}
    reject(src, folder / "swappedOrder", "split", args=second["args"], following=[first])
    reject(src, folder / "duplicatedFirst", "split", following=[first])


def main():
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        src, calls = check(folder, "Collection")
        collect = calls["collect"]
        assert collect["args"] == ["sender", "self", "arg0"] and collect["tag"] == 0x23b872dd
        assert collect["writes"] == [[1, "arg0"]]
        reject(src, folder / "wrongRecipient", "collect", args=["self", "sender", "arg0"])
        reject(src, folder / "forgetWrite", "collect", writes=[])
        src, calls = check(folder, "Treasury")
        assert calls["fund"]["writes"] == [[2, "arg0"]]
        pay = calls["pay"]
        assert pay["tag"] == 0xa9059cbb and pay["args"] == ["arg0", "arg1"]
        assert pay["types"] == ["address", "uint256"] and pay["caller"] == 1
        reject(src, folder / "wrongManager", "withdraw", caller=0)
        reject(src, folder / "dirty", "pay", types=["uint256", "uint256"])
        sequence_checks(folder)


if __name__ == "__main__":
    main()
