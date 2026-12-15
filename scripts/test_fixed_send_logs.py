"""Replay event topics and data after an acknowledged CALL and a checked update."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import fixed_views as compiler


def reject(src, dest, good_code, field):
    compile_runtime = compiler.fixed_update_image.compile_runtime

    def wrong(*args, **kwargs):
        # Only the emitter is changed. Regenerate all proof hints for the resulting bytes.
        kwargs["sends"] = deepcopy(kwargs["sends"])
        log, = kwargs["sends"][0]["effect"]["logs"]
        if field == "topic":
            log["tag"] ^= 1
        else:
            log["args"][1][1] = ["lit", 7]
        out = compile_runtime(*args, **kwargs)
        assert out.code != good_code
        return out

    with patch.object(compiler.fixed_update_image, "compile_runtime", wrong):
        try:
            compiler.run("build", src, dest, "native")
        except SystemExit as error:
            if "Certificate.lean:" not in str(error):
                raise
            assert not dest.exists()
            print(f"Lean rejected modified event {field}")
            return
    raise AssertionError(f"certified incorrect event {field}")


def main():
    base = compiler.fixed.ROOT / "examples/fixed/Deposits.lean"
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        src = folder / base.name
        src.write_text(base.read_text().replace(
            "  constructor(", "  event Credited(indexed address, uint256)\n  constructor("
        ).replace("total += amount }", "total += amount } emit Credited(msg.sender, amount)"))
        files = compiler.run("build", src, folder / "credited", "native")
        call, = json.loads(files["assumptions.json"])["calls"]
        log, = call["effect"]["logs"]
        assert log["name"] == "Credited"
        assert log["args"] == [[True, ["caller", 0]], [False, ["arg", 0]]]
        assert ".log 2 " in files["Certificate.lean"]
        code = bytes.fromhex(files["runtime.hex"])
        for field in ("topic", "amount"):
            reject(src, folder / field, code, field)

        # Dirty ABI addresses must still be rejected. An all-indexed event has
        # no payload, even though the preceding external call returned data.
        indexed = folder / "Receipts.lean"
        indexed.write_text(src.read_text().replace(
            "contract Deposits", "contract Receipts"
        ).replace("indexed address, uint256", "indexed address, indexed uint256").replace(
            "deposit(amount :", "deposit(dst : address, amount :"
        ).replace("msg.self, amount", "dst, amount").replace(
            "emit Credited(msg.sender, amount)", "emit Credited(dst, amount)"))
        files = compiler.run("build", indexed, folder / "receipts", "native")
        assert ".log 3 " in files["Certificate.lean"]


if __name__ == "__main__":
    main()
