"""Negative controls, in temporary copies only. Each failure must be the intended one."""
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

with TemporaryDirectory(dir=".work") as root:
    folder = Path(root)
    for name, offset in [("uniswap", 1), ("curve", 2164)]:
        raw = bytearray.fromhex(Path(f"ir/{name}.runtime.hex").read_text().strip()[2:])
        raw[offset] ^= 1
        bad = folder / (name + ".hex")
        bad.write_text("0x" + raw.hex() + "\n")
        ns = "V1" if name == "uniswap" else "Pool"
        source = folder / "Changed.lean"
        source.write_text(f"""import ir.Images
open Dispatch
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
example : IR.{ns}.plan.runtime = fetch (blocksFrom "{bad}" "all") 0 := by rfl
""")
        result = subprocess.run(["lean","-j2","-s","65536",str(source)],
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode != 1 or "Tactic `rfl` failed" not in result.stdout:
            raise RuntimeError(result.stdout[:500])
        print(f"{name} changed byte at {offset} rejected by Lean")
    base = folder / "Truncated"
    base.with_suffix(".plan").write_text("0 i.97.0\nbytes\nbytes\nbytes\n")
    result = subprocess.run(["lean","--run","ir/Code.lean",str(base)], text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode == 0 or "invalid instruction i.97.0" not in result.stdout:
        raise RuntimeError(result.stdout[:500])
    print("Incomplete PUSH2 rejected by plan reader")
