"""Replay a real DSL rename with a zero-ended selector on both Fixed linkers."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

from test_three_pool_rebuild import ROOT, SOURCE, images, stage

sys.path.insert(0, str(ROOT))
from backend import bucket, checked_bucket, three_pool


# fee40() hashes to 0xab02e500. Lean computes the routing hints from the
# edited DSL. Only the independent probes below start with this constant.
TAG = 0xab02e500
PROLOGUE = bytes.fromhex("5b60043610603857")


def relocated():
    # Two adjacent prologues, including an all-zero selector. The checked
    # linker moves the first arm and must leave the second intact.
    methods, events = three_pool.catalogue()
    for i, name in enumerate(("get_dy", "get_dy_underlying")):
        methods[name] = (i << 24, 3, True)
    details = dict(kind="checked-update", selector=0, arity=3, viewOnly=True,
                   fields=[], writeIndices=[], timed=False, stages=[], early=[], outputs=[("arg", 0)])
    with patch.object(three_pool, "catalogue", return_value=(methods, events)):
        code, plan = checked_bucket.three_pool(details, {})
    for (tag, _, _), pc in zip(methods.values(), plan["pcs"], strict=True):
        dest = pc - len(PROLOGUE) if tag % 256 == 0 else pc
        assert bucket.branch(tag, dest) in code
        if dest < pc:
            assert code[dest:pc] == PROLOGUE
        assert code[pc:pc+3] == bytes.fromhex("5b5034")


def probes(pc, slot):
    return f"""import FormalEVM.ThreePool.Entry
namespace FormalEVM.ThreePool
open IR
def probe (data : World.Bytes) (locked : Nat := 0) : Option World.Exit :=
  let state : World.Execution.Accounts := {{
    current := fun _ k => if k = {slot} then 123 else 0
    transient := fun _ _ => locked }}
  let j : World.Execution.State := {{ ledger := {{ state, code := fun _ => code }} }}
  (World.Execution.run j ⟨99,99,98,0,data,50000,true⟩).map (·.exit)

def selector := EVM.write 4 {TAG}
#guard (List.range 4).all fun n => probe (selector.take n) == some (.reverted [])
#guard probe selector == some (.returned (EVM.write 32 123))
#guard probe (selector ++ [1]) == some (.returned (EVM.write 32 123))
#guard probe selector 1 == some (.reverted [])
#guard GatedBucket.check code plan true
#guard !GatedBucket.check code plan
#guard !GatedBucket.check (code.set {pc - 6} 3) plan true
end FormalEVM.ThreePool
"""


def main():
    original, labels, _ = three_pool.runtime()
    assert images(ROOT) == {"runtime.hex": original, "creation.hex": three_pool.creation(original)}
    relocated()
    with TemporaryDirectory(prefix="three-pool-sized-", dir=ROOT.parent) as tmp:
        root = Path(tmp)
        stage(root)
        contract = root / SOURCE / "Contract.lean"
        text = contract.read_text()
        assert text.count("view fee()") == 1
        contract.write_text(text.replace("view fee()", "view fee40()"))
        env = {k: v for k, v in os.environ.items() if k not in ("PYTHONPATH", "LEAN_PATH", "LEAN_SRC_PATH")}

        def run(*args, source=None):
            subprocess.run(args, cwd=root, env=env, check=True, text=True, input=source)

        run(sys.executable, "-B", "backend/three_pool.py", "--write")
        code = images(root)["runtime.hex"]
        branch = code.index(bucket.branch(TAG, 0)[:8])
        dest = int.from_bytes(code[branch+8:branch+10], "big")
        pc = dest + len(PROLOGUE)
        assert code[dest:pc] == PROLOGUE and code[pc:pc+3] == bytes.fromhex("5b5034")
        assert pc != labels["fee"] and code != original
        run("lake", "build", "FormalEVM.ThreePool.Entry")
        run("lake", "env", "lean", "--trust=0", "--stdin",
            source=probes(pc, three_pool.getters().scalars["fee"]))
        print(f"Verified fee40() landing {dest}, gate {pc}, {len(code)} runtime bytes")


if __name__ == "__main__":
    main()
