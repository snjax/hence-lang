"""Exercise Fixed storage inference and replay generated getter bodies on two layouts."""
import argparse
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import fixed, generate, lift, three_pool

# The private field moves. Neither ABI label is a slot name, and two getters
# alias the same location. The index is not hardcoded to the pool's width.
SAMPLE = """
open FormalEVM DSL.Fixed IR.Auto
open scoped DSL.Fixed
structure Vault where
  manager : Nat
  left : Nat
  right : Nat
  deadline : Nat

def Vault.side (s : Vault) (i : Nat) := if i == 0 then s.left else s.right
named_storage keys, store (s : Vault) :=
  ["lock" => s.deadline, "lo" => s.left, "hi" => s.right, "address" => s.manager]
named_storage movedKeys, moved (s : Vault) :=
  ["lo" => s.left, "hi" => s.right, "address" => s.manager, "lock" => s.deadline]
def views : List (Endpoint Vault) := api (s, _msg) {
  view managerAddress() : address => pure s.manager
  view funds(i : uint256) : uint256 => do
    require (i < 2)
    return s.side i
  view operatorAddress() : address => pure s.manager
}
def first := infer_reads views using store
def second := infer_reads views.reverse using moved
"""
REPLAY = """
import FormalEVM.IR.Auto.Projection
import FormalEVM.IR.Auto.ReadTable
import FormalEVM.IR.Auto.InferReads
import FormalEVM.DSL.Fixed.Syntax
""" + SAMPLE + """
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
example : Surface.Projection first store := by verify_projection first
example : Surface.Projection second moved := by verify_projection second
example : first.map Surface.FieldRead.endpoint = views := rfl
example : second.map Surface.FieldRead.endpoint = views.reverse := rfl
"""


def plans():
    source = "import FormalEVM.IR.Auto.InferReads\nimport FormalEVM.DSL.Fixed.Syntax\n"
    source += fixed.GETTERS.read_text() + SAMPLE
    source += "\n#eval Surface.getters first\n#eval Surface.getters second\n"
    out = fixed._lake("env", "lean", "--stdin", source=source)
    return [fixed.Getters.parse(json.loads(row)) for row in out.splitlines()]


def bodies(plan):
    asm = generate.Image()
    asm.emit("reject: DEST 0 0 REVERT reply: DEST 0 STORE 32 0 RETURN")
    plan.emit(lambda name: asm.emit(name + ":"), asm.emit,
              arg="4 LOAD", reject="@reject JUMPI", reply="@reply JUMP")
    code = asm.link()
    return code, [asm.labels[name] for name in plan.names]


def replay(name, code, pcs):
    traces = ",\n".join(lift.trace(code, pc) for pc in pcs)
    return f"""
def {name}Code : EVM.Bytes := {list(code)}
def {name}Reads : List WP.Trace := [{traces}]
example : ({name}Reads.zip {pcs}).all (fun (t,pc) =>
    t.check {name}Code (EVM.jumpdests {name}Code) pc) = true := by decide +kernel
example : Surface.semantics {name} {name}Reads := by replay_reads
"""


def reject(source, *errors):
    result = subprocess.run(["lake", "env", "lean", "--stdin", "--trust=0"], cwd=ROOT,
                            input=source, text=True, capture_output=True)
    assert result.returncode and all(e in result.stdout for e in errors), result.stdout + result.stderr


def mutations():
    reject(REPLAY + """
def duplicate (s : Vault) := store s ++ [s.manager]
def ambiguous := infer_reads views using duplicate
def fragmented (s : Vault) := [s.left,s.manager,s.right]
def gap := infer_reads views using fragmented
def missing (s : Vault) := [s.left,s.right]
def absent := infer_reads views using missing
def guarded : List (Endpoint Vault) := api (s, msg) {
  view restricted() : address => do
    require (msg.sender = s.manager)
    return s.manager
}
def unsafeGetter := infer_reads guarded using store
def emptyArray : List (Endpoint Vault) := api (s, _msg) {
  view empty(i : uint256) : uint256 => do
    require (i < 0)
    return s.side i
}
def vacuous := infer_reads emptyArray using moved
""", 'ambiguous storage position for getter "managerAddress"',
           'no matching storage position for getter "funds"',
           'no matching storage position for getter "managerAddress"',
           'expected a scalar or indexed storage getter', 'invalid storage width 0')


def clean_runtime():
    """Rebuild with no cached Lean files and no generated modules in the source tree."""
    with TemporaryDirectory() as folder:
        # Copy the import closure of the compiler inputs. Copying every
        # DSL file used to omit transitive imports and unrelated tooling
        # could accidentally bring generated certificates back into scope.
        files = {p for pattern in (
            "lakefile.toml", "lean-toolchain", "backend/*.py", "scripts/lake_build.py",
            "experiment/dispatch/erc20.selectors.json", "scripts/Fixed*.lean",
            "scripts/CheckedSource.lean", "examples/checked/solvers/*.fem",
            "FormalEVM/DSL/ThreePool/ThreePool.fem", "FormalEVM/ThreePool/Storage.lean") for p in ROOT.glob(pattern)}
        pending = [path for path in files if path.suffix == ".lean"]
        while pending:
            imports = re.findall(r"^import (FormalEVM[.\w]*)", pending.pop().read_text(), re.M)
            for name in imports:
                src = ROOT.joinpath(*name.split(".")).with_suffix(".lean")
                if src not in files:
                    files.add(src)
                    pending.append(src)
        assert not any(p.parent == ROOT / "FormalEVM/ThreePool" and p.stem != "Storage"
                       for p in files)
        for path in files:
            dst = Path(folder) / path.relative_to(ROOT)
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, dst)
        # In particular, even stale router, bindings, and runtime modules are absent.
        command = "from backend import three_pool; print(three_pool.runtime()[0].hex())"
        env = {k: v for k, v in os.environ.items()
               if k not in ("LEAN_PATH", "LEAN_SRC_PATH", "PYTHONPATH")}
        code = subprocess.check_output([sys.executable, "-c", command], cwd=folder, env=env)
        assert bytes.fromhex(code.decode()) == three_pool.runtime()[0]
    print("Runtime rebuilt from a clean source subset without router, bindings or code")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--clean", action="store_true", help="also bootstrap in a new directory")
    if parser.parse_args().clean:
        clean_runtime()
    fixed._lake("build", "FormalEVM.ThreePool.Projection", "FormalEVM.ThreePool.Reads")
    old, new = plans()
    assert old.names == ("managerAddress", "funds", "operatorAddress")
    assert old.scalars == {"managerAddress": 3, "operatorAddress": 3}
    assert new.names == old.names[::-1]
    assert new.scalars == {"managerAddress": 2, "operatorAddress": 2}
    assert old.rows[1] == fixed.Getter("funds", 1, "uint256", 2)
    assert new.rows[1] == fixed.Getter("funds", 0, "uint256", 2)
    a, pa = bodies(old)
    b, pb = bodies(new)
    assert a != b and len(b) < len(a)
    fixed._lake("env", "lean", "--stdin", "--trust=0",
                source=REPLAY + replay("first", a, pa) + replay("second", b, pb))
    mutations()
    # Generate fresh hints even for a corrupted (still executable) SLOAD.
    # The byte checks will pass, but the semantic replay must fail.
    assert a[pa[0]:pa[0]+3] == bytes.fromhex("600354")
    tampered = bytearray(a)
    tampered[pa[0]+1] = 2
    reject(REPLAY + replay("first", tampered, pa), "error: Type mismatch", "Surface.semantics first firstReads")
    files = three_pool.artifacts()
    for name in ("Code", "ReadHints", "CreationPlan"):
        assert files[name] == (ROOT / "FormalEVM/ThreePool" / f"{name}.lean").read_text()
    assert list(three_pool.SCALARS.items()) == list(three_pool.getters().scalars.items())
    print(f"Fixed getters: {len(three_pool.getters().rows)} unchanged pool views, "
          f"Vault {len(a)} and {len(b)} bytes, both replayed, negative controls passed")


if __name__ == "__main__":
    main()
