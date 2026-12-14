"""Compile the reusable EVM ledger blocks once, with proofs polymorphic in the linked client."""
import argparse
from generate import Image
from lp import binding, ledger, ledger_paths, ROOT
from segments import segment


def kernel():
    img = Image()
    img.emit("0 LOAD 224 SHR @main JUMP reject: DEST 0 0 REVERT reply: DEST 0 STORE 32 0 RETURN")
    ledger(img.emit, lambda name: img.emit(f"{name}: DEST {name}.body:"))
    img.emit("main: DEST")
    return img.link(), img.labels


def render():
    core, pc = kernel()
    ns = "FormalEVM.IR.Ledger"
    pre = f"""-- Rebuild with python3 backend/ledger_kernel.py
import FormalEVM.LP.Fragment

namespace {ns}
open EVM
set_option maxRecDepth 24000
set_option maxHeartbeats 500000

def kernel : Bytes := {list(core)}
def image (client : Bytes) : Bytes := {" :: ".join(map(str,core))} :: client

/-- Appending code never invalidates a JUMPDEST already decoded in a prefix. -/
theorem extendDest {{k : Nat}} {{c : Bytes}} (client : Bytes)
    (old : k ∈ jumpdests c) : k ∈ jumpdests (c ++ client) := by
  simp only [jumpdests,List.foldl_append] at old ⊢
  generalize (List.foldl _ _ c) = start at old ⊢
  induction client generalizing start with
  | nil => exact old
  | cons x xs ih =>
    apply ih
    obtain ⟨p,n,ds⟩ := start
    simp only at old
    by_cases skip : n = 0 <;> by_cases isDest : x = 0x5b <;> simp [skip,isDest,old]

def tablePC := {pc['main'] + 1}
"""
    for name in ("totalSupply", "balanceOf", "allowance", "approve", "transfer", "transferFrom"):
        pre += f"def {name}PC := {pc[name]}\n"
    pre += """
variable (client : Bytes)
local notation "code" => image client

namespace Paths
"""
    head = segment("head", 0, pc["reject"], "", code=core)
    fragments = [head] + [segment(*row, code=core) for row in ledger_paths(pc)]
    steps = "\n".join(fragments).replace("(by rw [destinations]; decide)",
                                         "(extendDest (c := kernel) client (by decide +kernel))")
    steps = steps.replace("code.drop", "(image client).drop")
    link = binding(ns, pc).split("def fragment", 1)[1]
    link = link.replace("  rejectValid := by decide +kernel", """  rejectValid := Bool.and_eq_true_iff.mpr
    ⟨rfl,decide_eq_true (extendDest (c := kernel) client (by decide +kernel))⟩""")
    lines = [f"{row} client" if ":= Paths." in row else row.replace(":= by decide +kernel",":= rfl") for row in link.splitlines()]
    for event in ["Approval","Transfer"]:
        name = event.lower()
        lines = [row.replace(f"{name}Topic := rfl", f"{name}Topic := Eq.trans (b := read 32 (kernel.drop {pc['approval']+3 if name=='approval' else pc['sent']+6})) rfl (by decide +kernel)") for row in lines]
    return pre + steps + "\nend Paths\n\ndef fragment" + "\n".join(lines) + "\n"


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--check", action="store_true")
    f = ROOT / "FormalEVM" / "IR" / "Ledger" / "Kernel.lean"
    text = render()
    if p.parse_args().check:
        if text != f.read_text():
            raise SystemExit("Regenerate " + str(f))
    else:
        f.write_text(text)
