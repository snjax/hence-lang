import FormalEVM.Market.Liquidity.Admission
import FormalEVM.World.GatedStorage
import FormalEVM.World.GateWrites
import FormalEVM.Market.Guards

namespace FormalEVM.Market.Liquidity
open World World.Execution
set_option maxRecDepth 20000
set_option maxHeartbeats 250000

def localState (p : Process) := project p.journal p.env.owner
def environment (p : Process) := context p.journal p.env
def input (p : Process) := Pure.input p.env
def clock (p : Process) := p.journal.ledger.state.timestamp.val

def Checkpoint.after (x : Checkpoint) (p : Process) :=
  applyStorage p x.gas x.cpu x.ledger

def Checkpoint.shift (g : Nat) (t : Checkpoint) := {t with gas := g + t.gas}

def Prefix (p : Process) (t : Checkpoint) := Gate.Linear p t.gas (t.after p)

def deposit (p : Process) : Checkpoint :=
  Checkpoint.shift (11+2) (addCheck (localState p) (input p) (clock p))

def withdraw (p : Process) : Checkpoint :=
  if 132 ≤ (input p).data.length ∧ (input p).value = 0 then
    Checkpoint.shift (29+2) (removeCheck (localState p) (input p) (clock p))
  else ⟨29,⟨63,[],[]⟩,localState p⟩

variable {p : Process} {cpu last : EVM.Frame} {g sig pc : Nat}

theorem plain (img : image p = code) (start : p.cpu = cpu)
    (path : EVM.Storage.Plain code (input p) (environment p)
      cpu (localState p) g last (localState p)) :
    Gate.Linear p g (next p g last p.journal) := by
  rw [← img,← start] at path
  simpa only [localState,next,applyStorage,patch_project] using Gate.Linear.storage (p := p) path

private theorem timed {xs : List Nat} {t : Checkpoint}
    (img : image p = code) (start : p.cpu = cpu)
    (op : (code[pc]?.getD 0).toNat = 0x42)
    (pre : EVM.Storage.Plain code (input p) (environment p)
      cpu (localState p) g ⟨pc,xs,[]⟩ (localState p))
    (width : xs.length < 1024)
    (post : EVM.Storage.Plain code (input p) (environment p)
      ⟨pc+1,clock p::xs,[]⟩ (localState p) t.gas t.cpu t.ledger) :
    Prefix p (Checkpoint.shift (g+2) t) := by
  unfold Prefix Checkpoint.shift Checkpoint.after
  let q := next p g ⟨pc,xs,[]⟩ p.journal
  let r := next q 2 ⟨pc+1,clock p::xs,[]⟩ p.journal
  have a : Gate.Linear p g q := plain img start pre
  have b : Gate.Linear q 2 r :=
    Gate.Linear.step (step_timestamp (p := q) (by rw [opcode,show image q = code from img]; exact op))
      (by decide) (by exact Nat.succ_le_of_lt width)
  rw [← show image r = code from img] at post
  simpa only [q,r,applyStorage,next,Nat.sub_sub] using
    (a.trans b).trans (Gate.Linear.storage (p := r) post)

private theorem timeAdd : (code[1507]?.getD 0).toNat = 0x42 := by decide +kernel
private theorem timeRemove : (code[1785]?.getD 0).toNat = 0x42 := by decide +kernel

theorem depositEntry (img : image p = code) (cpu : p.cpu = ⟨1501,[sig],[]⟩) :
    Prefix p (deposit p) := by
  unfold deposit
  exact timed (pc := 1507) (g := 11) (xs := [EVM.flag ((input p).data.length < 100)]) (t := addCheck (localState p) (input p) (clock p)) img cpu timeAdd
    (Paths.addSize (input p) (environment p) (localState p) sig) (by simp)
    (addPath (input p) (environment p) (localState p) (clock p))

theorem withdrawEntry (img : image p = code) (cpu : p.cpu = ⟨1774,[sig],[]⟩) :
    Prefix p (withdraw p) := by
  have pre := Paths.removeSize (input p) (environment p) (localState p) sig
  simp only [Nat.or_eq_zero_iff,Proof.flag_zero,Nat.not_lt] at pre
  unfold withdraw
  split at pre
  next yes =>
    simp only [yes]
    exact timed (pc := 1785) (g := 29) (xs := []) (t := removeCheck (localState p) (input p) (clock p))
      img cpu timeRemove pre (by simp) (removePath (input p) (environment p) (localState p) (clock p))
  next no =>
    simp only [no,↓reduceIte]
    rw [← img,← cpu] at pre
    exact Gate.Linear.storage pre

theorem rejected {t : Checkpoint} (img : image p = code)
    (path : Gate.Linear p t.gas (t.after p)) (pc : t.cpu.pc = 63)
    (room : t.cpu.stack.length ≤ 1022) (j : State) :
    eval j p = Gate.rejected j p (t.gas+5) := by
  have deny : Gate.Deny (image (t.after p)) 63 :=
    (show image (t.after p) = code from img).symm ▸ Guards.deny
  exact deny.linear path
    (show (t.after p).cpu = ⟨63,t.cpu.stack,t.cpu.memory⟩ by rw [← pc]; rfl) room j

theorem checkedGuard {t : Checkpoint} (img : image p = code)
    (path : Gate.Linear p t.gas (t.after p)) (op : Gate.Acquire code t.cpu.pc)
    (room : t.cpu.stack.length ≤ 1022) (rw : p.env.readOnly = false) :
    Gate.Linear p (t.gas+105) (Gate.acquire (t.after p)) := by
  rw [← show image (t.after p) = code from img] at op
  exact path.trans (Gate.Acquire.path_rw (p := t.after p) op room rw)

theorem deniedStatic {t : Checkpoint} (img : image p = code)
    (path : Gate.Linear p t.gas (t.after p)) (op : Gate.Acquire code t.cpu.pc)
    (room : t.cpu.stack.length ≤ 1022) (ro : p.env.readOnly = true) (j : State) :
    eval j p = some ⟨j,.exception,0,p.observations⟩ := by
  rw [← show image (t.after p) = code from img] at op
  by_cases low : p.env.gas < t.gas
  · exact path.low low j
  rw [path.paid (Nat.le_of_not_gt low) j]
  exact Gate.Acquire.static (p := t.after p) op room ro j

end FormalEVM.Market.Liquidity
