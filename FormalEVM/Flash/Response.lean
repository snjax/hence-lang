import FormalEVM.Flash.CallPaths
import FormalEVM.Flash.Guard
import FormalEVM.V1.CheckedCall

namespace FormalEVM.Flash
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

inductive Site where
  | cash | send | hook | received | collect
  deriving DecidableEq, Repr

namespace Site

def pc : Site → Nat
  | .cash => 200
  | .send => 269
  | .hook => 326
  | .received => 372
  | .collect => 142

def boolean : Site → Bool
  | .cash | .received => false
  | _ => true

def after (s : Site) := s.pc + if s.boolean then 16 else 10
def tailCost (s : Site) := if s.boolean then 33 else 19
def charge (s : Site) := 8 + s.tailCost

def Valid (s : Site) (ok len : Nat) (mem : Bytes) :=
  ok ≠ 0 ∧ 32 ≤ len ∧ (s.boolean = true → EVM.read 32 mem = 1)

instance (s : Site) (ok len : Nat) (mem : Bytes) : Decidable (s.Valid ok len mem) := by
  unfold Valid
  infer_instance

private theorem status (s : Site) (i : EVM.Input) (e : EVM.Storage.Env) (j : EVM.Storage.State)
    (ok : Nat) (m : Bytes) :
    EVM.Storage.Plain code i e ⟨s.pc+1,[ok],m⟩ j 6
      ⟨s.pc+4,[32,EVM.flag (ok = 0)],m⟩ j := by
  cases s with
  | cash => exact Block.cashStatus i e j ok m
  | send => exact Block.sendStatus i e j ok m
  | hook => exact Block.hookStatus i e j ok m
  | received => exact Block.receivedStatus i e j ok m
  | collect => exact Block.collectStatus i e j ok m

private theorem answer (s : Site) (i : EVM.Input) (e : EVM.Storage.Env) (j : EVM.Storage.State)
    (ok len : Nat) (m : Bytes) (size : 32 ≤ m.length) :
    EVM.Storage.Plain code i e ⟨s.pc+5,[len,32,EVM.flag (ok = 0)],m⟩ j s.tailCost
      ⟨if s.Valid ok len m then s.after else 72,[],m⟩ j := by
  have short : (EVM.flag (len < 32) ||| EVM.flag (ok = 0)) = 0 ↔ ok ≠ 0 ∧ 32 ≤ len := by
    rw [Nat.or_eq_zero_iff,Proof.flag_zero,Proof.flag_zero]
    omega
  have full : (1 ^^^ EVM.read 32 (m.drop 0) ||| (EVM.flag (len < 32) ||| EVM.flag (ok = 0))) = 0 ↔
      ok ≠ 0 ∧ 32 ≤ len ∧ EVM.read 32 m = 1 := by
    rw [Nat.or_eq_zero_iff,Proof.xor_zero,List.drop_zero,short]
    omega
  cases s with
  | cash =>
    simpa only [Valid,boolean,Bool.false_eq_true,false_implies,and_true,short]
      using! Block.cashAnswer i e j len (EVM.flag (ok = 0)) m
  | send =>
    simpa only [Valid,boolean,true_implies,full]
      using! Block.sendAnswer i e j len (EVM.flag (ok = 0)) m size
  | hook =>
    simpa only [Valid,boolean,true_implies,full]
      using! Block.hookAnswer i e j len (EVM.flag (ok = 0)) m size
  | received =>
    simpa only [Valid,boolean,Bool.false_eq_true,false_implies,and_true,short]
      using! Block.receivedAnswer i e j len (EVM.flag (ok = 0)) m
  | collect =>
    simpa only [Valid,boolean,true_implies,full]
      using! Block.collectAnswer i e j len (EVM.flag (ok = 0)) m size

variable {p : Process} {ok : Nat} {m : Bytes}

theorem inspect (s : Site) (installed : image p = code) (cpu : p.cpu = ⟨s.pc+1,[ok],m⟩)
    (size : 32 ≤ m.length) :
    Straight p s.charge (next p s.charge
      ⟨if s.Valid ok p.returnData.length m then s.after else 72,[],m⟩ p.journal) := by
  let q := next p 6 ⟨s.pc+4,[32,EVM.flag (ok = 0)],m⟩ p.journal
  let r := next q 2 ⟨s.pc+5,[p.returnData.length,32,EVM.flag (ok = 0)],m⟩ q.journal
  have a : Straight p 6 q := Straight.unchanged (by
    rw [installed,cpu]
    exact s.status _ _ _ _ _)
  have op : opcode q = 0x3d := by
    change ((image p)[s.pc+4]?.getD 0).toNat = _
    rw [installed]
    cases s <;> rfl
  have b : Straight q 2 r :=
    Straight.single (step_returndatasize op) (by decide) (by simp)
  have c : Straight r s.tailCost (next r s.tailCost
      ⟨if s.Valid ok p.returnData.length m then s.after else 72,[],m⟩ r.journal) :=
    Straight.unchanged (by rw [show image r = code from installed]; exact s.answer _ _ _ _ _ _ size)
  simpa only [r,q,next,Nat.sub_sub,charge] using (a.trans b).trans c

end Site

theorem revertEmpty {p : Process} {mem : Bytes} (installed : image p = code)
    (cpu : p.cpu = ⟨72,[],mem⟩) : V1.Abort p := by
  let q := next p 5 ⟨75,[0,0],mem⟩ p.journal
  have a : Straight p 5 q := Straight.unchanged (by
    rw [installed,cpu]; exact Block.deny _ _ _ _)
  rcases V1.aborted a with abort|path
  · exact abort
  have stop := halt_pure (p := q) (revert := true) (cost := 0) (data := []) (by
    rw [show image q = code from installed]
    change EVM.Action.halt 0 true (EVM.slice mem 0 0) = _
    simp [EVM.slice]) (Nat.zero_le _)
  exact ⟨.reverted [],q.env.gas,q.observations,.inr rfl,fun entry =>
    path entry _ (halt stop entry)⟩

end FormalEVM.Flash
