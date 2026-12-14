import PoolPath

/-! Cancun TSTORE at both guard entries and both releases, including
    insufficient gas, static mode, and a separate code owner's account. -/
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State Account UInt256)
open FormalEVM.EVM
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000

variable {s : State} {i : Input} {pc v : Nat} {stack : List Nat}
  {st : Storage.State} {m : Bytes}

def marked (a : Account) (val : UInt256) : Account :=
  if val == default then {a with tstorage := a.tstorage.erase ⟨0⟩}
  else {a with tstorage := a.tstorage.insert ⟨0⟩ val}

def mark (s : State) (val : UInt256) : State :=
  let owner := s.executionEnv.codeOwner
  {s with accountMap := s.accountMap.insert owner (marked (s.accountMap.get! owner) val)}

theorem markOwner (s : State) (val : UInt256) :
    (mark s val).accountMap.get? (mark s val).executionEnv.codeOwner =
    some (marked (s.accountMap.get! s.executionEnv.codeOwner) val) :=
  Std.ExtTreeMap.getElem?_insert_self

theorem markedLock (s : State) (val : UInt256) : lock (mark s val) = val := by
  rw [lock,markOwner]
  dsimp only [Option.option]
  unfold marked
  split
  next e =>
    rw [beq_iff_eq] at e
    subst val
    simp only [Std.ExtTreeMap.getD_erase,Std.ReflCmp.compare_self,↓reduceIte]
    rfl
  · simp only [Std.ExtTreeMap.getD_insert,Std.ReflCmp.compare_self,↓reduceIte]

theorem markedOther (s : State) (val : UInt256) (a : Ethereum.AccountAddress)
    (ne : a ≠ s.executionEnv.codeOwner) :
    (mark s val).accountMap.get? a = s.accountMap.get? a := by
  simp only [mark,Std.ExtTreeMap.get?_eq_getElem?,Std.ExtTreeMap.getElem?_insert]
  rw [ite_eq_right (mt Std.LawfulEqCmp.eq_of_compare (Ne.symm ne))]

theorem markedMirror (h : Slots.Mirror s st) (val : UInt256) : Slots.Mirror (mark s val) st := by
  refine ⟨⟨_,markOwner s val⟩,?_,h.accessed,h.refund,h.logs⟩
  intro k
  rw [Slots.owner (markOwner s val),h.current]
  unfold marked
  split <;> rfl

theorem tstore (ready : Slots.Ready V1.code i pc (0::v::stack) m s)
    (mirror : Slots.Mirror s st) (hit : V1.code[pc]? = some 0x5d)
    (height : stack.length ≤ 1024) :
    ∃ t, refStep s = (if gas s < 100 then .error .OutOfGass
      else if ¬s.executionEnv.perm then .error .StaticModeViolation else .ok (t,.none)) ∧
      Slots.Ready V1.code i (pc+1) stack m t ∧ t.machineState.memory = s.machineState.memory ∧
      gas t = gas s-100 ∧ Pure.Untouched (mark s (.ofNat v)) t := by
  obtain ⟨a,u,ha,whereAt,u⟩ := Pure.map_cons ready.stackEq
  obtain ⟨b,tail,hb,count,rest⟩ := Pure.map_cons u
  rw [hb] at ha
  have zero : a = ⟨0⟩ := (Word.eq_nat _ _).mpr whereAt
  subst a v
  let t := advance (mark s b) 100 tail
  rw [Slots.undo]
  refine ⟨t,?_,⟨ready.installed,ready.args,?_,rest,ready.contents,ready.active,ready.size,
    ready.bound,ready.limit⟩,rfl,Ethereum.Sat256.subNat_toNat _ _,⟨rfl,rfl,rfl⟩⟩
  · rw [refStep,Ethereum.EVM.step_tstore s
      (by unfold Ethereum.EVM.decode; rw [lookup (ready.hit hit)]; rfl),ha]
    have len : ¬(⟨0⟩::b::tail).length - 2 + 0 > 1024 := by
      rw [← rest,List.length_map] at height; simp only [List.length_cons]; omega
    dsimp only
    rw [ite_eq_right len]
    obtain ⟨acc,existsOwner⟩ := mirror.existsOwner
    rw [existsOwner,←Slots.owner existsOwner]
    rfl
  · simp only [t,advance,mark,Word.add,show (⟨1⟩ : UInt256).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (ready.small hit)]; rw [ready.pos]

end FormalEVM.Bridge.ERC20.Pool
