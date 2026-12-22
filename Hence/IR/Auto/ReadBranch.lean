import Hence.IR.Auto.ReadWord
import Hence.World.CodeFixed

/-! A fixed input can select a storage getter even in code with other
    branches containing calls or CREATE. Follow a bounded pure prefix and
    discharge the first SLOAD and its continuation using ReadWord. -/
namespace Hence.IR.Auto.ReadWord
open EVM

private structure Reached (code : Bytes) (i : Input) (a : Frame) where
  pc : Nat
  key : Nat
  paid : Nat
  pre : Path code i a paid ⟨pc,[key],[]⟩
  tail : checked code pc = true

private def stop (code : Bytes) (i : Input) : (a : Frame) → Option (Reached code i a)
  | ⟨pc,[key],[]⟩ =>
    if ok : checked code pc = true then some ⟨pc,key,0,.refl _,ok⟩ else none
  | _ => none

-- The continuation requires empty memory. Decline allocating and
-- returning instructions before step can materialize a large slice.
private def walk (code : Bytes) (i : Input) : Nat → (a : Frame) → Option (Reached code i a)
  | 0,_ => none
  | n+1,a =>
    if [0x39,0x51,0x52,0xf3,0xfd].contains (code[a.pc]?.getD 0) then none else
    match move : step code i a with
    | .unsupported => stop code i a
    | .next g b =>
      if limit : 0 < g ∧ b.stack.length ≤ 1024 then
        (walk code i n b).map fun r => ⟨r.pc,r.key,g+r.paid,.cons move limit r.pre,r.tail⟩
      else none
    | _ => none

/-- Exact slot and total gas excluding that slot's warm/cold charge. -/
structure Charge where
  key : Nat
  base : Nat
  deriving Repr, DecidableEq

/-- Inspect at most 64 instructions up to and including SLOAD. No journal
    or frame gas is needed. A search miss carries no information. -/
def analyze (code : Bytes) (i : Input) : Option Charge :=
  (walk code i 64 {}).map fun r => ⟨r.key,r.paid + fee code r.pc⟩

open World.Execution

/-- Ordinary child frames use the owner's current storage and warmth.
    This includes rollback on exhaustion, even after the load. -/
theorem sound {j : State} {f : World.Frame} {code : Bytes} {b : Charge}
    (pass : analyze code (World.Pure.input f) = some b)
    (img : j.ledger.code f.codeAt = code)
    (native : World.Calls.precompile f.codeAt = false) :
    World.Execution.run j f = some (result j f b.key b.base) := by
  subst code
  obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp pass
  obtain ⟨a,pre,halt⟩ := path r.pre r.tail (context j f) (project j f.owner)
  have body := pre.terminal (Storage.step_halt halt) (entry := project j f.owner)
    (Nat.lt_succ_self f.gas)
  refine (of_storage native body ?_).1
  simp only [result,Nat.add_zero,Nat.max_self,project]
  split <;> simp [observe,World.Pure.observed]
  exact patch_project _ _

end Hence.IR.Auto.ReadWord

namespace Hence.World.Execution.Coverage
open IR.Auto

/-- Totality for this input only. The local-code alternative may perform
    other supported work. Use ReadWord.analyze to require a specific slot. -/
def staticRead (code data : Bytes) :=
  staticInput code data || (ReadWord.analyze code ⟨data,0⟩).isSome

theorem staticRead_total {j : State} {f : Frame} {code data : Bytes}
    (cert : staticRead code data = true) (input : Pure.input f = ⟨data,0⟩)
    (installed : j.ledger.code f.codeAt = code) (native : Calls.precompile f.codeAt = false) :
    ∃ a, run j f = some a := by
  rcases Bool.or_eq_true_iff.mp cert with old | load
  · exact staticInput_total old input installed native
  obtain ⟨b,pass⟩ := Option.isSome_iff_exists.mp load
  rw [← input] at pass
  exact ⟨_,ReadWord.sound pass installed native⟩

end Hence.World.Execution.Coverage
