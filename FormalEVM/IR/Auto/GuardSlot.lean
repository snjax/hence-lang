import FormalEVM.IR.Dispatch
import FormalEVM.World.Gate
import FormalEVM.World.LocalCreateStorage

/-! An occupancy guard before a CREATE. Read the branch destination directly
    from the image. The rejection arm can be shared with an embedded image,
    provided it is a valid jump destination in the executing image. -/
namespace FormalEVM.IR.Auto.GuardSlot
open EVM World.Execution

private def width (code : Bytes) (pc : Nat) :=
  if (code[pc+1]?.getD 0).toNat = 0x60 then 1 else 2

def destination (code : Bytes) (pc : Nat) := read (width code pc) (code.drop (pc+2))
def after (code : Bytes) (pc : Nat) := pc + 2 + width code pc + 1

def check (code : Bytes) (pc : Nat) : Bool :=
  decide ((code[pc]?.getD 0).toNat = 0x54) &&
  decide ((code[pc+1]?.getD 0).toNat = 0x60 ∨ (code[pc+1]?.getD 0).toNat = 0x61) &&
  decide ((code[pc+2+width code pc]?.getD 0).toNat = 0x57) &&
  Region.reject code (destination code pc)

def cost (j : State) (f : World.Frame) (key paid : Nat) :=
  paid + Storage.sloadCost (j.warmSlot f.owner key) + 13

variable {code : Bytes} {pc key paid : Nat} {j : State} {f : World.Frame}

private theorem jump {i : Input} {value : Nat} (ok : check code pc = true) :
    Path code i ⟨pc+1,[value,key],[]⟩ 13
      ⟨if value = 0 then after code pc else destination code pc,[key],[]⟩ := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,op⟩,branch⟩,arm⟩ := ok
  have valid := of_decide_eq_true (Bool.and_eq_true_iff.mp arm).2
  refine Path.first (g := 3)
    (b := ⟨pc+2+width code pc,[destination code pc,value,key],[]⟩) ?_ (by simp) ?_
  · rcases op with h | h
    · simp only [destination, width, h, ↓reduceIte]
      exact Proof.Steps.push1 h rfl
    · simp only [destination, width, h, show (0x61 : Nat) ≠ 0x60 by decide, ↓reduceIte]
      exact Region.push2 h rfl
  exact .first (Proof.Steps.conditional branch valid) (by simp) (.refl _)

private theorem route (ok : check code pc = true)
    (path : Path code (World.Pure.input f) {} paid ⟨pc,[key,key],[]⟩) :
    Storage.Plain code (World.Pure.input f) (context j f) {} (project j f.owner)
      (cost j f key paid)
      ⟨if j.ledger.state.current f.owner key = 0 then after code pc else destination code pc,
        [key],[]⟩ ((project j f.owner).touch key) := by
  have op : (code[pc]?.getD 0).toNat = 0x54 := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1.1.1
  have load := Region.load (i := World.Pure.input f) (e := context j f)
    (s := project j f.owner) (k := key) (xs := [key]) (mem := []) op (by simp)
  exact Storage.join (Storage.join (.ofPure path) load) (.ofPure (jump ok))

theorem vacantPath (ok : check code pc = true)
    (path : Path code (World.Pure.input f) {} paid ⟨pc,[key,key],[]⟩)
    (free : j.ledger.state.current f.owner key = 0) :
    Storage.Plain code (World.Pure.input f) (context j f) {} (project j f.owner)
      (cost j f key paid) ⟨after code pc,[key],[]⟩ ((project j f.owner).touch key) := by
  simpa only [ite_eq_left free] using route (j := j) ok path

theorem vacant (ok : check code pc = true)
    (path : Path code (World.Pure.input f) {} paid ⟨pc,[key,key],[]⟩)
    (free : j.ledger.state.current f.owner key = 0)
    (img : j.ledger.code f.codeAt = code) (native : World.Calls.precompile f.codeAt = false)
    {result : Option Outcome}
    (tail : cost j f key paid ≤ f.gas → ∀ n, f.gas - cost j f key paid < n →
      LocalCreate.drive j n (applyStorage (start j f) (cost j f key paid)
        ⟨after code pc,[key],[]⟩ ((project j f.owner).touch key)) = result) :
    LocalCreate.run j f =
      if f.gas < cost j f key paid then some ⟨j,.exception,0,[]⟩ else result :=
  LocalCreate.run_storage (vacantPath ok path free) img native tail

theorem occupied (ok : check code pc = true)
    (path : Path code (World.Pure.input f) {} paid ⟨pc,[key,key],[]⟩)
    (busy : j.ledger.state.current f.owner key ≠ 0)
    (img : j.ledger.code f.codeAt = code) (native : World.Calls.precompile f.codeAt = false) :
    LocalCreate.run j f = some (if f.gas < cost j f key paid + 5 then ⟨j,.exception,0,[]⟩
      else ⟨j,.reverted [],f.gas-(cost j f key paid + 5),[]⟩) := by
  have guarded := route (j := j) ok path
  rw [ite_eq_right busy] at guarded
  have arm := (Bool.and_eq_true_iff.mp ok).2
  simp only [Region.reject, Region.sees, Bool.and_eq_true, decide_eq_true_eq] at arm
  obtain ⟨⟨a,b,c,d,_⟩,_⟩ := arm
  have deny : Gate.Deny code (destination code pc) := ⟨a,b,c,d⟩
  have full := Storage.join guarded (.ofPure (deny.path _ _ _ (by simp)))
  have stop : EVM.step code (World.Pure.input f)
      ⟨destination code pc+3,[0,0,key],[]⟩ = .halt 0 true [] := by
    simp only [EVM.step,deny.revert]
    rfl
  simpa only [Nat.add_zero, Nat.max_self, ↓reduceIte] using
    LocalCreate.run_terminal full (Storage.step_halt stop) img native

end FormalEVM.IR.Auto.GuardSlot
