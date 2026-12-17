import FormalEVM.IR.Dispatch
import FormalEVM.World.Gate
import FormalEVM.World.LocalCreateStorage

/-! An occupancy guard before a CREATE. Read the branch destination directly
    from the image. The rejection arm can be shared with an embedded image,
    provided it is a valid jump destination in the executing image. -/
namespace FormalEVM.IR.Auto.GuardSlot
open EVM World.Execution

/-- A conditional jump to a verified rollback arm. `pc` points at the PUSH. -/
private def width (code : Bytes) (pc : Nat) :=
  if (code[pc]?.getD 0).toNat = 0x60 then 1 else 2

def target (code : Bytes) (pc : Nat) := read (width code pc) (code.drop (pc+1))
def fallThrough (code : Bytes) (pc : Nat) := pc + 1 + width code pc + 1

def branch (code : Bytes) (pc : Nat) : Bool :=
  decide ((code[pc]?.getD 0).toNat = 0x60 ∨ (code[pc]?.getD 0).toNat = 0x61) &&
  decide ((code[pc+1+width code pc]?.getD 0).toNat = 0x57) &&
  Region.reject code (target code pc)

def destination (code : Bytes) (pc : Nat) := target code (pc+1)
def after (code : Bytes) (pc : Nat) := fallThrough code (pc+1)

def check (code : Bytes) (pc : Nat) : Bool :=
  decide ((code[pc]?.getD 0).toNat = 0x54) && branch code (pc+1)

def cost (j : State) (f : World.Frame) (key paid : Nat) :=
  paid + Storage.sloadCost (j.warmSlot f.owner key) + 13

variable {code : Bytes} {pc key paid : Nat} {j : State} {f : World.Frame}

theorem jump {i : Input} {value : Nat} {xs : List Nat} {mem : Bytes}
    (ok : branch code pc = true) (room : xs.length ≤ 1022) :
    Path code i ⟨pc,value::xs,mem⟩ 13
      ⟨if value = 0 then fallThrough code pc else target code pc,xs,mem⟩ := by
  simp only [branch, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨op,cond⟩,arm⟩ := ok
  have valid := of_decide_eq_true (Bool.and_eq_true_iff.mp arm).2
  refine Path.first (g := 3)
    (b := ⟨pc+1+width code pc,target code pc::value::xs,mem⟩) ?_ (by simp; omega) ?_
  · rcases op with h | h
    · simp only [target, width, h, ↓reduceIte]
      exact Proof.Steps.push1 h rfl
    · simp only [target, width, h, show (0x61 : Nat) ≠ 0x60 by decide, ↓reduceIte]
      exact Region.push2 h rfl
  exact .first (Proof.Steps.conditional cond valid) (by simp; omega) (.refl _)

theorem denial (ok : branch code pc = true) : Gate.Deny code (target code pc) := by
  have arm := (Bool.and_eq_true_iff.mp ok).2
  simp only [Region.reject, Region.sees, Bool.and_eq_true, decide_eq_true_eq] at arm
  obtain ⟨⟨a,b,c,d,_⟩,_⟩ := arm
  exact ⟨a,b,c,d⟩

private theorem route (ok : check code pc = true)
    (path : Path code (World.Pure.input f) {} paid ⟨pc,[key,key],[]⟩) :
    Storage.Plain code (World.Pure.input f) (context j f) {} (project j f.owner)
      (cost j f key paid)
      ⟨if j.ledger.state.current f.owner key = 0 then after code pc else destination code pc,
        [key],[]⟩ ((project j f.owner).touch key) := by
  obtain ⟨op,checked⟩ := Bool.and_eq_true_iff.mp ok
  have load := Region.load (i := World.Pure.input f) (e := context j f)
    (s := project j f.owner) (k := key) (xs := [key]) (mem := []) (of_decide_eq_true op) (by simp)
  exact Storage.join (Storage.join (.ofPure path) load) (.ofPure (jump checked (by simp)))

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
  have deny : Gate.Deny code (destination code pc) := denial (Bool.and_eq_true_iff.mp ok).2
  have full := Storage.join guarded (.ofPure (deny.path _ _ _ (by simp)))
  have stop : EVM.step code (World.Pure.input f)
      ⟨destination code pc+3,[0,0,key],[]⟩ = .halt 0 true [] := by
    simp only [EVM.step,deny.revert]
    rfl
  simpa only [Nat.add_zero, Nat.max_self, ↓reduceIte] using
    LocalCreate.run_terminal full (Storage.step_halt stop) img native

end FormalEVM.IR.Auto.GuardSlot
