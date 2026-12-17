import FormalEVM.IR.Region
import FormalEVM.World.ExactPath

/-! Certificates for a storage-writing continuation after an arbitrary call.
    The checkpoint on failure precedes the call. The local state, calldata,
    memory and observation list at resumption need not be fresh. -/
namespace FormalEVM.IR.Auto.Writer
open World World.Execution World.Calls
attribute [local irreducible] EVM.read EVM.Storage.run

/-- A storage write can need more gas than it burns, even in a warm slot. -/
structure Budget where
  cost : Nat
  need : Nat

def Budget.add (a b : Budget) : Budget :=
  ⟨a.cost + b.cost,max a.need (a.cost + b.need)⟩

abbrev Meter := EVM.Input → EVM.Storage.Env → EVM.Storage.State → List Nat → Budget

def Reaches (code : Bytes) (i : EVM.Input) (e : EVM.Storage.Env) (a : EVM.Frame)
    (s : EVM.Storage.State) (out : Option EVM.Storage.State) (bill : Budget) : Prop :=
  ∃ cost need b t, EVM.Storage.Path code i e a s cost need b t ∧
    match out with
    | none => EVM.Storage.step code i e b t = .exception
    | some u => bill = ⟨cost,need⟩ ∧ t = u ∧ EVM.step code i b = .halt 0 false []

variable {c : Bytes} {i : EVM.Input} {e : EVM.Storage.Env} {a b : EVM.Frame}
  {s t : EVM.Storage.State} {r : Option EVM.Storage.State}
  {bill : Budget} {pc k v g n : Nat} {xs : List Nat} {m : Bytes}

theorem Reaches.prepend (h : EVM.Storage.Path c i e a s g n b t)
    (tail : Reaches c i e b t r bill) : Reaches c i e a s r (Budget.add ⟨g,n⟩ bill) := by
  obtain ⟨_,_,_,_,path,last⟩ := tail
  refine ⟨_,_,_,_,h.trans path,?_⟩
  cases r with
  | none => exact last
  | some u =>
    obtain ⟨rfl,eq,ok⟩ := last
    exact ⟨rfl,eq,ok⟩

theorem Reaches.stop (op : (c[pc]?.getD 0).toNat = 0) :
    Reaches c i e ⟨pc,xs,m⟩ s (some s) ⟨0,0⟩ := by
  refine ⟨0,0,_,_,.refl _ _,rfl,rfl,?_⟩
  simp only [EVM.step, op]

theorem Reaches.violation (op : (c[pc]?.getD 0).toNat = 0x55) (ro : e.static = true) :
    Reaches c i e ⟨pc,k::v::xs,m⟩ s none bill :=
  ⟨0,0,_,_,.refl _ _,Region.violation op ro⟩

/-- Both the gas spent and the minimum gas for success are determined
    independently of the available gas and the rollback checkpoint. -/
def Delivers (p : Process) (out : Option EVM.Storage.State) (bill : Budget) : Prop :=
  ∀ (gas : Nat) (j : State),
    eval j {p with env.gas := gas} =
      match out with
      | none => some ⟨j,.exception,0,p.observations⟩
      | some u => if gas < bill.need then some ⟨j,.exception,0,p.observations⟩
                  else some ⟨patch p.journal p.env.owner u,.returned [],gas-bill.cost,p.observations⟩

theorem Reaches.delivers {p : Process} (h : Reaches (image p) (Pure.input p.env)
    (context p.journal p.env) p.cpu (project p.journal p.env.owner) r bill) :
    Delivers p r bill := by
  obtain ⟨cost,need,b,u,path,last⟩ := h
  intro gas j
  let q := {p with env.gas := gas}
  by_cases low : gas < need
  · rw [storage_short (p := q) path low j]
    cases r with
    | none => rfl
    | some u =>
      obtain ⟨rfl,_,_⟩ := last
      simp [low,q]
  rw [eval_storage (p := q) path (Nat.le_of_not_lt low) j]
  let z := applyStorage q cost b u
  cases r with
  | none =>
    have bad : step z = .halt .exception 0 := by
      have badStep : EVM.Storage.step (image z) (Pure.input z.env)
          (context z.journal z.env) z.cpu (project z.journal z.env.owner) = .exception := by
        change EVM.Storage.step (image p) (Pure.input p.env) (context p.journal p.env)
          b (project (patch p.journal p.env.owner u) p.env.owner) = _
        rw [project_patch]
        exact last
      rw [step,badStep]
    exact halt bad j
  | some v =>
    obtain ⟨rfl,rfl,ok⟩ := last
    dsimp only
    simp only [ite_eq_right low]
    exact halt (halt_pure (p := z) ok (Nat.zero_le _)) j

abbrev Effect := EVM.Input → EVM.Storage.Env → EVM.Storage.State → List Nat → EVM.Storage.State

def Checked (code : Bytes) (start width : Nat) (effect : Effect) (meter : Meter) : Prop :=
  ∀ i e s xs m, List.length xs = width →
    Reaches code i e ⟨start,xs,m⟩ s (if e.static then none else some (effect i e s xs))
      (meter i e s xs)

def Installed (code : Bytes) (start width : Nat) (effect : Effect) (meter : Meter) : Prop :=
  ∀ (p : Process), image p = code → p.cpu.pc = start → p.cpu.stack.length = width →
    Delivers p (if p.env.readOnly then none else some (effect (Pure.input p.env)
      (context p.journal p.env) (project p.journal p.env.owner) p.cpu.stack))
      (meter (Pure.input p.env) (context p.journal p.env) (project p.journal p.env.owner) p.cpu.stack)

theorem install {start width : Nat} {effect : Effect} {meter : Meter}
    (h : Checked c start width effect meter) :
    Installed c start width effect meter := by
  intro p img entry len
  apply Reaches.delivers
  rw [img, show p.cpu = ⟨start,p.cpu.stack,p.cpu.memory⟩ from by rw [← entry]]
  exact h _ _ _ _ _ len

end FormalEVM.IR.Auto.Writer
