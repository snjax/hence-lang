import FormalEVM.Proof.StaticForward.Refine

namespace FormalEVM.Proof.StaticForward
open World World.Execution DSL.StaticForward

def description (raw : List Nat) : Spec :=
  (DSL.StaticForward.parse raw).toOption.getD ⟨"","",0,"",.abi⟩

def level : Mode → Nat
  | .abi => 0
  | .assumed _ => 1
  | .certified => 2

/-- Raw text and the actual target are indices. Only `assumed` mode
    provides a conditional result theorem with an extra premise. -/
structure Delivery (raw : List Nat) (a : Address) (init rt : Bytes)
    (sig n base total mode : Nat) : Prop where
  parsed : (DSL.StaticForward.parse raw).toOption = some (description raw)
  valid : ((description raw).contract a.val).valid = true
  arity : (description raw).arity = n
  small : n ≤ 7
  id : selector (description raw) = sig
  trust : level (description raw).mode = mode
  bytes : rt = code n sig a
  creation : Deployment.Price ((description raw).contract a.val) init rt base total
  runtime : ∀ (j : State) (f : Frame), Calls.precompile f.codeAt = false → j.ledger.code f.codeAt = rt →
    Refines (description raw) a j f
  closed : Surface.Closed ((description raw).contract a.val) rt

variable {raw : List Nat} {a : Address} {init rt : Bytes} {sig n base total mode : Nat}

theorem certify
    (parsed : (DSL.StaticForward.parse raw).toOption = some (description raw))
    (valid : ((description raw).contract a.val).valid = true) (arity : (description raw).arity = n)
    (small : n ≤ 7) (id : selector (description raw) = sig)
    (trust : level (description raw).mode = mode)
    (bytes : rt = code n sig a)
    (price : Deployment.Price ((description raw).contract a.val) init rt base total) :
    Delivery raw a init rt sig n base total mode := by
  subst n sig rt
  exact ⟨parsed,valid,rfl,small,rfl,trust,rfl,price,
    fun _ _ => checked small valid,
    fun _ _ native loaded => (checked small valid native loaded).refused⟩

/-- A client-only package may never be presented as a linked certificate. -/
structure Standalone (raw : List Nat) (a : Address) (init rt : Bytes)
    (sig n base total mode : Nat) : Prop where
  abi : Delivery raw a init rt sig n base total mode
  bare : mode < 2

theorem Standalone.assumed (pkg : Standalone raw a init rt sig n base total 1)
    {j : State} {f : Frame} (native : Calls.precompile f.codeAt = false)
    (loaded : j.ledger.code f.codeAt = rt) :
    ∃ e, (description raw).mode = .assumed e ∧
      (Assumes (description raw) a e j f → ∀ out data, run j f = some out →
        out.exit = .returned data → ∃ v, e.eval (ctx (description raw) f) = some v ∧
          v < 2^256 ∧ data = EVM.write 32 v) := by
  have trust := pkg.abi.trust
  cases declared : (description raw).mode with
  | assumed e =>
    exact ⟨e,rfl,fun h _ _ => (pkg.abi.runtime j f native loaded).conditional declared h⟩
  | _ => all_goals simp [declared,level] at trust

end FormalEVM.Proof.StaticForward
