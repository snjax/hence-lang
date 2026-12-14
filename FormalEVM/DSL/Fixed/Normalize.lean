import FormalEVM.DSL.Fixed.Protocol

/-! Right-associate partial computations in a Fixed.Flow. No arithmetic evaluator
is needed. The caller chooses which definitions to expose, all other operations
remain symbolic. Every rewrite below is a theorem of the original semantics. -/

namespace FormalEVM.DSL.Fixed.Normalize
open Lean.Parser.Tactic

variable {α β γ : Type}

theorem bindAssoc (x : Flow α) (f : α → Flow β) (g : β → Flow γ) :
    Flow.bind (Flow.bind x f) g = Flow.bind x (fun a => Flow.bind (f a) g) := by
  induction x with
  | call req resume ih => simp only [Flow.bind, ih]
  | _ => rfl

theorem liftBind (x : Option α) (f : α → Option β) :
    (liftM (x.bind f) : Flow β) = Flow.bind (liftM x) (fun a => liftM (f a)) := by
  cases x <;> rfl

/- Definitional equality of two lifted computations can force evaluation of
   an open arithmetic term, e.g. a checked product whose input is x / 10^18.
   A checked identity with an opaque implementation makes the head of each
   step neutral throughout reassociation. Only the equality below is used to
   remove the wrapper. No equalities about the computation are assumed. -/
private opaque boxed (x : α) : { y : α // y = x } := ⟨x,rfl⟩
private def hold (x : α) := (boxed x).val
private theorem restore (x : α) : hold x = x := (boxed x).property

private def locked (x : Option α) (k : α → Option β) := (hold x).bind k
private theorem lock (x : Option α) (k : α → Option β) :
    x.bind k = locked x k := by simp only [locked,restore]
private theorem unlock (x : Option α) (k : α → Option β) :
    locked x k = x.bind k := (lock x k).symm
private theorem liftLocked (x : Option α) (k : α → Option β) :
    (liftM (locked x k) : Flow β) = Flow.bind (liftM (hold x)) (fun y => liftM (k y)) :=
  liftBind (hold x) k
private theorem bindLocked (x : Option α) (k : α → Option β) (g : β → Flow γ) :
    Flow.bind (liftM (locked x k)) g =
      Flow.bind (liftM (hold x)) (fun y => Flow.bind (liftM (k y)) g) := by
  rw [liftLocked,bindAssoc]

theorem liftSome (x : α) : (liftM (some x) : Flow α) = .done x := rfl
theorem liftNone : (liftM (none : Option α) : Flow α) = .fail := rfl

theorem failed (k : α → Flow β) : Flow.bind .fail k = .fail := rfl
theorem denied (reason : String) (k : α → Flow β) :
    Flow.bind (.reason reason) k = .reason reason := rfl
theorem done (x : α) (k : α → Flow β) : Flow.bind (.done x) k = k x := rfl
theorem called (req : Request) (resume : Reply → Flow α) (k : α → Flow β) :
    Flow.bind (.call req resume) k = .call req (fun r => Flow.bind (resume r) k) := rfl

theorem noneBind (f : α → Option β) : (none : Option α).bind f = none := rfl

/-- Normalize an equality, a hypothesis or a subterm in a larger goal.
    Open helpers and right-associate Option first, protect unknown results
    while moving the binds across liftM, then restore the original terms.
    The final pass also covers Option computations unrelated to Flow. -/
macro "normalize_fixed" "[" rules:ident,* "]" loc:(location)? : tactic => do
  `(tactic|
    (simp (config := {implicitDefEqProofs := false, maxSteps := 250000, failIfUnchanged := false}) only
      [Bind.bind, Pure.pure, Option.bind_assoc, Option.bind_some, noneBind, $[$rules:ident],*] $[$loc]?
     <;> simp (config := {implicitDefEqProofs := false, maxSteps := 250000, failIfUnchanged := false}) only
       [lock] $[$loc]?
     <;> simp (config := {implicitDefEqProofs := false, maxSteps := 250000, failIfUnchanged := false}) only
       [↓bindLocked, ↓liftLocked, ↓bindAssoc, liftSome, liftNone, failed, denied, done, called,
        Bind.bind, Pure.pure, Option.bind_some, noneBind, $[$rules:ident],*] $[$loc]?
     <;> simp (config := {implicitDefEqProofs := false, maxSteps := 250000, failIfUnchanged := false}) only
       [unlock, restore] $[$loc]?))

macro "normalize_fixed" loc:(location)? : tactic =>
  `(tactic| normalize_fixed [] $[$loc]?)

end FormalEVM.DSL.Fixed.Normalize
