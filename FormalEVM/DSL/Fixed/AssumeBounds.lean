import FormalEVM.DSL.Fixed.Assumed
import FormalEVM.DSL.Fixed.Property

/-! Reuse the ordinary Fixed dataflow prover with additional facts about
successful readWord continuations. Initial values never receive those facts. -/
namespace FormalEVM.DSL.Fixed.Assumed
variable {σ : Type}

def Starts (ctor : Constructor σ) (P : σ → Prop) :=
  ∀ (c : Context) xs, c.Canonical → Flow.All P (ctor.init c xs)

theorem Starts.booted {P : σ → Prop} {ts : List Field} {f : Context → Args ts (Flow σ)}
    (ok : ∀ c : Context, c.Canonical → Inputs (Flow.All P) ts (f c)) :
    Starts (boot ts f) P := by
  intro c xs env
  unfold boot
  dsimp only
  split
  · exact (ok c env).applied ‹_›
  · exact Flow.All.fail

theorem Starts.result {P : σ → Prop} {ctor : Constructor σ} {c : Context}
    {xs : List Nat} {x : σ} (start : Starts ctor P)
    (env : c.Canonical) (h : ctor.init c xs = .done x) : P x := by
  have post := start c xs env
  rw [h] at post
  exact post

macro "assumed_scalar " "[" defs:ident,* "]" " finish " close:tacticSeq : tactic =>
  `(tactic| (
    simp only [Inputs, Field.Legal, Atom.Legal, Field.Denote, Atom.Denote]
    intros
    try simp only [All, restrict_bind, restrict_pure, restrict_lift,
      restrict_require, restrict_insist, restrict_requireOr, restrict_ite]
    derive_with [readWordBound, Optional.exactAdd, Optional.exactSub, Property.exactMul,
      Property.exactDiv]
    all_goals try dsimp only
    all_goals try simp only [getter, List.map_cons, List.map_nil, InWord, Context.Canonical,
      $[$defs:ident],*, forall_const, and_true, true_and, true_implies, imp_self] at *
    repeat' apply And.intro
    all_goals first | assumption | exact True.intro | ($close:tacticSeq)))

/-- Constructor and all methods are discharged separately. The law is
available only for the branch that actually consumed the matching reply. -/
macro "verify_assumed_invariant " ctor:ident ", " table:ident
    " with " "[" defs:ident,* "]" " finish " close:tacticSeq : tactic =>
  `(tactic| (
    constructor
    · unfold $ctor:ident
      apply Starts.booted
      intro c env
      assumed_scalar [$[$defs:ident],*] finish $close:tacticSeq
    · unfold $table:ident
      repeat' with_reducible apply Preserves.cons
      all_goals first
        | exact Preserves.nil
        | exact Maintains.query
        | (apply Maintains.action
           intro s c before env
           assumed_scalar [$[$defs:ident],*] finish $close:tacticSeq)))

end FormalEVM.DSL.Fixed.Assumed
