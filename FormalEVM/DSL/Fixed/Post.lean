import FormalEVM.DSL.Fixed.Property

/-! Method-specific relations on the entry and exit state of a successful
call. The name must select a unique method in the declared API. -/
namespace FormalEVM.DSL.Fixed.Post
variable {σ : Type} {P : σ → Prop} {R : σ → σ → Prop}
    {ds : List (Endpoint σ)} {name : String} {d : Endpoint σ}

def Check (P : σ → Prop) (d : Endpoint σ) (R : σ → σ → Prop) : Prop :=
  ∀ s c xs, P s → c.Canonical → Flow.All (fun r => R s r.state) (d.admit s c xs)

def Claim (P : σ → Prop) (ds : List (Endpoint σ)) (name : String)
    (R : σ → σ → Prop) : Prop :=
  ∃ d, ds.filter (fun e => e.header.name == name) = [d] ∧ Check P d R

theorem Claim.atMethod (h : Claim P ds name R) (mem : d ∈ ds) (method : d.header.name = name) :
    Check P d R := by
  obtain ⟨e,unique,safe⟩ := h
  have selected : d ∈ ds.filter (fun e => e.header.name == name) := List.mem_filter.mpr
    ⟨mem, by simp [method]⟩
  rw [unique, List.mem_singleton] at selected
  subst e
  exact safe

theorem Claim.success {s : σ} {c : Context} {xs : List Nat} {tr : Transcript}
    {locked static : Bool} {r : Result σ}
    (h : Claim P ds name R) (mem : d ∈ ds) (method : d.header.name = name)
    (pre : P s) (env : c.Canonical) (ok : d.run s c xs locked static tr = some (.success r)) :
    R s r.state := by
  have safe := h.atMethod mem method
  unfold Endpoint.run at ok
  split at ok
  · cases tr <;> simp [Flow.replay] at ok
  next valid =>
    split at ok
    · split at ok <;> simp at ok
    have good := safe s c xs pre env
    simp at valid
    simp only [Endpoint.admit, valid.2, ite_true] at good
    exact good.success ok

theorem actionCheck {ts : List Field} {f : σ → Context → Args ts (Flow (Result σ))}
    (safe : ∀ s c, P s → c.Canonical → Inputs (Flow.All (fun r => R s r.state)) ts (f s c)) :
    Check P (action name ts f) R := by
  intro s c xs init env
  unfold Endpoint.admit
  split
  next valid => exact (safe s c init env).applied valid
  · trivial

theorem queryCheck {ts : List Field} {out : Atom} {f : σ → Context → Args ts (Flow Nat)}
    (safe : ∀ s, P s → R s s) : Check P (query name ts out f) R := by
  intro s c xs init _
  exact Preserves.query (P := R s) s c xs (safe s init)

macro "verify_fixed_post " "with " "[" defs:ident,* "]" " finish " close:tacticSeq : tactic =>
  `(tactic| (
    unfold Claim
    refine ⟨_, rfl, ?_⟩
    first
      | (apply queryCheck
         intro s pre)
      | (apply actionCheck
         intro s c pre ctx
         simp only [Inputs, Field.Legal, Atom.Legal, Field.Denote, Atom.Denote]
         intros
         derive_with [Optional.exactAdd, Optional.exactSub, Property.exactMul, Property.exactDiv])
    all_goals try dsimp only
    all_goals try simp only [InWord, Context.Canonical, $[$defs:ident],*,
      forall_const, and_true, true_and, true_implies, imp_self] at *
    repeat' apply And.intro
    all_goals first | assumption | exact True.intro | ($close:tacticSeq)))

end FormalEVM.DSL.Fixed.Post
