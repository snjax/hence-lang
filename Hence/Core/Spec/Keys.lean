import Hence.Core.Spec.Reverts

/-! Which keys the entries of a table can have.

A state is a function of a table and any list of numbers. The source gives each key a type, and nobody can read an entry whose
keys are not of these types. `Keyed` says that such an entry is always zero, so nothing can be hidden in it. The check
`Spec.keyed` reads this off the text of the methods, and `Spec/Keyed.lean` proves that it is enough. -/
namespace Hence.Core.Spec

/-- Every word has this type. The specification does not limit such a key, the layout of the storage does. -/
def Ty.wide (t : Ty) : Bool := t.bound.all (2^256 ≤ ·)

/-- One key for each type. A key of a type that is narrower than a word is a value of the type. -/
def suits : List Ty → List Nat → Prop
  | [], [] => True
  | t :: ts, n :: ns => (t.wide = true ∨ t.has n = true) ∧ suits ts ns
  | _, _ => False

/-- An entry that is not zero belongs to a table of the specification and has keys of its types. -/
def Keyed (p : Core.Spec) (s : State) : Prop :=
  ∀ T ks, s T ks ≠ 0 → ∃ t ∈ p.tables, t.name = T ∧ suits t.keys ks

theorem Keyed.empty {p : Core.Spec} : Keyed p .empty := fun _ _ h => absurd rfl h

/-- Every key that suits the first types suits the second ones. -/
def roomier : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => (b.wide || (!a.wide && a.bound.any fun m => b.bound.all (m ≤ ·))) && roomier as bs
  | _, _ => false

theorem suits.roomier : ∀ {as bs : List Ty} {ks : List Nat}, roomier as bs = true → suits as ks → suits bs ks
  | [], [], _, _, h => h
  | a :: as, b :: bs, k :: ks, ok, h => by
    simp only [Spec.roomier,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ok
    refine ⟨ok.1.imp_right fun ⟨narrow,le⟩ => ?_,roomier ok.2 h.2⟩
    have has := h.1.resolve_left (by rw [narrow]; decide)
    unfold Ty.has at has ⊢
    cases ea : a.bound with
    | none => rw [ea] at le; cases le
    | some m =>
      rw [ea] at has le
      cases eb : b.bound with
      | none => rfl
      | some n =>
        rw [eb] at le
        simp only [Option.all_some,Option.any_some,decide_eq_true_eq] at has le ⊢
        omega
  | _ :: _, _ :: _, [], _, h => h.elim

/-- Words that suit the types are an object. -/
theorem suits.object : ∀ {ts : List Ty} {ks : List Nat}, suits ts ks → (∀ k ∈ ks, k < 2^256) → Object ts ks
  | [], [], _, _ => trivial
  | t :: ts, k :: ks, h, small => by
    refine ⟨?_,object h.2 fun x m => small x (List.mem_cons_of_mem _ m)⟩
    have lt := small k List.mem_cons_self
    rcases h.1 with wide | has
    · unfold Ty.wide at wide
      cases t <;> simp only [Ty.key,Ty.has,Ty.bound,Option.all_some,Option.all_none,decide_eq_true_eq] at wide ⊢ <;>
        first | exact lt | exact Nat.lt_of_lt_of_le lt wide
    · cases t <;> first | exact has | (simp only [Ty.key,Ty.has,Ty.bound,Option.all_some,decide_eq_true_eq]; exact lt)

/-! ### The check -/

/-- The bounds keep every key within its type. -/
def narrow (b : Caps) (k : List (Option Nat)) : List Ty → List Expr → Bool
  | [], [] => true
  | t :: ts, e :: es => (t.wide || t.bound.all fun n => !e.exceeds b k n) && narrow b k ts es
  | _, _ => false

def Step.keyed (p : Core.Spec) (k : List (Option Nat)) : Step → Bool
  | .write table keys _ => p.tables.any fun t => t.name == table && narrow p.declared k t.keys keys
  | _ => true

def Body.keyed (p : Core.Spec) : Body → List (Option Nat) → Bool
  | .stop, _ | .ret _, _ => true
  | .step _ _ s rest, k => s.keyed p k && rest.keyed p (k ++ s.tops p.declared k)
  | .branch _ _ yes no rest, k => yes.keyed p k && no.keyed p k && rest.keyed p k
  | .inline _ _ _ args body rest, k =>
    let inner := args.map (·.upper p.declared k)
    body.keyed p inner && rest.keyed p (k ++ (body.bounds p.declared inner).getD [])

def Method.keyed (p : Core.Spec) (m : Method) : Bool := m.formed p && m.body.keyed p (answers m.inputs)

/-- Every method writes only entries of its tables, with keys of their types. -/
def keyed (p : Core.Spec) : Bool :=
  p.tables.all (·.value.has 0) && p.creation.keyed p && p.methods.all (·.keyed p) && p.receive.all (·.keyed p)

end Hence.Core.Spec
