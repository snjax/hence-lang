import FormalEVM.World.Wire

namespace FormalEVM.World.Phase

/-- A request after dispatch and argument validation. The method name is the
    unique decoded name at the actual recipient, never a caller's annotation. -/
structure Query where
  owner : Address
  sender : Address
  method : String
  args : List Nat := []
  readOnly : Bool := false
  deriving DecidableEq, Repr

inductive Reply where
  | view (value : Nat)
  | callback (value : Nat)
  | reject
  deriving DecidableEq, Repr

abbrev Event := Query × Reply

/-- One boundary covers all protected addresses. read is evaluated on a
    single snapshot shared by every public observation of this phase.
    A callback receives the phase name from the interaction declaration. -/
structure Config (S Snap : Type) where
  owner : Address
  remote : Address
  policy : DSL.Policy
  snapshot : Snap
  read : Snap → Query → Option Nat
  callback : String → S → Query → Option (S × Nat)

variable {S Snap : Type} (p : Config S Snap)

/-- Authorization is scoped to the current interaction. The borrower must
    call a listed method on this lender, outside a static context. -/
def Permits (q : Query) (phase : String) : Prop :=
  ∃ names, p.policy = .callback names phase ∧ q.owner = p.owner ∧ q.sender = p.remote ∧
    q.readOnly = false ∧ q.method ∈ names

def grant (q : Query) : Option String :=
  match p.policy with
  | .closed => none
  | .callback allowed phase =>
    if q.owner = p.owner ∧ q.sender = p.remote ∧ q.readOnly = false ∧ q.method ∈ allowed
    then some phase else none

theorem granted {q : Query} {phase : String} :
    grant p q = some phase ↔ Permits p q phase := by
  cases h : p.policy <;> simp [grant, Permits, h] <;> grind

/-- A denied callback never invokes the hook. Only a successful authorized
    hook may change protected state. -/
def gate (s : S) (q : Query) : S × Reply :=
  match p.read p.snapshot q with
  | some n => (s, .view n)
  | none =>
    match grant p q with
    | none => (s, .reject)
    | some phase =>
      match p.callback phase s q with
      | none => (s, .reject)
      | some (t,n) => (t, .callback n)

def Consistent : Event → Prop
  | (q, .view n) => p.read p.snapshot q = some n
  | (q, .callback n) => ∃ phase s t, Permits p q phase ∧ p.callback phase s q = some (t,n)
  | (_, .reject) => True

/-- A named callback needs an independent invariant-preservation proof.
    With a closed policy this obligation is vacuous by construction. -/
def Preserves (valid : S → Prop) : Prop :=
  ∀ s q phase t n, valid s → Permits p q phase → p.callback phase s q = some (t,n) → valid t

theorem gate_safe {valid : S → Prop} (hook : Preserves p valid) {s : S} (h : valid s)
    (q : Query) :
    valid (gate p s q).1 ∧ Consistent p (q, (gate p s q).2) := by
  unfold gate
  split
  · exact ⟨h, by simpa [Consistent]⟩
  · split
    · exact ⟨h, trivial⟩
    · next phase gr =>
      have ok : Permits p q phase := (granted p).mp gr
      split
      · exact ⟨h, trivial⟩
      · next t n effect =>
        exact ⟨hook s q phase t n h ok effect, phase, s, t, ok, effect⟩

/-- Arbitrarily many entries and arbitrary nesting. Aborting a descendant
    keeps its observed calls in the trace, even when it discards all writes. -/
inductive Episode where
  | empty
  | visit (q : Query)
  | seq (first rest : Episode)
  | child (outcome : Exit) (body : Episode)
  deriving Repr

def run : Episode → S → S × List Event
  | .empty, s => (s, [])
  | .visit q, s =>
    let (t,r) := gate p s q
    (t, [(q,r)])
  | .seq a b, s =>
    let (t,as) := run a s
    let (u,bs) := run b t
    (u,as ++ bs)
  | .child e a, s =>
    let (t,es) := run a s
    (if e.success then t else s, es)

theorem safe {valid : S → Prop} (hook : Preserves p valid) (tr : Episode) {s : S}
    (h : valid s) : valid (run p tr s).1 ∧ ∀ e ∈ (run p tr s).2, Consistent p e := by
  induction tr generalizing s with
  | empty => exact ⟨h, by simp [run]⟩
  | visit q =>
    obtain ⟨good,ok⟩ := gate_safe p hook h q
    exact ⟨good, by simpa [run]⟩
  | seq a b ia ib =>
    obtain ⟨left, f⟩ := ia h
    obtain ⟨right, g⟩ := ib left
    refine ⟨right, ?_⟩
    intro e mem
    exact (List.mem_append.mp mem).elim (f e) (g e)
  | child e a ih =>
    obtain ⟨left, f⟩ := ih h
    exact ⟨by simp only [run]; split <;> assumption, f⟩

theorem closed (lock : p.policy = .closed) (tr : Episode) (s : S) :
    (run p tr s).1 = s := by
  induction tr generalizing s with
  | empty => rfl
  | visit q =>
    simp only [run, gate]
    cases p.read p.snapshot q <;> simp [grant, lock]
  | seq a b ia ib => simp [run, ia, ib]
  | child e a ih => simp [run, ih]

/-- The bridge from a real execution to the phase semantics must be
    proved, including correspondence of *all* protected observations. -/
def Models {W O : Type} (state : W → S) (events : List O → List Event) : Rule W O :=
  fun w _ a => ∃ tr, run p tr (state w) = (state a.pending, events a.observed)

theorem observed {valid : S → Prop} (hook : Preserves p valid)
    {W O : Type} {state : W → S} {events : List O → List Event}
    {w : W} {f : Frame} {a : Attempt W O}
    (entry : valid (state w)) (h : Models p state events w f a) :
    valid (state (a.finish w)) ∧ ∀ e ∈ events a.observed, Consistent p e := by
  obtain ⟨tr, path⟩ := h
  have ok := safe p hook tr entry
  rw [path] at ok
  exact ⟨by unfold Attempt.finish; split; exact ok.1; exact entry, ok.2⟩

end FormalEVM.World.Phase
