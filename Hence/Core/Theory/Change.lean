import Hence.Core.Spec.Meaning

/-!
The change that a commit makes, place by place and without lists of updates to
filter. `commit_known` is for updates that are all known, `commit_best` for
those with a `?`.
-/
namespace Hence.Core.Spec

def Delta.plus : Delta → Nat
  | .add n => n
  | .set _ | .sub _ | .solve _ => 0
def Delta.minus : Delta → Nat
  | .sub n => n
  | .set _ | .add _ | .solve _ => 0
def Delta.known : Delta → Bool
  | .solve _ => false
  | .set _ | .add _ | .sub _ => true

/-- What the updates add to an entry. -/
def plus (T : String) (ks : List Nat) : List Update → Nat
  | [] => 0
  | u :: us => (if u.table = T ∧ ks = u.keys then u.delta.plus else 0) + plus T ks us

/-- What the updates take from an entry. -/
def minus (T : String) (ks : List Nat) : List Update → Nat
  | [] => 0
  | u :: us => (if u.table = T ∧ ks = u.keys then u.delta.minus else 0) + minus T ks us

/-- The entry after the updates. An assignment comes before everything else. -/
def after (us : List Update) (T : String) (ks : List Nat) (old : Nat) : Nat := go us
where
  go : List Update → Nat
    | [] => old - minus T ks us + plus T ks us
    | ⟨T',ks',d⟩ :: rest => match d with
      | .set n => if T' = T ∧ ks = ks' then n else go rest
      | .add _ | .sub _ | .solve _ => go rest

/-- The entry is one that the updates leave to be found. -/
def Sought (T : String) (ks : List Nat) : List Update → Prop
  | [] => False
  | u :: us => (u.delta.known = false ∧ u.table = T ∧ ks = u.keys) ∨ Sought T ks us

theorem deltas_cons (u : Update) (us : List Update) (T : String) (ks : List Nat) :
    deltas (u :: us) T ks = if u.table = T ∧ ks = u.keys then u.delta :: deltas us T ks else deltas us T ks := by
  unfold deltas
  rw [List.filter_cons]
  by_cases h : u.table = T ∧ ks = u.keys
  · simp [h.1,h.2]
  · have : (u.table == T && u.keys == ks) = false := by
      simp only [Bool.and_eq_false_iff,beq_eq_false_iff_ne]
      by_cases e : u.table = T
      · exact .inr fun x => h ⟨e,x.symm⟩
      · exact .inl e
    simp [this,h]

theorem credits_plus (T : String) (ks : List Nat) : ∀ us, credits (deltas us T ks) = plus T ks us
  | [] => rfl
  | ⟨T',ks',d⟩ :: us => by
    rw [deltas_cons,plus,← credits_plus T ks us]
    dsimp only
    split
    · cases d <;> simp [credits,Delta.plus]
    · simp

theorem debits_minus (T : String) (ks : List Nat) : ∀ us, debits (deltas us T ks) = minus T ks us
  | [] => rfl
  | ⟨T',ks',d⟩ :: us => by
    rw [deltas_cons,minus,← debits_minus T ks us]
    dsimp only
    split
    · cases d <;> simp [debits,Delta.minus]
    · simp

theorem result_after (us : List Update) (T : String) (ks : List Nat) (old : Nat) :
    result (deltas us T ks) old = after us T ks old := by
  have go : ∀ rest, (match assigned (deltas rest T ks) with | v :: _ => v | [] => old - minus T ks us + plus T ks us) =
      after.go us T ks old rest := by
    intro rest
    induction rest with
    | nil => rfl
    | cons u rest ih =>
      obtain ⟨T',ks',d⟩ := u
      rw [deltas_cons]
      dsimp only
      have other (h : ∀ n, d ≠ .set n) (ds : List Delta) : assigned (d :: ds) = assigned ds := by
        cases d <;> simp [assigned] at h ⊢
      cases d with
      | set n =>
        rw [after.go]
        by_cases e : T' = T ∧ ks = ks'
        · rw [ite_eq_left e,ite_eq_left e]; rfl
        · rw [ite_eq_right e,ite_eq_right e]; exact ih
      | add | sub | solve =>
        rw [after.go,← ih]
        by_cases e : T' = T ∧ ks = ks'
        · rw [ite_eq_left e,other (by simp)]
        · rw [ite_eq_right e]
  rw [after,← go us,result,debits_minus,credits_plus]
  cases assigned (deltas us T ks) <;> rfl

theorem solved_asked (T : String) (ks : List Nat) : ∀ us, solved (deltas us T ks) = true ↔ Sought T ks us
  | [] => by simp [deltas,solved,Sought]
  | ⟨T',ks',d⟩ :: us => by
    have ih := solved_asked T ks us
    rw [deltas_cons,Sought,← ih]
    dsimp only
    split
    · next e => cases d <;> simp [solved,Delta.known,e.1,e.2]
    · next e => simp [e]

/-- No entry is asked for. -/
def Plain (us : List Update) : Bool := us.all (·.delta.known)

theorem plain_none : ∀ {us : List Update}, Plain us = true → ∀ T ks, solved (deltas us T ks) = false := by
  intro us h T ks
  refine Bool.eq_false_iff.mpr fun x => ?_
  have x := (solved_asked T ks us).mp x
  induction us with
  | nil => exact x
  | cons u us ih =>
    simp only [Plain,List.all_cons,Bool.and_eq_true] at h
    rcases x with x | x
    · rw [h.1] at x; cases x.1
    · exact ih h.2 ((solved_asked T ks us).mpr x) x

/-- Two updates may meet at one place, but an assignment is alone at its place. -/
def Apart (us : List Update) : Prop := ∀ u ∈ us, clash (deltas us u.table u.keys) = false

/-- Everything that is taken away was there before. -/
def Funded (us : List Update) (s : State) : List Update → Prop
  | [] => True
  | ⟨T,ks,d⟩ :: rest => match d with
    | .sub _ => minus T ks us ≤ s T ks ∧ Funded us s rest
    | .set _ | .add _ | .solve _ => Funded us s rest

theorem minus_zero {T : String} {ks : List Nat} : ∀ {us : List Update},
    (∀ u ∈ us, ∀ n, u.delta = .sub n → ¬ (u.table = T ∧ ks = u.keys)) → minus T ks us = 0
  | [], _ => rfl
  | ⟨T',ks',d⟩ :: us, h => by
    rw [minus,minus_zero fun u m => h u (List.mem_cons_of_mem _ m)]
    split
    · next e => cases d with
      | sub n => exact (h _ List.mem_cons_self n rfl e).elim
      | set | add | solve => simp [Delta.minus]
    · rfl

theorem funded_all {us : List Update} {s : State} :
    us.all (fun u => funded (deltas us u.table u.keys) (s u.table u.keys)) = true ↔ Funded us s us := by
  have go : ∀ rest, Funded us s rest ↔ ∀ u ∈ rest, ∀ n, u.delta = .sub n → minus u.table u.keys us ≤ s u.table u.keys := by
    intro rest
    induction rest with
    | nil => simp [Funded]
    | cons u rest ih =>
      obtain ⟨T,ks,d⟩ := u
      cases d <;> simp [Funded,ih]
  rw [go,List.all_eq_true]
  simp only [funded,decide_eq_true_eq,debits_minus]
  refine ⟨fun h u m _ _ => h u m,fun h u m => ?_⟩
  by_cases e : ∃ v ∈ us, ∃ n, v.delta = .sub n ∧ v.table = u.table ∧ u.keys = v.keys
  · obtain ⟨v,vm,n,d,a,b⟩ := e
    have := h v vm n d
    rwa [a,← b] at this
  · rw [minus_zero fun v vm n d x => e ⟨v,vm,n,d,x⟩]; exact Nat.zero_le _

/-- The state after the updates, for every place. -/
def Becomes (us : List Update) (s t : State) : Prop := ∀ T ks, t T ks = after us T ks (s T ks)

variable {p : Core.Spec} {first : Bool} {s t : State} {us : List Update}

theorem changes_plain (h : Plain us = true) : Changes us s t ↔ Becomes us s t := by
  refine forall_congr' fun T => forall_congr' fun ks => ?_
  dsimp only
  rw [plain_none h]
  simp [result_after]

private theorem clash_any : us.any (fun u => clash (deltas us u.table u.keys)) = false ↔ Apart us := by
  simp [Apart]

/-- The whole meaning of a commit whose updates are all known. -/
theorem commit_known (h : Plain us = true) (some_ : us ≠ [] ∨ first = true) :
    commit p first s us = .ok t ↔ Apart us ∧ Funded us s us ∧ Becomes us s t ∧ Valid p t ∧
      (first = true ∨ ∀ i ∈ p.invariants, i.rule.Keeps s t) := by
  have ne : ¬ (us = [] ∧ first = false) := fun x => by rcases some_ with y | y <;> simp_all
  have unknown : us.any (fun u => solved (deltas us u.table u.keys)) = false := by simp [plain_none h]
  have here : Changes us s (s.update us) := (changes_plain h).mpr fun T ks => result_after us T ks (s T ks)
  have same (x : Becomes us s t) : t = s.update us := by
    funext T ks; exact (x T ks).trans (result_after us T ks (s T ks)).symm
  rw [commit,ite_eq_right ne,← clash_any,← funded_all]
  cases c : us.any fun u => clash (deltas us u.table u.keys) with
  | true => simp
  | false =>
    cases f : us.all fun u => funded (deltas us u.table u.keys) (s u.table u.keys) with
    | false => simp
    | true =>
      simp only [unknown,Bool.false_eq_true,ite_false,not_true_eq_false,true_and]
      constructor
      · intro ok
        split at ok
        · cases ok
        · split at ok
          · next sol => cases ok; exact ⟨(changes_plain h).mp sol.1,sol.2⟩
          · cases ok
      · rintro ⟨b,v,k⟩
        have e := same b
        subst e
        rw [ite_eq_right (by simpa using v.1),ite_eq_left ⟨here,v,k⟩]

theorem commit_none : commit p false s [] = .ok t ↔ t = s := by simp [commit,eq_comm]

/-- The same if some values are left to be found. -/
theorem commit_best (h : Plain us = false) :
    commit p first s us = .ok t ↔ Apart us ∧ Funded us s us ∧ Best p first us s t := by
  have asked : ∃ u ∈ us, ∃ k, u.delta = .solve k := by
    obtain ⟨u,m,k⟩ := List.all_eq_false.mp h
    refine ⟨u,m,?_⟩
    cases d : u.delta <;> simp [d,Delta.known] at k
    exact ⟨_,rfl⟩
  have ne : ¬ (us = [] ∧ first = false) := fun x => by obtain ⟨u,m,_⟩ := asked; rw [x.1] at m; cases m
  have unknown : us.any (fun u => solved (deltas us u.table u.keys)) = true := by
    obtain ⟨u,m,k,e⟩ := asked
    refine List.any_eq_true.mpr ⟨u,m,List.any_eq_true.mpr ⟨u.delta,?_,by rw [e]⟩⟩
    exact List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨m,by simp⟩,rfl⟩
  rw [commit,ite_eq_right ne,← clash_any,← funded_all]
  cases c : us.any fun u => clash (deltas us u.table u.keys) with
  | true => simp
  | false =>
    cases f : us.all fun u => funded (deltas us u.table u.keys) (s u.table u.keys) with
    | false => simp
    | true =>
      simp only [unknown,Bool.false_eq_true,ite_false,ite_true,not_true_eq_false,true_and]
      constructor
      · intro ok
        split at ok
        · next e => cases ok; exact e.choose_spec
        · split at ok <;> cases ok
      · intro b
        have e : ∃ t, Best p first us s t := ⟨t,b⟩
        rw [dite_eq_left e]
        exact congrArg Commit.ok (e.choose_spec.unique b)

end Hence.Core.Spec
