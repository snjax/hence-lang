import Hence.Core.Exec.Rules
import Hence.Core.Spec.Sum

/-! When a commit of the specification reaches the tables that the code wrote.

Two states are compared at finitely many places. Sums over whole tables turn
into sums over the places that changed. -/
namespace Hence.Core.Spec
open EVM

/-- The state after a list of writes, newest first. -/
def State.puts (s : State) : List (String × List Nat × Nat) → State
  | [] => s
  | (t,ks,v) :: r => fun t' ks' => if t' = t ∧ ks' = ks then v else s.puts r t' ks'

theorem State.puts_else {s : State} {ps : List (String × List Nat × Nat)} {t : String} {ks : List Nat}
    (h : ∀ p ∈ ps, ¬ (t = p.1 ∧ ks = p.2.1)) : s.puts ps t ks = s t ks := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (if t = p.1 ∧ ks = p.2.1 then _ else s.puts ps t ks) = _
    rw [ite_eq_right (h p List.mem_cons_self)]
    exact ih fun x m => h x (List.mem_cons_of_mem _ m)

theorem State.puts_outside {s : State} {ps : List (String × List Nat × Nat)}
    {xs : List (String × List Nat)} (cover : ∀ q ∈ ps, (q.1,q.2.1) ∈ xs) (t : String) (ks : List Nat)
    (h : (t,ks) ∉ xs) : s.puts ps t ks = s t ks :=
  puts_else fun q m e => h (by rw [e.1,e.2]; exact cover q m)

theorem State.puts_beside {s : State} {ps : List (String × List Nat × Nat)} {t : String}
    {xs : List (List Nat)} (cover : ∀ q ∈ ps, q.1 = t → q.2.1 ∈ xs) (ks : List Nat) (h : ks ∉ xs) :
    s.puts ps t ks = s t ks :=
  puts_else fun q m e => h (by rw [e.2]; exact cover q m e.1.symm)

/-! ### Commits -/

variable {p : Core.Spec} {first : Bool} {s : State} {us : List Update}

/-- One touched place does not contradict itself and is covered. -/
def Sound (us : List Update) (s : State) (x : String × List Nat) : Prop :=
  clash (deltas us x.1 x.2) = false ∧ debits (deltas us x.1 x.2) ≤ s x.1 x.2

/-- One touched place ends with the value in `t`. -/
def Reaches (us : List Update) (s t : State) (x : String × List Nat) : Prop :=
  if solved (deltas us x.1 x.2) then credits (deltas us x.1 x.2) ≤ t x.1 x.2
  else t x.1 x.2 = result (deltas us x.1 x.2) (s x.1 x.2)

theorem changes_iff (xs : List (String × List Nat)) {t : State} (cover : ∀ x ∈ touched us, x ∈ xs)
    (same : ∀ T k, (T,k) ∉ xs → t T k = s T k) :
    Changes us s t ↔ ∀ x ∈ xs, Reaches us s t x := by
  constructor
  · intro h x _; exact h x.1 x.2
  · intro h T k
    by_cases mem : (T,k) ∈ xs
    · exact h _ mem
    · dsimp only
      rw [deltas_none fun m => mem (cover _ m),same T k mem]
      rfl

theorem Changes.outside (xs : List (String × List Nat)) {t : State} (cover : ∀ x ∈ touched us, x ∈ xs)
    (h : Changes us s t) : ∀ T k, (T,k) ∉ xs → t T k = s T k := by
  intro T k mem
  have := h T k
  rw [deltas_none fun m => mem (cover _ m)] at this
  exact this

private theorem calm_ {xs : List (String × List Nat)} (cover : ∀ x ∈ touched us, x ∈ xs)
    (each : ∀ x ∈ xs, Sound us s x) : ¬ us.any (fun u => clash (deltas us u.table u.keys)) = true := by
  intro h
  obtain ⟨u,m,bad⟩ := List.any_eq_true.mp h
  have := (each _ (cover _ (List.mem_map.mpr ⟨u,m,rfl⟩))).1
  rw [bad] at this
  cases this

private theorem covered_ {xs : List (String × List Nat)} (cover : ∀ x ∈ touched us, x ∈ xs)
    (each : ∀ x ∈ xs, Sound us s x) :
    us.all (fun u => funded (deltas us u.table u.keys) (s u.table u.keys)) = true :=
  List.all_eq_true.mpr fun u m => decide_eq_true (each _ (cover _ (List.mem_map.mpr ⟨u,m,rfl⟩))).2

/-- What is not a credit. A credit beside an unknown value only says how large the value has to be. -/
def besides (ds : List Delta) : List Delta := ds.filterMap fun | .add _ => none | d => some d

private theorem besides_mem {ds : List Delta} {d : Delta} (h : d ∈ besides ds) : d ∈ ds := by
  obtain ⟨a,m,e⟩ := List.mem_filterMap.mp h
  cases a <;> simp at e <;> exact e ▸ m

private theorem besides_or {ds : List Delta} {d : Delta} (h : d ∈ ds) : d ∈ besides ds ∨ ∃ n, d = .add n := by
  cases d with
  | add n => exact .inr ⟨n,rfl⟩
  | _ => exact .inl (List.mem_filterMap.mpr ⟨_,h,rfl⟩)

/-- No other solution `t'` has a better value at this place. A place without a choice has the same value in both. -/
def Settles (us : List Update) (t t' : State) (x : String × List Nat) : Prop :=
  match besides (deltas us x.1 x.2) with
  | [.solve .least] => t x.1 x.2 ≤ t' x.1 x.2
  | [.solve .greatest] => t' x.1 x.2 ≤ t x.1 x.2
  | _ => t' x.1 x.2 = t x.1 x.2

theorem Settles.prefers {t t' : State} {u : Update} (mem : u ∈ us) (h : Settles us t t' (u.table,u.keys)) :
    u.Prefers t t' false := by
  have own : u.delta ∈ deltas us u.table u.keys :=
    List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨mem,by simp⟩,rfl⟩
  have only {d : Delta} (e : besides (deltas us u.table u.keys) = [d]) : u.delta = d ∨ ∃ n, u.delta = .add n :=
    (besides_or own).imp_left fun m => List.mem_singleton.mp (e ▸ m)
  unfold Settles at h
  unfold Update.Prefers
  dsimp only at h ⊢
  split at h
  · next e => rcases only e with e | ⟨n,e⟩ <;> rw [e] <;> simp [h]
  · next e => rcases only e with e | ⟨n,e⟩ <;> rw [e] <;> simp [h]
  · split
    · simp [h]
    · simp [h]
    · rfl

theorem Settles.strict {t t' : State} {x : String × List Nat} (h : Settles us t t' x)
    (ne : t' x.1 x.2 ≠ t x.1 x.2) : ∃ u ∈ us, u.Prefers t t' true := by
  have find {d : Delta} (e : besides (deltas us x.1 x.2) = [d]) : ∃ u ∈ us, u.delta = d ∧ u.table = x.1 ∧ u.keys = x.2 := by
    have m : d ∈ deltas us x.1 x.2 := besides_mem (e ▸ List.mem_singleton.mpr rfl)
    obtain ⟨u,m,e⟩ := List.mem_map.mp m
    have := List.mem_filter.mp m
    simp only [Bool.and_eq_true,beq_iff_eq] at this
    exact ⟨u,this.1,e,this.2⟩
  unfold Settles at h
  split at h
  · next e =>
    obtain ⟨u,m,d,a,b⟩ := find e
    refine ⟨u,m,?_⟩
    unfold Update.Prefers; rw [d,a,b]; simp only [ite_true]; omega
  · next e =>
    obtain ⟨u,m,d,a,b⟩ := find e
    refine ⟨u,m,?_⟩
    unfold Update.Prefers; rw [d,a,b]; simp only [ite_true]; omega
  · exact absurd h ne

/-- The commit reaches `t`. `alone` is only needed where the specification
    leaves a value open. -/
theorem commit_reaches {t : State} (xs : List (String × List Nat))
    (some_ : us ≠ [] ∨ first = true)
    (cover : ∀ x ∈ touched us, x ∈ xs) (each : ∀ x ∈ xs, Sound us s x)
    (same : ∀ T k, (T,k) ∉ xs → t T k = s T k) (reach : ∀ x ∈ xs, Reaches us s t x)
    (valid : Valid p t) (keeps : first = true ∨ ∀ i ∈ p.invariants, i.rule.Keeps s t)
    (alone : us.any (fun u => solved (deltas us u.table u.keys)) = true →
      ∀ t', Solution p first us s t' → (∀ T k, (T,k) ∉ xs → t' T k = s T k) →
        ∀ x ∈ xs, Settles us t t' x) :
    commit p first s us = .ok t := by
  have changes := (changes_iff xs cover same).mpr reach
  have sol : Solution p first us s t := ⟨changes,valid,keeps⟩
  unfold commit
  rw [ite_eq_right (fun h => by rcases some_ with a | a; exact a h.1; rw [a] at h; cases h.2),
    ite_eq_right (calm_ cover each),ite_eq_right (not_not_intro (covered_ cover each))]
  split
  · next open_ =>
    have best : Best p first us s t := by
      refine ⟨sol,fun t' h => ?_⟩
      have out := h.1.outside xs cover
      have all := alone open_ t' h out
      refine ⟨fun u m => (all _ (cover _ (List.mem_map.mpr ⟨u,m,rfl⟩))).prefers m,?_⟩
      by_cases same_ : ∀ x ∈ xs, t' x.1 x.2 = t x.1 x.2
      · refine .inl (funext fun T => funext fun k => ?_)
        by_cases mem : (T,k) ∈ xs
        · exact same_ _ mem
        · rw [out T k mem,same T k mem]
      · obtain ⟨x,no⟩ := Classical.not_forall.mp same_
        obtain ⟨mem,ne⟩ := Classical.not_imp.mp no
        exact .inr ((all x mem).strict ne)
    have ex : ∃ t, Best p first us s t := ⟨t,best⟩
    rw [dite_eq_left ex,ex.choose_spec.unique best]
  · next closed =>
    have state : s.update us = t := by
      funext T k
      by_cases mem : (T,k) ∈ xs
      · have := reach _ mem
        unfold Reaches at this
        by_cases tm : (T,k) ∈ touched us
        · obtain ⟨u,m,e⟩ := List.mem_map.mp tm
          cases e
          rw [ite_eq_right fun h => closed (List.any_eq_true.mpr ⟨u,m,h⟩)] at this
          exact this.symm
        · rw [deltas_none tm] at this
          have r : t T k = s T k := this
          rw [r]; unfold State.update; rw [deltas_none tm]; rfl
      · rw [same T k mem]; unfold State.update; rw [deltas_none fun m => mem (cover _ m)]; rfl
    dsimp only
    rw [state,ite_eq_right (not_not_intro valid.1),ite_eq_left sol]

/-- A debit without cover, or a value outside its type. -/
theorem commit_fails (xs : List (String × List Nat)) (inside : ∀ x ∈ xs, x ∈ touched us)
    (calm : ∀ u ∈ us, clash (deltas us u.table u.keys) = false)
    (bad : (∃ x ∈ xs, s x.1 x.2 < debits (deltas us x.1 x.2)) ∨
      (∀ u ∈ us, solved (deltas us u.table u.keys) = false) ∧ us ≠ [] ∧
        ∃ x ∈ xs, ∃ T ∈ p.tables, T.name = x.1 ∧
          T.value.has (result (deltas us x.1 x.2) (s x.1 x.2)) = false) :
    commit p first s us = .fail := by
  have some_ : us ≠ [] := by
    rcases bad with ⟨x,m,_⟩ | ⟨_,h,_⟩
    · intro e; rw [e] at inside; exact absurd (inside x m) List.not_mem_nil
    · exact h
  have calm' : ¬ us.any (fun u => clash (deltas us u.table u.keys)) = true := by
    intro h; obtain ⟨u,m,b⟩ := List.any_eq_true.mp h; rw [calm u m] at b; cases b
  unfold commit
  rw [ite_eq_right (fun h => some_ h.1),ite_eq_right calm']
  split
  · rfl
  · next all =>
    have all := Classical.not_not.mp all
    rcases bad with ⟨x,m,less⟩ | ⟨known,_,x,m,T,tm,name,wide⟩
    · obtain ⟨u,um,e⟩ := List.mem_map.mp (inside x m)
      subst e
      have := of_decide_eq_true (List.all_eq_true.mp all u um)
      exact absurd this (Nat.not_le_of_gt less)
    · rw [ite_eq_right fun h => by
        obtain ⟨u,um,b⟩ := List.any_eq_true.mp h
        rw [known u um] at b; cases b]
      dsimp only
      rw [ite_eq_left]
      intro typed
      have := typed T tm x.2
      rw [name] at this
      unfold State.update at this
      rw [wide] at this
      cases this

/-- An unknown without a solution: every state that the updates and the invariants
allow contradicts something. If a debit has no cover, the commit fails as well. -/
theorem commit_unsolved (xs : List (String × List Nat)) (cover : ∀ x ∈ touched us, x ∈ xs)
    (calm : ∀ u ∈ us, clash (deltas us u.table u.keys) = false)
    (asks : us.any (fun u => solved (deltas us u.table u.keys)) = true)
    (alone : (∀ x ∈ xs, debits (deltas us x.1 x.2) ≤ s x.1 x.2) →
      ∀ t, Solution p first us s t → (∀ T k, (T,k) ∉ xs → t T k = s T k) → False) :
    commit p first s us = .fail := by
  have some_ : us ≠ [] := by rintro rfl; cases asks
  have calm' : ¬ us.any (fun u => clash (deltas us u.table u.keys)) = true := by
    intro h; obtain ⟨u,m,b⟩ := List.any_eq_true.mp h; rw [calm u m] at b; cases b
  unfold commit
  rw [ite_eq_right (fun h => some_ h.1),ite_eq_right calm']
  split
  · rfl
  · next all =>
    have all := List.all_eq_true.mp (Classical.not_not.mp all)
    have covered : ∀ x ∈ xs, debits (deltas us x.1 x.2) ≤ s x.1 x.2 := by
      intro x _
      by_cases tm : x ∈ touched us
      · obtain ⟨u,um,e⟩ := List.mem_map.mp tm
        subst e
        exact of_decide_eq_true (all u um)
      · rw [deltas_none (t := x.1) (ks := x.2) tm]; exact Nat.zero_le _
    have none_ : ¬ ∃ t, Solution p first us s t := fun ⟨t,h⟩ => alone covered t h (h.1.outside xs cover)
    rw [dite_eq_right fun ⟨t,h⟩ => none_ ⟨t,h.1⟩,ite_eq_right none_]

/-- Values of the declared types stay so if every written value fits. -/
theorem typed_puts {tables : List Table} {ps : List (String × List Nat × Nat)} (old : Typed tables s)
    (new : ∀ q ∈ ps, ∀ t ∈ tables, t.name = q.1 → t.value.has q.2.2 = true) :
    Typed tables (s.puts ps) := by
  intro t mem keys
  induction ps with
  | nil => exact old t mem keys
  | cons q ps ih =>
    change t.value.has (if t.name = q.1 ∧ keys = q.2.1 then q.2.2 else s.puts ps t.name keys) = true
    split
    · next h => exact new q List.mem_cons_self t mem h.1
    · exact ih fun x m => new x (List.mem_cons_of_mem _ m)

theorem typed_zero {tables : List Table} (zero : ∀ t ∈ tables, t.value.has 0 = true) :
    Typed tables State.empty := fun t m _ => zero t m

/-- Nothing changes, although the code may write old values again. -/
theorem commit_quiet {ps : List (String × List Nat × Nat)}
    (same : ∀ q ∈ ps, q.2.2 = s q.1 q.2.1) : commit p false s [] = .ok (s.puts ps) := by
  rw [commit_nil]
  congr 1
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    funext t ks
    change _ = if t = q.1 ∧ ks = q.2.1 then q.2.2 else s.puts ps t ks
    split
    · next h => rw [same q List.mem_cons_self,h.1,h.2]
    · rw [← ih fun x m => same x (List.mem_cons_of_mem _ m)]

/-- The total that a sum invariant fixes. -/
theorem total_of {T : String} {tys : List Ty} {e : Expr} {v : Nat} (valid : Valid p s) (i : Invariant)
    (mem : i ∈ p.invariants) (rule : i.rule = .whole T tys e) (eval : e.eval s nobody [] = some v) :
    Total s T tys v := by
  have := valid.2 i mem
  rw [rule] at this
  obtain ⟨n,h,total⟩ := Rule.whole_holds.mp this
  rw [eval] at h
  cases h
  exact total

theorem holds_sum {T : String} {tys : List Ty} {e : Expr} {v : Nat} (eval : e.eval s nobody [] = some v)
    (total : Total s T tys v) : (Rule.whole T tys e).Holds s := Rule.whole_holds.mpr ⟨v,eval,total⟩

/-- The total that a rule about a sum fixes, from the rule alone. -/
theorem total_holds {T : String} {tys : List Ty} {e : Expr} {v : Nat} (rule : (Rule.whole T tys e).Holds s)
    (eval : e.eval s nobody [] = some v) : Total s T tys v := by
  obtain ⟨n,h,total⟩ := Rule.whole_holds.mp rule
  rw [eval] at h
  cases h
  exact total

/-- Another solution does not lower the fraction of an invariant either. -/
theorem solution_grows {t : State} (sol : Solution p first us s t) (later : first = false) (i : Invariant)
    (mem : i ∈ p.invariants) {x y : Expr} (rule : i.rule = .grows x y) {n d n' d' : Nat}
    (hn : x.eval s nobody [] = some n) (hd : y.eval s nobody [] = some d)
    (hn' : x.eval t nobody [] = some n') (hd' : y.eval t nobody [] = some d') : n*d' ≤ n'*d := by
  have h := (sol.2.2.resolve_left (by simp [later])) i mem
  rw [rule] at h
  obtain ⟨a,b,a',b',ha,hb,ha',hb',le⟩ := h
  rw [hn] at ha; rw [hd] at hb; rw [hn'] at ha'; rw [hd'] at hb'
  cases ha; cases hb; cases ha'; cases hb'
  exact le

/-- Facts about another solution at the touched places. -/
theorem solution_facts {t : State} (sol : Solution p first us s t) (xs : List (String × List Nat)) :
    ∀ x ∈ xs, Reaches us s t x := fun x _ => sol.1 x.1 x.2

/-! ### Before the constructor -/

/-- Every table is empty. -/
def State.Blank (s : State) : Prop := ∀ t ks, s t ks = 0

theorem State.Blank.total (h : s.Blank) (T : String) (tys : List Ty) : Total s T tys 0 :=
  (Total.empty T tys).adds.congr fun ks _ => h T ks

theorem State.Blank.typed (h : s.Blank) {tables : List Table}
    (zero : ∀ t ∈ tables, t.value.has 0 = true) : Typed tables s := by
  intro t m ks
  rw [h]; exact zero t m

end Hence.Core.Spec
