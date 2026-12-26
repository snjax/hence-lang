import Hence.Core.Theory.View

/-!
Updates with a `?`. The new state is the one that solves the invariants, or the
best of those that do. `best_here` says this for the entries of the contract's
tables. The other solutions are states too, and `any_state` turns a statement
about all of them into one about all values of these entries.
-/
namespace Hence.Core.Spec

/-- The new value of every entry of these tables, as far as it is known. -/
def Solves (us : List Update) (s t : State) : List Table → Prop
  | [] => True
  | x :: ts => Each x.keys.length (fun ks => (Sought x.name ks us → plus x.name ks us ≤ t x.name ks) ∧
      (¬ Sought x.name ks us → t x.name ks = after us x.name ks (s x.name ks))) ∧ Solves us s t ts

/-- The state is a possible result of these updates. -/
def Possible (p : Core.Spec) (first : Bool) (us : List Update) (s t : State) : Prop :=
  Solves us s t p.tables ∧ Holds p t ∧ (first = true ∨ Steps s t p.invariants)

/-- `t` is at least as good as `t'` at every place with a `min ?` or `max ?`. -/
def Better (t t' : State) : List Update → Prop
  | [] => True
  | u :: us => (match u.delta with
    | .solve .least => t u.table u.keys ≤ t' u.table u.keys
    | .solve .greatest => t' u.table u.keys ≤ t u.table u.keys
    | .solve .only | .set _ | .add _ | .sub _ => True) ∧ Better t t' us

/-- It is better at one of them. -/
def Strictly (t t' : State) : List Update → Prop
  | [] => False
  | u :: us => (match u.delta with
    | .solve .least => t u.table u.keys < t' u.table u.keys
    | .solve .greatest => t' u.table u.keys < t u.table u.keys
    | .solve .only | .set _ | .add _ | .sub _ => False) ∨ Strictly t t' us

/-- The entries of these tables are the same. -/
def Agree (t t' : State) : List Table → Prop
  | [] => True
  | x :: ts => Each x.keys.length (fun ks => t' x.name ks = t x.name ks) ∧ Agree t t' ts

def Finds (p : Core.Spec) (first : Bool) (us : List Update) (s t : State) : Prop :=
  Possible p first us s t ∧ ∀ t', Beyond p.tables s t' → Possible p first us s t' →
    Better t t' us ∧ (Agree t t' p.tables ∨ Strictly t t' us)

theorem better_iff {t t' : State} : ∀ {us : List Update}, (∀ u ∈ us, u.Prefers t t' false) ↔ Better t t' us
  | [] => by simp [Better]
  | u :: us => by
    rw [List.forall_mem_cons,better_iff,Better,Update.Prefers]
    refine and_congr_left fun _ => ?_
    split <;> simp_all
    split <;> simp_all

theorem strictly_iff {t t' : State} : ∀ {us : List Update}, (∃ u ∈ us, u.Prefers t t' true) ↔ Strictly t t' us
  | [] => by simp [Strictly]
  | u :: us => by
    have split_ (P : Update → Prop) : (∃ v ∈ u :: us, P v) ↔ P u ∨ ∃ v ∈ us, P v := by simp
    rw [split_,strictly_iff,Strictly,Update.Prefers]
    refine or_congr_left ?_
    split <;> simp_all
    split <;> simp_all

theorem agree_iff {t t' : State} : ∀ {ts : List Table}, Agree t t' ts ↔
    ∀ x ∈ ts, ∀ ks, ks.length = x.keys.length → t' x.name ks = t x.name ks
  | [] => by simp [Agree]
  | x :: ts => by simp [Agree,agree_iff,each_iff]

theorem agree_eq {ts : List Table} {s t t' : State} (a : Beyond ts s t) (b : Beyond ts s t') : t' = t ↔ Agree t t' ts := by
  rw [agree_iff]
  refine ⟨fun h _ _ _ _ => h ▸ rfl,fun h => funext fun T => funext fun ks => ?_⟩
  by_cases o : ∃ x ∈ ts, x.owns T ks
  · obtain ⟨x,m,rfl,len⟩ := o; exact h x m ks len
  · have no : ∀ x ∈ ts, ¬ x.owns T ks := fun x m y => o ⟨x,m,y⟩
    exact (b T ks no).trans (a T ks no).symm

theorem solves_iff {us : List Update} {s t : State} : ∀ {ts : List Table}, Solves us s t ts ↔
    ∀ x ∈ ts, ∀ ks, ks.length = x.keys.length → (Sought x.name ks us → plus x.name ks us ≤ t x.name ks) ∧
      (¬ Sought x.name ks us → t x.name ks = after us x.name ks (s x.name ks))
  | [] => by simp [Solves]
  | x :: ts => by simp [Solves,solves_iff,each_iff]

theorem changes_asked {us : List Update} {s t : State} : Changes us s t ↔ ∀ T ks,
    (Sought T ks us → plus T ks us ≤ t T ks) ∧ (¬ Sought T ks us → t T ks = after us T ks (s T ks)) := by
  refine forall_congr' fun T => forall_congr' fun ks => ?_
  dsimp only
  rw [credits_plus,result_after]
  by_cases h : Sought T ks us
  · simp [(solved_asked T ks us).mpr h,h]
  · have : solved (deltas us T ks) = false := Bool.eq_false_iff.mpr fun x => h ((solved_asked T ks us).mp x)
    simp [this,h]

theorem asked_mem {T : String} {ks : List Nat} : ∀ {us : List Update}, Sought T ks us → ∃ u ∈ us, u.table = T ∧ ks = u.keys
  | u :: us, h => by
    rcases h with h | h
    · exact ⟨u,List.mem_cons_self,h.2⟩
    · obtain ⟨v,m,e⟩ := asked_mem h; exact ⟨v,List.mem_cons_of_mem _ m,e⟩

theorem changes_entries {ts : List Table} {us : List Update} {s t : State} (h : inside ts us = true) :
    Changes us s t ↔ Solves us s t ts ∧ Beyond ts s t := by
  have outside {T ks} (no : ∀ x ∈ ts, ¬ x.owns T ks) : ∀ u ∈ us, ¬ (u.table = T ∧ ks = u.keys) := by
    intro u m e
    obtain ⟨x,mx,hx⟩ := List.any_eq_true.mp (List.all_eq_true.mp h u m)
    simp only [Bool.and_eq_true,beq_iff_eq] at hx
    exact no x mx ⟨hx.1.trans e.1,e.2 ▸ hx.2⟩
  rw [changes_asked,solves_iff]
  constructor
  · refine fun c => ⟨fun x _ ks _ => c x.name ks,fun T ks no => ?_⟩
    have unasked : ¬ Sought T ks us := fun a => by obtain ⟨u,m,e⟩ := asked_mem a; exact outside no u m e
    exact ((c T ks).2 unasked).trans (after_elsewhere (outside no))
  · rintro ⟨e,b⟩ T ks
    by_cases x : ∃ x ∈ ts, x.owns T ks
    · obtain ⟨x,m,rfl,len⟩ := x; exact e x m ks len
    · have no : ∀ x ∈ ts, ¬ x.owns T ks := fun y m o => x ⟨y,m,o⟩
      have unasked : ¬ Sought T ks us := fun a => by obtain ⟨u,m,e⟩ := asked_mem a; exact outside no u m e
      exact ⟨fun a => (unasked a).elim,fun _ => (b T ks no).trans (after_elsewhere (outside no)).symm⟩

theorem best_here {p : Core.Spec} {first : Bool} {us : List Update} {s t : State}
    (names : (p.tables.map (·.name)).Nodup) (far : Beyond p.tables s t) (tidy : Tidy p.tables s)
    (h : inside p.tables us = true) : Best p first us s t ↔ Finds p first us s t := by
  have sol {t : State} : Solution p first us s t ↔ Possible p first us s t ∧ Beyond p.tables s t := by
    rw [Solution,Possible,changes_entries h,steps_iff]
    constructor
    · rintro ⟨⟨a,far⟩,v,k⟩; exact ⟨⟨a,(valid_here names far tidy).mp v,k⟩,far⟩
    · rintro ⟨⟨a,v,k⟩,far⟩; exact ⟨⟨a,far⟩,(valid_here names far tidy).mpr v,k⟩
  simp only [Best,Finds,sol,better_iff,strictly_iff]
  constructor
  · rintro ⟨⟨a,_⟩,o⟩
    refine ⟨a,fun t' far' s' => ?_⟩
    have := o t' ⟨s',far'⟩
    rwa [agree_eq far far'] at this
  · rintro ⟨a,o⟩
    refine ⟨⟨a,far⟩,fun t' s' => ?_⟩
    have := o t' s'.2 s'.1
    rwa [← agree_eq far s'.2] at this

/-- `t` at the entries of the tables and `s` elsewhere. -/
def over (ts : List Table) (s t : State) : State := fun T ks =>
  if ts.any (fun x => x.name == T && ks.length == x.keys.length) then t T ks else s T ks

theorem over_beyond (ts : List Table) (s t : State) : Beyond ts s (over ts s t) := by
  intro T ks no
  have : ts.any (fun x => x.name == T && ks.length == x.keys.length) = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_
    obtain ⟨x,m,h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    exact no x m h
  simp [over,this]

/-- All states that agree with `s` outside of the tables are all values of a structure `α` that describes these tables. -/
theorem any_state {α : Type} {ts : List Table} {view : State → α} {raw : α → State}
    (back : ∀ s a, view (over ts s (raw a)) = a) (s : State) (q : α → Prop) :
    (∀ t, Beyond ts s t → q (view t)) ↔ ∀ a, q a :=
  ⟨fun h a => back s a ▸ h _ (over_beyond ts s (raw a)),fun h t _ => h (view t)⟩

theorem some_state {α : Type} {ts : List Table} {view : State → α} {raw : α → State}
    (back : ∀ s a, view (over ts s (raw a)) = a) (s : State) (q : α → Prop) :
    (∃ t, Beyond ts s t ∧ q (view t)) ↔ ∃ a, q a :=
  ⟨fun ⟨t,_,h⟩ => ⟨view t,h⟩,fun ⟨a,h⟩ => ⟨_,over_beyond ts s (raw a),(back s a).symm ▸ h⟩⟩

end Hence.Core.Spec
