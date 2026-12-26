import Hence.Core.Theory.Relation
import Hence.Core.Theory.Expression
import Hence.Core.Theory.Change
import Hence.Core.Spec.Explained

/-!
The relation of a method in the words of its source. `Method.Reads` has a
number where `Method.Does` has an evaluation, a proposition where it has a
condition, and the change of each place where it has a list of updates. For a
given method it unfolds to a statement that no longer mentions the syntax.
`reads_method` proves that it says the same as the flow.
-/
namespace Hence.Core.Spec

/-! ### Values that travel -/

/-- The numbers are as many as the slots and each one fits its slot. -/
def Sized : List Slot → List Nat → Prop
  | [], [] => True
  | s :: ss, v :: vs => (match s.limit with | some n => v < n | none => True) ∧ Sized ss vs
  | _, _ => False

theorem accepts_sized {slots : List Slot} {vs : List Nat} : accepts slots vs = true ↔ Sized (flat slots) vs := by
  unfold accepts
  generalize flat slots = ss
  induction ss generalizing vs with
  | nil => cases vs <;> simp [Sized]
  | cons s ss ih =>
    cases vs with
    | nil => simp [Sized]
    | cons v vs =>
      have here : s.accepts v = true ↔ (match s.limit with | some n => v < n | none => True) := by
        rw [Slot.accepts_iff,Below]; cases s.limit <;> simp
      rw [Sized,← ih,← here]
      simp only [List.length_cons,List.zip_cons_cons,List.all_cons,Bool.and_eq_true,beq_iff_eq,Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨a,b,d⟩; exact ⟨b,a,d⟩
      · rintro ⟨b,a,d⟩; exact ⟨a,b,d⟩

/-- Some numbers that fit the slots, one after the other. -/
def Takes : List Slot → (List Nat → Prop) → Prop
  | [], q => q []
  | s :: ss, q => ∃ v, (match s.limit with | some n => v < n | none => True) ∧ Takes ss fun vs => q (v :: vs)

theorem takes_iff : ∀ {ss : List Slot} {q : List Nat → Prop}, Takes ss q ↔ ∃ vs, Sized ss vs ∧ q vs
  | [], q => by
    refine ⟨fun h => ⟨[],trivial,h⟩,fun ⟨vs,f,h⟩ => ?_⟩
    cases vs with
    | nil => exact h
    | cons => exact f.elim
  | s :: ss, q => by
    simp only [Takes,takes_iff]
    constructor
    · rintro ⟨v,a,vs,b,h⟩; exact ⟨v :: vs,⟨a,b⟩,h⟩
    · rintro ⟨vs,f,h⟩
      cases vs with
      | nil => exact f.elim
      | cons v vs => exact ⟨v,f.1,vs,f.2,h⟩

/-! ### Names -/

/-- A number with the name that the source gives it. -/
def Named (_ : String) (q : Nat → Prop) : Prop := ∃ v, q v

/-- `let name = v`. -/
def Let (name : String) (v : Nat) (q : Nat → Prop) : Prop := Named name fun x => x = v ∧ q x

theorem let_iff {name : String} {v : Nat} {q : Nat → Prop} : Let name v q ↔ q v := by simp [Let,Named]

def label (names : List String) : String := names.headD "x"

/-! ### Updates -/

def Update.sets (u : Update) : Bool := match u.delta with | .set _ => true | .add _ | .sub _ | .solve _ => false

/-- `u` and `v` are at different places, or none of them is an assignment. -/
def Update.Clear (u v : Update) : Prop := u.table = v.table → (u.sets || v.sets) = true → u.keys ≠ v.keys

def Clears : List Update → Prop
  | [] => True
  | u :: us => ClearOf u us ∧ Clears us
where
  ClearOf (u : Update) : List Update → Prop
    | [] => True
    | v :: vs => u.Clear v ∧ ClearOf u vs

theorem clears_pairwise : ∀ {us : List Update}, Clears us ↔ us.Pairwise Update.Clear
  | [] => by simp [Clears]
  | u :: us => by
    have all : ∀ vs, Clears.ClearOf u vs ↔ ∀ v ∈ vs, u.Clear v := by
      intro vs; induction vs with
      | nil => simp [Clears.ClearOf]
      | cons v vs ih => simp [Clears.ClearOf,ih]
    rw [Clears,List.pairwise_cons,all,clears_pairwise]

private theorem clash_free (us : List Update) : clash (us.map (·.delta)) = false ↔
    us.Pairwise fun u v => (u.sets || v.sets) = false := by
  have sets (vs : List Update) : (assigned (vs.map (·.delta))).isEmpty = true ↔ ∀ v ∈ vs, v.sets = false := by
    induction vs with
    | nil => simp [assigned]
    | cons v vs ih =>
      obtain ⟨T,ks,d⟩ := v
      cases d <;> simp_all [assigned,Update.sets]
  unfold clash
  simp only [Bool.and_eq_false_iff,Bool.not_eq_false',sets,bne_eq_false_iff_eq,List.length_map]
  constructor
  · rintro (h | h)
    · exact List.pairwise_of_forall_mem_list fun a ma b mb => by simp [h a ma,h b mb]
    · match us, h with
      | [u], _ => simp
  · intro h
    match us, h with
    | [], _ => simp
    | [u], _ => simp
    | u :: v :: us, h =>
      refine .inl fun w m => ?_
      have ⟨a,b⟩ := List.pairwise_cons.mp h
      rcases List.mem_cons.mp m with rfl | m
      · exact (Bool.or_eq_false_iff.mp (a v List.mem_cons_self)).1
      · exact (Bool.or_eq_false_iff.mp (a w m)).2

theorem apart_clears {us : List Update} : Apart us ↔ Clears us := by
  rw [clears_pairwise]
  constructor
  · intro h
    refine List.pairwise_iff_forall_sublist.mpr fun {u v} sub same some_ keys => ?_
    have free := (clash_free _).mp (h u (sub.subset List.mem_cons_self))
    have both : [u,v].Sublist (us.filter fun w => w.table == u.table && w.keys == u.keys) := by
      have := sub.filter fun w => w.table == u.table && w.keys == u.keys
      simpa [same,keys] using this
    have := List.pairwise_iff_forall_sublist.mp free both
    simp_all
  · intro h u m
    refine (clash_free _).mpr ?_
    refine ((h.sublist List.filter_sublist).imp_of_mem) fun {a b} ma mb clear => ?_
    simp only [List.mem_filter,Bool.and_eq_true,beq_iff_eq] at ma mb
    exact Bool.eq_false_iff.mpr fun x => clear (ma.2.1.trans mb.2.1.symm) x (ma.2.2.trans mb.2.2.symm)

/-- For all lists of `n` numbers, one number after the other. -/
def Each : Nat → (List Nat → Prop) → Prop
  | 0, q => q []
  | n+1, q => ∀ k, Each n fun ks => q (k :: ks)

theorem each_iff : ∀ {n : Nat} {q : List Nat → Prop}, Each n q ↔ ∀ ks, ks.length = n → q ks
  | 0, q => by simp [Each]
  | n+1, q => by
    simp only [Each,each_iff]
    constructor
    · intro h ks len
      cases ks with
      | nil => cases len
      | cons k ks => exact h k ks (by simpa using len)
    · exact fun h k ks len => h (k :: ks) (by simp [len])

/-- The entry belongs to a table of the contract. -/
def Table.owns (x : Table) (T : String) (ks : List Nat) : Prop := x.name = T ∧ ks.length = x.keys.length

/-- The states agree wherever no table of the contract has an entry. No method reads such a place. -/
def Beyond (ts : List Table) (s t : State) : Prop := ∀ T ks, (∀ x ∈ ts, ¬ x.owns T ks) → t T ks = s T ks

/-- The new value of every entry of these tables. -/
def Entries (us : List Update) (s t : State) : List Table → Prop
  | [] => True
  | x :: ts => Each x.keys.length (fun ks => t x.name ks = after us x.name ks (s x.name ks)) ∧ Entries us s t ts

def inside (ts : List Table) (us : List Update) : Bool :=
  us.all fun u => ts.any fun x => x.name == u.table && u.keys.length == x.keys.length

theorem entries_iff {us : List Update} {s t : State} : ∀ {ts : List Table}, Entries us s t ts ↔
    ∀ x ∈ ts, ∀ ks, ks.length = x.keys.length → t x.name ks = after us x.name ks (s x.name ks)
  | [] => by simp [Entries]
  | x :: ts => by simp [Entries,entries_iff,each_iff]

theorem after_elsewhere {us : List Update} {T : String} {ks : List Nat} {old : Nat}
    (h : ∀ u ∈ us, ¬ (u.table = T ∧ ks = u.keys)) : after us T ks old = old := by
  have none : deltas us T ks = [] := by
    simp only [deltas,List.map_eq_nil_iff,List.filter_eq_nil_iff,Bool.and_eq_true,beq_iff_eq]
    exact fun u m e => h u m ⟨e.1,e.2.symm⟩
  rw [← result_after,none]; simp [result,assigned,debits,credits]

theorem becomes_entries {ts : List Table} {us : List Update} {s t : State} (h : inside ts us = true) :
    Becomes us s t ↔ Entries us s t ts ∧ Beyond ts s t := by
  have outside {T ks} (no : ∀ x ∈ ts, ¬ x.owns T ks) : after us T ks (s T ks) = s T ks := by
    refine after_elsewhere fun u m e => ?_
    obtain ⟨x,mx,hx⟩ := List.any_eq_true.mp (List.all_eq_true.mp h u m)
    simp only [Bool.and_eq_true,beq_iff_eq] at hx
    exact no x mx ⟨hx.1.trans e.1,e.2 ▸ hx.2⟩
  rw [entries_iff]
  constructor
  · exact fun b => ⟨fun x _ ks _ => b x.name ks,fun T ks no => (b T ks).trans (outside no)⟩
  · rintro ⟨e,b⟩ T ks
    by_cases x : ∃ x ∈ ts, x.owns T ks
    · obtain ⟨x,m,rfl,len⟩ := x; exact e x m ks len
    · have no : ∀ x ∈ ts, ¬ x.owns T ks := fun y m o => x ⟨y,m,o⟩
      rw [b T ks no,outside no]

/-- No line compares the states before and after. -/
def Rule.single : Rule → Bool
  | .grows .. => false
  | _ => true

end Hence.Core.Spec
