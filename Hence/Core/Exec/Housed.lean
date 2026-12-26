import Hence.Core.Exec.Goal
import Hence.Core.Exec.Text

/-! What `Package.housed` is for: the storage and the invariants determine every entry of every table. -/
namespace Hence.Core
open EVM (modulus)
open Storage

theorem fits_hosts {keys : List Spec.Ty} {widths : List Nat} {ks : List Nat} (len : ks.length = keys.length)
    (same : keys.length = widths.length) (small : ∀ x ∈ ks.zip keys, x.1 < x.2.bound.getD modulus)
    (wide : ∀ x ∈ keys.zip widths, x.1.bound.getD modulus ≤ 256^x.2) : Fits ks widths := by
  induction ks generalizing keys widths with
  | nil => cases keys <;> cases widths <;> simp_all [Fits]
  | cons k ks ih =>
    match keys, widths with
    | [],_ => contradiction
    | _ :: _,[] => contradiction
    | t :: ts, w :: ws =>
      simp only [List.zip_cons_cons,List.forall_mem_cons] at small wide
      exact ⟨Nat.lt_of_lt_of_le small.1 wide.1,ih (Nat.succ.inj len) (Nat.succ.inj same) small.2 wide.2⟩

theorem below_hosts {keys : List Spec.Ty} {ns ks : List Nat} (len : ks.length = keys.length)
    (same : keys.length = ns.length) (small : ∀ x ∈ ks.zip keys, x.1 < x.2.bound.getD modulus)
    (wide : ∀ x ∈ keys.zip ns, x.1.bound.getD modulus ≤ x.2) : Below ks ns := by
  induction ks generalizing keys ns with
  | nil => cases keys <;> cases ns <;> simp_all [Below]
  | cons k ks ih =>
    match keys, ns with
    | [],_ => contradiction
    | _ :: _,[] => contradiction
    | t :: ts, n :: ns =>
      simp only [List.zip_cons_cons,List.forall_mem_cons] at small wide
      exact ⟨Nat.lt_of_lt_of_le small.1 wide.1,ih (Nat.succ.inj len) (Nat.succ.inj same) small.2 wide.2⟩

/-- For every table with places, each part of its values and all keys of the right types, the storage has a
place of its own. -/
theorem Package.housed_cell {P : Package} {t : Spec.Table} (placed : P.placed t = true)
    {part : Piece} (one : part ∈ t.value.pieces) :
    ∃ p, (t.name,p) ∈ P.places ∧ p.part = part ∧ ∀ ks, ks.length = t.keys.length →
      (∀ x ∈ ks.zip t.keys, x.1 < x.2.bound.getD modulus) → P.layout.Valid ⟨p.entry,ks,p.field⟩ := by
  obtain ⟨⟨name,p⟩,member,here⟩ := List.any_eq_true.mp (List.all_eq_true.mp placed part one)
  simp only [Bool.and_eq_true,beq_iff_eq] at here
  obtain ⟨⟨rfl,rfl⟩,here⟩ := here
  rw [Option.any_eq_true] at here
  obtain ⟨e,at_,house⟩ := here
  refine ⟨p,member,rfl,fun ks len small => ⟨e,at_,?_⟩⟩
  · cases e with
    | scalar slots =>
      simp only [Entry.hosts,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq] at house
      rw [house.1] at len
      exact ⟨List.eq_nil_of_length_eq_zero len,house.2⟩
    | direct banks bits =>
      simp only [Entry.hosts,Bool.and_eq_true,decide_eq_true_eq] at house
      obtain ⟨one,field⟩ := house
      split at one
      · next k eq =>
        rw [eq] at len small
        obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
        exact ⟨⟨x,rfl,Nat.lt_of_lt_of_le (small (x,k) List.mem_cons_self) (of_decide_eq_true one)⟩,field⟩
      · cases one
    | hashed tag widths fields =>
      simp only [Entry.hosts,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at house
      exact ⟨fits_hosts len house.1.1 small house.2,house.1.2⟩
    | chain first rest =>
      simp only [Entry.hosts,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at house
      exact ⟨below_hosts len house.1.1 small house.2,house.1.2⟩

theorem bounded_words : ∀ {ts : List Spec.Ty} {ks : List Nat}, ks.length = ts.length →
    (∀ x ∈ ks.zip ts, x.1 < x.2.bound.getD modulus) → Spec.Bounded (ts.map (·.bound)) ks
  | [], [], _, _ => .nil
  | t :: ts, k :: ks, len, small => by
    refine .cons (fun n e => ?_) (bounded_words (Nat.succ.inj len) fun x m => small x (List.mem_cons_of_mem _ m))
    have := small (k,t) List.mem_cons_self
    dsimp only at this e
    rwa [e] at this

/-- Two states with the same storage agree about every value that has a place. -/
theorem Package.Parted.same {P : Package} (parted : P.Parted) {s u : Spec.State} (hs : Spec.Valid P.spec s)
    (hu : Spec.Valid P.spec u) {x : String × Place} (m : x ∈ P.places) {ks : List Nat}
    {t : Spec.Table} (mem : t ∈ P.spec.tables) (name : t.name = x.1) (keys : Spec.Bounded (t.keys.map (·.bound)) ks)
    (equal : P.cells s ⟨x.2.entry,ks,x.2.field⟩ = P.cells u ⟨x.2.entry,ks,x.2.field⟩) :
    x.2.part.of (s x.1 ks) = x.2.part.of (u x.1 ks) := by
  rw [← hold_spread,← hold_spread] at equal
  have m : x ∈ P.among x.2.entry x.2.field := Package.among_iff.mpr ⟨m,rfl,rfl⟩
  have alone {y : String × Place} (only : P.among x.2.entry x.2.field = [y]) (low : y.2.shift = 0) :
      x.2.part.of (s x.1 ks) = x.2.part.of (u x.1 ks) := by
    rw [P.hold_alone (c := ⟨x.2.entry,ks,x.2.field⟩) only low,P.hold_alone (c := ⟨x.2.entry,ks,x.2.field⟩) only low] at equal
    rw [only,List.mem_singleton] at m
    rw [m]; exact equal
  rcases parted.fitting hs (c := ⟨x.2.entry,ks,x.2.field⟩) m mem name keys with fs | ⟨y,only,low⟩
  · rcases parted.fitting hu (c := ⟨x.2.entry,ks,x.2.field⟩) m mem name keys with fu | ⟨y,only,low⟩
    · have a := parted.value fs m
      rw [equal] at a
      exact a.trans (parted.value fu m).symm
    · exact alone only low
  · exact alone only low

/-- Two states with the same storage have the same entries in every table with places, strings included. -/
theorem Package.placed_same {P : Package} (ok : P.housed = true) {t : Spec.Table} (placed : P.placed t = true)
    {s u : Spec.State} (same : ∀ c, P.layout.Valid c → P.cells s c = P.cells u c) {ks : List Nat}
    (len : ks.length = t.keys.length) (small : ∀ x ∈ ks.zip t.keys, x.1 < x.2.bound.getD modulus)
    (vs : Spec.Valid P.spec s) (vu : Spec.Valid P.spec u) (mem : t ∈ P.spec.tables) : s t.name ks = u t.name ks := by
  have hs := vs.1 t mem ks
  have hu := vu.1 t mem ks
  have each : ∀ part ∈ t.value.pieces, part.of (s t.name ks) = part.of (u t.name ks) := fun part one => by
    obtain ⟨p,there,rfl,cell⟩ := P.housed_cell placed one
    exact (P.housed_parted ok).same vs vu there mem rfl (bounded_words len small) (same _ (cell ks len small))
  generalize t.value = ty at each hs hu
  cases ty with
  | text most =>
    rw [Piece.has_text,decide_eq_true_eq] at hs hu
    have wide : most ≤ 32*((most+31)/32) := by omega
    refine (Piece.text_eq (Nat.le_trans hs wide) (Nat.le_trans hu wide)).mpr ⟨each .length List.mem_cons_self,fun i lt => ?_⟩
    exact each (.word i) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩))
  | _ => exact each .whole List.mem_cons_self

/-- Keys of types that all have a bound are below these bounds. -/
theorem Spec.keysFit_small : ∀ {ts : List Spec.Ty} {ks : List Nat}, ts.all (·.bound.isSome) = true → Spec.keysFit ts ks →
    ks.length = ts.length ∧ ∀ x ∈ ks.zip ts, x.1 < x.2.bound.getD modulus
  | [], [], _, _ => ⟨rfl,by simp⟩
  | t :: ts, k :: ks, all, h => by
    simp only [List.all_cons,Bool.and_eq_true] at all
    obtain ⟨len,small⟩ := keysFit_small all.2 h.2
    refine ⟨congrArg (· + 1) len,fun x m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · obtain ⟨b,eq⟩ := Option.isSome_iff_exists.mp all.1
      have one := h.1
      simp only [Spec.Ty.has,eq,Option.all_some,decide_eq_true_eq] at one
      simpa only [eq,Option.getD_some] using one
    · exact small x m

/-- Two states with the same code have the same value in every field that stands there. -/
theorem Package.graven_same {P : Package} {t : Spec.Table} (graven : P.graven t = true) {s u : Spec.State}
    {code : EVM.Bytes} (fs : P.Fixed code s) (fu : P.Fixed code u) {ks : List Nat} (len : ks.length = t.keys.length)
    (small : ∀ x ∈ ks.zip t.keys, x.1 < x.2.bound.getD modulus) : s t.name ks = u t.name ks := by
  simp only [Package.graven,Bool.and_eq_true] at graven
  obtain ⟨h,mem,is⟩ := List.any_eq_true.mp (List.all_eq_true.mp graven.2 ks (Spec.keyLists_mem len small))
  simp only [Bool.and_eq_true,beq_iff_eq] at is
  have := (fs h mem).symm.trans (fu h mem)
  rwa [is.1.1,is.1.2,is.2] at this

/-- Two valid states with the same storage and the same code have the same tables. So no table and no part of a string is missing in
what `Stands` and `Valid` say. -/
theorem Package.housed_same {P : Package} (ok : P.housed = true) {t : Spec.Table} (mem : t ∈ P.spec.tables)
    {s u : Spec.State} (same : ∀ c, P.layout.Valid c → P.cells s c = P.cells u c)
    {code : EVM.Bytes} (fs : P.Fixed code s) (fu : P.Fixed code u) (hs : Spec.Valid P.spec s) (hu : Spec.Valid P.spec u) {ks : List Nat} (len : ks.length = t.keys.length)
    (small : ∀ x ∈ ks.zip t.keys, x.1 < x.2.bound.getD modulus) : s t.name ks = u t.name ks := by
  have all := ok
  simp only [Package.housed,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true] at all
  rcases all.2.2 t mem with (placed | graven) | computed
  · exact P.placed_same ok placed same len small hs hu mem
  · exact Package.graven_same graven fs fu len small
  simp only [Package.computed,Bool.and_eq_true,List.isEmpty_iff] at computed
  obtain ⟨none_,computed⟩ := computed
  obtain ⟨i,rule,fixes⟩ := List.any_eq_true.mp computed
  rw [none_] at len
  rw [List.eq_nil_of_length_eq_zero len]
  have beside : ∀ T, P.beside t T = true → s T [] = u T [] := fun T h => by
    simp only [Package.beside,Bool.and_eq_true] at h
    obtain ⟨v,there,h⟩ := List.any_eq_true.mp h.2
    simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at h
    obtain ⟨⟨rfl,flat⟩,placed⟩ := h
    rcases (Bool.or_eq_true _ _).mp placed with placed | graven
    · exact P.placed_same ok placed same (by rw [flat]; rfl) (by simp) hs hu there
    · exact Package.graven_same graven fs fu (by rw [flat]; rfl) (by simp)
  rcases (Bool.or_eq_true _ _).mp fixes with fixes | sums
  · exact Spec.fixes_same beside fixes (hs.2 i rule) (hu.2 i rule)
  refine Spec.sums_same beside (fun T types h ks real => ?_) sums (hs.2 i rule) (hu.2 i rule)
  simp only [Package.stored,Bool.and_eq_true] at h
  obtain ⟨v,there,here⟩ := List.any_eq_true.mp h.2
  simp only [Bool.and_eq_true,beq_iff_eq] at here
  obtain ⟨⟨rfl,rfl⟩,placed⟩ := here
  have fits := Spec.keysFit_small h.1 real
  exact P.placed_same ok placed same fits.1 fits.2 hs hu there

end Hence.Core
