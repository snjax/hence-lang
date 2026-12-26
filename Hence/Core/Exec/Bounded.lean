import Hence.Core.Exec.Housed
import Hence.Core.Spec.History
import Hence.Core.Spec.Tally
import Hence.Core.Sound.Open

/-! The limits of a package hold whenever the contract rests. The specification keeps them, and the
storage determines every value that they speak about. -/
namespace Hence.Core
open EVM
open Sound (account)

/-! ### Along a history -/

section
variable {P : Package} {x : Spec.Tally} {me : World.Address}

/-- A tally holds after everything that happens in one transaction, by calls at any depth. -/
theorem Spec.Counts.moves (h : P.spec.Counts x) (free : P.spec.assumes = []) {now : Nat} {d : Doors}
    {s t : Spec.State} (moves : P.Moves me now d s t) (good : Spec.Valid P.spec s ∧ x.Holds s) :
    Spec.Valid P.spec t ∧ x.Holds t := by
  induction moves using Package.Moves.rec (motive_2 := fun g r _ => ∀ s, g.Free → x.Holds s →
      Spec.Safe P.spec [] x.Step s g → Spec.Valid P.spec r.state ∧ x.Holds r.state) with
  | refl d s => exact good
  | @step d s t r c i real flow rest ihf ihr =>
    refine ihr (ihf s ?_ good.2 ?_)
    · have open_ := Spec.enter_free free s c i
      unfold Package.turn Spec.reenter
      repeat' split
      all_goals first | assumption | trivial
    · have safe := h.lasts s c i real.real good.1
      unfold Package.turn Spec.reenter
      repeat' split
      all_goals first | assumption | trivial
  | done r => rename_i s _ now safe; exact ⟨safe.1.1,safe.2.holds now⟩
  | shut s' a _ ih => rename_i s free now safe; exact ih s (free.2 s' a) now (safe s' a (free.1 a))
  | window during a _ ihm ihr =>
    rename_i s free now safe
    have meanwhile := ihm ⟨safe.1.1,safe.2.1.holds now⟩
    exact ihr _ (free.2 _ a) meanwhile.2 (safe.2.2 _ a ⟨meanwhile.1,Spec.claimed_nil⟩ (free.1 a))

theorem Spec.Counts.shown (h : P.spec.Counts x) (free : P.spec.assumes = []) {now : Nat} {f : Spec.Flow}
    {s t : Spec.State} (shown : P.AtCall me now f t) (open_ : f.Free) (has : x.Holds s)
    (safe : Spec.Safe P.spec [] x.Step s f) : Spec.Valid P.spec t ∧ x.Holds t := by
  induction shown generalizing s with
  | here => exact ⟨safe.1.1,safe.2.1.holds has⟩
  | shut s' a _ ih => exact ih (open_.2 s' a) has (safe s' a (open_.1 a))
  | window during a _ ih =>
    have meanwhile := h.moves free during ⟨safe.1.1,safe.2.1.holds has⟩
    exact ih (open_.2 _ a) meanwhile.2 (safe.2.2 _ a ⟨meanwhile.1,Spec.claimed_nil⟩ (open_.1 a))

/-- Every state that a history reaches is within the limits. -/
theorem Open.Reached.limits (limited : P.spec.Limited P.limits) {s : Spec.State} (h : Open.Reached P me s) :
    ∀ l ∈ P.limits, l.Holds s := by
  intro l mem
  rcases limited with none_ | ⟨free,each⟩
  · rw [none_] at mem; cases mem
  obtain ⟨x,counts,most⟩ := each l mem
  suffices Spec.Valid P.spec s ∧ x.Holds s from this.2.limit most
  induction h with
  | @born now c args r real typed flow =>
    have safe := counts.starts c args real.real
    obtain ⟨g,e,rfl⟩ := flow
    rw [show (P.spec.create c args).after [] = some (P.spec.create c args) by cases P.spec.create c args <;> rfl] at e
    rw [Option.some.inj e] at safe
    exact ⟨safe.1.1,safe.2.holds (.empty x)⟩
  | later _ moves ih => exact counts.moves free moves ih
  | @during _ s _ c i _ _ real shown ih =>
    exact counts.shown free shown (Spec.enter_free free s c i) ih.2 (counts.lasts s c i real.real ih.1)

/-- Every state that a history reaches is within the limits. -/
theorem Open.Since.limits (limited : P.spec.Limited P.limits) {o : Open.Origin}
    (fair : ∀ S, o = some S → ∀ s, S s → ∀ t, Open.Onward P me s t → ∀ l ∈ P.limits, l.Holds t) {s : Spec.State}
    (h : Open.Since P me o s) : ∀ l ∈ P.limits, l.Holds s := by
  cases o with
  | none => exact Open.Reached.limits limited h
  | some S => obtain ⟨t,here,on⟩ := h; exact fair S rfl t here s on

/-- What a state needs so that the limits hold in it and ever after: the invariants, and for each limit the count that
    shows it. A real contract has both if it has followed its specification since its creation. -/
theorem Open.Onward.limits (free : P.spec.assumes = []) {s t : Spec.State} (valid : Spec.Valid P.spec s)
    (each : ∀ l ∈ P.limits, ∃ x : Spec.Tally, P.spec.Counts x ∧ x.limit = some l ∧ x.Holds s) (h : Open.Onward P me s t) :
    ∀ l ∈ P.limits, l.Holds t := by
  intro l mem
  obtain ⟨x,counts,most,now⟩ := each l mem
  suffices Spec.Valid P.spec t ∧ x.Holds t from this.2.limit most
  induction h with
  | refl => exact ⟨valid,now⟩
  | later _ moves ih => exact counts.moves free moves ih
  | @during _ u _ c i _ _ real shown ih =>
    exact counts.shown free shown (Spec.enter_free free u c i) ih.2 (counts.lasts u c i real.real ih.1)
end

/-! ### In the storage -/

theorem Spec.Ty.under_lt {t : Spec.Ty} {n k : Nat} (h : t.under n = true) (fits : t.has k = true) : k < n := by
  unfold under at h
  unfold has at fits
  cases e : t.bound with
  | none => rw [e] at h; cases h
  | some b =>
    rw [e] at h fits
    simp only [Option.any_some,Option.all_some,decide_eq_true_eq] at h fits
    omega

/-- Keys of these types fit the entry. -/
def Storage.Entry.houses : Storage.Entry → Nat → List Spec.Ty → Bool
  | .scalar slots, f, ts => ts.isEmpty && decide (f < slots.length)
  | .direct banks bits, f, [t] => t.under (2^bits) && decide (f < banks.length)
  | .direct .., _, _ => false
  | .hashed _ widths fields, f, ts => keys ts widths && decide (f < fields)
  | .chain first rest, f, ts => indices ts (first.dims.map (·.count) ++ Storage.limits rest) && f == 0
where
  indices : List Spec.Ty → List Nat → Bool
    | [], [] => true
    | t :: ts, n :: ns => t.under n && indices ts ns
    | _, _ => false
  keys : List Spec.Ty → List Nat → Bool
    | [], [] => true
    | t :: ts, w :: ws => t.under (256^w) && keys ts ws
    | _, _ => false

theorem Storage.Entry.houses_fits : ∀ {ts : List Spec.Ty} {ws ks : List Nat}, houses.keys ts ws = true →
    Spec.keysFit ts ks → Storage.Fits ks ws
  | [], [], [], _, _ => trivial
  | t :: ts, w :: ws, k :: ks, h, fit => by
    simp only [houses.keys,Bool.and_eq_true] at h
    exact ⟨Spec.Ty.under_lt h.1 fit.1,houses_fits h.2 fit.2⟩

theorem Storage.Entry.houses_below : ∀ {ts : List Spec.Ty} {ns ks : List Nat}, houses.indices ts ns = true →
    Spec.keysFit ts ks → Storage.Below ks ns
  | [], [], [], _, _ => trivial
  | t :: ts, n :: ns, k :: ks, h, fit => by
    simp only [houses.indices,Bool.and_eq_true] at h
    exact ⟨Spec.Ty.under_lt h.1 fit.1,houses_below h.2 fit.2⟩

theorem Storage.Entry.houses_admits {E : Storage.Entry} {f : Nat} {ts : List Spec.Ty} {ks : List Nat}
    (h : E.houses f ts = true) (fit : Spec.keysFit ts ks) : E.Admits ks f := by
  unfold houses at h
  split at h
  · simp only [Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq] at h
    obtain ⟨rfl,lt⟩ := h
    match ks, fit with
    | [], _ => exact ⟨rfl,lt⟩
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    match ks, fit with
    | [k], fit => exact ⟨⟨k,rfl,Spec.Ty.under_lt h.1 fit.1⟩,h.2⟩
  · cases h
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨houses_fits h.1 fit,h.2⟩
  · simp only [Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨houses_below h.1 fit,h.2⟩

theorem Spec.keysFit_words : ∀ {ts : List Spec.Ty} {ks : List Nat}, Spec.keysFit (ts.map Spec.Ty.key) ks →
    ks.length = ts.length ∧ ∀ x ∈ ks.zip ts, x.1 < x.2.bound.getD modulus
  | [], [], _ => ⟨rfl,by simp⟩
  | t :: ts, k :: ks, h => by
    obtain ⟨len,small⟩ := keysFit_words h.2
    refine ⟨congrArg (· + 1) len,fun x m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · have one := h.1
      cases t <;> simpa [Ty.key,Ty.has,Ty.bound,modulus] using one
    · exact small x m

/-- What `Open.Guarantee` says about the fields of a contract. -/
theorem Package.determined {P : Package} (ok : P.housed = true) : P.Determined :=
  fun a fs hs b ft ht _ mem _ fit =>
    have ⟨len,small⟩ := Spec.keysFit_words fit
    P.housed_same ok mem (fun _ valid => a.same b valid) fs ft hs ht len small

/-- Every value that the limit speaks about has a place in the storage, or it is a single value that the invariants
determine. -/
def Package.houses (P : Package) (l : Spec.Limit) : Bool :=
  P.housed && ((P.places.any fun (t,p) => p.part == .whole && t == l.table &&
    (P.layout.entries[p.entry]?).any (·.houses p.field l.keys) &&
      P.spec.tables.any fun u => u.name == t && u.keys.map Spec.Ty.key == l.keys) ||
  l.keys.isEmpty && P.spec.tables.any fun t => t.name == l.table && t.keys.isEmpty)

/-- Two valid states of one storage have the same values there. -/
theorem Package.houses_same {P : Package} [Hash] {asked : List EVM.Bytes} {store : Nat → Nat} {s t : Spec.State}
    {l : Spec.Limit} {left : Nat → Nat} (home : P.houses l = true) (a : Storage.Represents P.layout asked store (P.cells s) left)
    (b : Storage.Represents P.layout asked store (P.cells t) left) {code : EVM.Bytes} (fs : P.Fixed code s)
    (ft : P.Fixed code t) (hs : Spec.Valid P.spec s) (ht : Spec.Valid P.spec t)
    {ks : List Nat} (fit : Spec.keysFit l.keys ks) : s l.table ks = t l.table ks := by
  have same (c : Storage.Cell) (valid : P.layout.Valid c) : P.cells s c = P.cells t c := a.same b valid
  unfold houses at home
  rw [Bool.and_eq_true] at home
  obtain ⟨housed,home⟩ := home
  rcases (Bool.or_eq_true _ _).mp home with home | home
  rotate_left
  · simp only [Bool.and_eq_true,List.isEmpty_iff] at home
    obtain ⟨none_,home⟩ := home
    obtain ⟨T,mem,h⟩ := List.any_eq_true.mp home
    simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at h
    obtain ⟨name,flat⟩ := h
    rw [none_] at fit
    cases ks with
    | cons => exact absurd fit id
    | nil => rw [← name]; exact P.housed_same housed mem same fs ft hs ht (by rw [flat]; rfl) (by simp)
  obtain ⟨⟨T,p⟩,mem,h⟩ := List.any_eq_true.mp home
  simp only [Bool.and_eq_true,beq_iff_eq,Option.any_eq_true] at h
  obtain ⟨⟨⟨whole,rfl⟩,E,entry,keys⟩,own⟩ := h
  obtain ⟨u,mu,own⟩ := List.any_eq_true.mp own
  simp only [Bool.and_eq_true,beq_iff_eq] at own
  have valid : P.layout.Valid ⟨p.entry,ks,p.field⟩ := ⟨E,entry,Storage.Entry.houses_admits keys fit⟩
  have keyed := Spec.keysFit_words (own.2 ▸ fit)
  have := (P.housed_parted housed).same hs ht mem mu own.1 (bounded_words keyed.1 keyed.2) (same _ valid)
  dsimp only at this
  rwa [whole] at this

/-- A contract that rests is within its limits. -/
theorem Open.Past.limits {P : Package} [Hash] {asked : List EVM.Bytes} {me : World.Address}
    {j : World.Execution.State} {s : Spec.State} (limited : P.spec.Limited P.limits)
    (housed : ∀ l ∈ P.limits, P.houses l = true) (past : Open.Past P asked me j)
    (here : P.At asked (account me j) (.idle s)) : ∀ l ∈ P.limits, l.Holds s := by
  intro l mem ks fit
  obtain ⟨_,fair,past⟩ := past
  obtain ⟨t,reached,there⟩ := past s here
  rw [Package.houses_same (housed l mem) here.phase.2.1 there.phase.2.1 (here.fixed _ rfl) (there.fixed _ rfl) here.phase.2.2 there.phase.2.2 fit]
  exact reached.limits limited fair l mem ks fit

end Hence.Core
