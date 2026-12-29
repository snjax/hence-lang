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
theorem Package.housed_cell {P : Package} {t : Spec.Table} {part : Piece} (hosts : P.hosts t part = true) :
    ∃ p, (t.name,p) ∈ P.places ∧ p.part = part ∧ ∀ ks, ks.length = (t.keys ++ part.extra t.value).length →
      (∀ x ∈ ks.zip (t.keys ++ part.extra t.value), x.1 < x.2.bound.getD modulus) → P.layout.Valid ⟨p.entry,ks,p.field⟩ := by
  obtain ⟨⟨name,p⟩,member,here⟩ := List.any_eq_true.mp hosts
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
    Exec.spread s x.1 x.2.part ks = Exec.spread u x.1 x.2.part ks := by
  rw [← hold_spread,← hold_spread] at equal
  have m : x ∈ P.among x.2.entry x.2.field := Package.among_iff.mpr ⟨m,rfl,rfl⟩
  have alone {y : String × Place} (only : P.among x.2.entry x.2.field = [y]) (low : y.2.shift = 0) :
      Exec.spread s x.1 x.2.part ks = Exec.spread u x.1 x.2.part ks := by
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

/-- A place that has its word to itself: two states with the same storage agree there, for any keys. So are the words of a
long string, whose keys have one index more than the table. -/
theorem Package.Parted.same_wide {P : Package} (parted : P.Parted) {s u : Spec.State} {x : String × Place} (m : x ∈ P.places)
    (wide : 256 ≤ P.room x.1 x.2) {ks : List Nat}
    (equal : P.cells s ⟨x.2.entry,ks,x.2.field⟩ = P.cells u ⟨x.2.entry,ks,x.2.field⟩) :
    Exec.spread s x.1 x.2.part ks = Exec.spread u x.1 x.2.part ks := by
  rw [← hold_spread,← hold_spread] at equal
  obtain ⟨only,low⟩ := parted.alone (Package.among_iff.mpr ⟨m,rfl,rfl⟩) wide
  rw [P.hold_alone (c := ⟨x.2.entry,ks,x.2.field⟩) only low,P.hold_alone (c := ⟨x.2.entry,ks,x.2.field⟩) only low] at equal
  exact equal

/-- Two states with the same storage have the same entries in every table with places, strings included. -/
theorem Package.placed_same {P : Package} (ok : P.housed = true) {t : Spec.Table} (placed : P.placed t = true)
    {s u : Spec.State} (same : ∀ c, P.layout.Valid c → P.cells s c = P.cells u c) {ks : List Nat}
    (len : ks.length = t.keys.length) (small : ∀ x ∈ ks.zip t.keys, x.1 < x.2.bound.getD modulus)
    (vs : Spec.Valid P.spec s) (vu : Spec.Valid P.spec u) (mem : t ∈ P.spec.tables) : s t.name ks = u t.name ks := by
  have hs := vs.1 t mem ks
  have hu := vu.1 t mem ks
  have part : ∀ part, part.plain = true → P.hosts t part = true → part.of (s t.name ks) = part.of (u t.name ks) :=
    fun part plain one => by
      obtain ⟨p,there,rfl,cell⟩ := P.housed_cell one
      have none_ : p.part.extra t.value = [] := by cases h : p.part <;> first | rfl | (rw [h] at plain; contradiction)
      rw [none_,List.append_nil] at cell
      have := (P.housed_parted ok).same vs vu there mem rfl (bounded_words len small) (same _ (cell ks len small))
      rwa [spread_of _ _ plain,spread_of _ _ plain] at this
  obtain ⟨parts,form,all⟩ := List.any_eq_true.mp placed
  have each : ∀ x ∈ parts, x.plain = true → x.of (s t.name ks) = x.of (u t.name ks) :=
    fun x m plain => part x plain (List.all_eq_true.mp all x m)
  unfold Spec.Ty.forms at form
  rcases List.mem_cons.mp form with rfl | form
  · generalize t.value = ty at each hs hu
    cases ty with
    | text most =>
      rw [Piece.has_text,decide_eq_true_eq] at hs hu
      have wide : most ≤ 32*((most+31)/32) := by omega
      refine (Piece.text_eq (Nat.le_trans hs wide) (Nat.le_trans hu wide)).mpr ⟨each .length List.mem_cons_self rfl,fun i lt => ?_⟩
      exact each (.word i) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩)) rfl
    | _ => exact each .whole List.mem_cons_self rfl
  -- a string as Solidity keeps it
  split at form
  · next most is =>
    rw [List.mem_singleton] at form
    subst form
    rw [is,Piece.has_text,decide_eq_true_eq] at hs hu
    by_cases short : most < 32
    · rw [if_pos short] at each
      exact Piece.head_inj (by omega) (by omega) (each .head List.mem_cons_self rfl)
    · rw [if_neg short] at each all
      have head := each .head List.mem_cons_self rfl
      have wide : most ≤ 32*((most+31)/32) := by omega
      refine Piece.head_long_inj (Nat.le_trans hs wide) (Nat.le_trans hu wide) head fun j lt => ?_
      obtain ⟨p,there,is_long,cell⟩ := P.housed_cell (List.all_eq_true.mp all .long (by simp))
      rw [is] at cell
      have fit := cell (ks ++ [j]) (by simp [Piece.extra,len]) (by
        rw [List.zip_append (by rw [len]),List.forall_mem_append]
        exact ⟨small,by simp [Piece.extra,Spec.Ty.bound,lt]⟩)
      have := (P.housed_parted ok).same_wide there (Nat.le_of_eq (show 256 = P.room t.name p by unfold Package.room; rw [is_long])) (same _ fit)
      unfold Exec.spread at this
      rw [is_long,Piece.long_keys,Piece.long_at,Piece.long_at] at this
      rw [← List.nil_append [j],Piece.long_at,Piece.long_at]
      exact this
  · rcases List.mem_cons.mp form with rfl | form
    · have lo := each .compact List.mem_cons_self rfl
      have hi := each .spill (by simp) rfl
      simp only [Piece.of] at lo hi
      by_cases a : s t.name ks < Piece.escape <;> by_cases b : u t.name ks < Piece.escape <;>
        simp [a,b] at lo hi <;> omega
    · rw [List.mem_singleton] at form
      subst form
      have lo := each .limbLow List.mem_cons_self rfl
      have hi := each .limbHigh (by simp) rfl
      simp only [Piece.of] at lo hi
      exact (Nat.mod_add_div _ _).symm.trans (by rw [lo,hi,Nat.mod_add_div])

/-- No value of an expression with a cap exceeds it, in a typed state where the rules hold. -/
theorem Spec.Expr.cap_le {tables : List Spec.Table} {rules : List Spec.Rule} {e : Spec.Expr} {m : Nat}
    (h : e.cap tables rules = some m) {s : Spec.State} (ts : Spec.Typed tables s) (all : ∀ r ∈ rules, r.Holds s) {c : Spec.Ctx}
    {env : List Nat} {v : Nat} (ev : e.eval s c env = some v) : v ≤ m := by
  unfold Spec.Expr.cap at h
  split at h
  · cases h; simp only [Spec.Expr.eval,Option.some.injEq] at ev; omega
  · next T =>
    cases given : rules.findSome? (·.below T) with
    | some m' =>
      rw [given,Option.some_or] at h
      cases h
      obtain ⟨r,mem,is⟩ := List.exists_of_findSome?_eq_some given
      simp only [Spec.Expr.eval,Spec.evalAll,bind,Option.bind,pure,Option.some.injEq] at ev
      rw [← ev]
      exact Spec.Rule.below_le is (all r mem)
    | none =>
    rw [given,Option.none_or] at h
    obtain ⟨u,found,bound⟩ := Option.bind_eq_some_iff.mp h
    have mem := List.mem_of_find?_eq_some found
    have is := List.find?_some found
    simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at is
    simp only [Spec.Expr.eval,Spec.evalAll,bind,Option.bind,pure,Option.some.injEq] at ev
    have := ts u mem []
    rw [is.1,ev] at this
    simp only [Spec.Ty.has,bound,Option.all_some,decide_eq_true_eq] at this
    omega
  · cases h

/-- What an invariant that caps a table says about a key from the cap on. -/
theorem Spec.Rule.zeroFrom_zero {r : Spec.Rule} {t : String} {keys : List Spec.Ty} {tables : List Spec.Table}
    {rules : List Spec.Rule} {m : Nat} (h : r.zeroFrom t keys tables rules = some m) {s : Spec.State} (ts : Spec.Typed tables s)
    (all : ∀ r ∈ rules, r.Holds s) (holds : r.Holds s) {k : Nat}
    (fit : Spec.keysFit keys [k]) (big : m ≤ k) : s t [k] = 0 := by
  unfold Spec.Rule.zeroFrom at h
  split at h
  · next tys e t' =>
    split at h
    · next ok =>
      obtain ⟨rfl,rfl,_⟩ := ok
      have := holds [k] fit
      unfold Spec.Expr.True at this
      cases ev : e.eval s Spec.nobody [k] with
      | none => simp [Spec.Expr.eval,ev,bind,Option.bind] at this
      | some v =>
        have le := Spec.Expr.cap_le h ts all ev
        simp only [Spec.Expr.eval,Spec.evalAll,ev,Spec.Op.apply,bind,Option.bind,pure,List.getElem?_cons_zero,
          if_neg (show ¬ k < v by omega)] at this
        split at this <;> simp_all
    · cases h
  · cases h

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
  rcases (Bool.or_eq_true _ _).mp graven with single | pair
  · simp only [Package.oneInCode,Bool.and_eq_true] at single
    obtain ⟨h,mem,is⟩ := List.any_eq_true.mp (List.all_eq_true.mp single.2 ks (Spec.keyLists_mem len small))
    simp only [Bool.and_eq_true,beq_iff_eq] at is
    have := (fs h mem).symm.trans (fu h mem)
    rwa [is.1.1,is.1.2,is.2] at this
  · simp only [Bool.and_eq_true,List.isEmpty_iff] at pair
    rw [pair.1.1] at len
    rw [List.eq_nil_of_length_eq_zero len]
    have digit (p : Piece) (hp : p ∈ [Piece.limbLow, Piece.limbHigh]) :
        p.of (s t.name []) = p.of (u t.name []) := by
      obtain ⟨h,mem,is⟩ := List.any_eq_true.mp (List.all_eq_true.mp pair.2 p hp)
      simp only [Bool.and_eq_true,beq_iff_eq] at is
      have := (fs h mem).symm.trans (fu h mem)
      rwa [is.1.1,is.1.2,is.2] at this
    have lo := digit .limbLow List.mem_cons_self
    have hi := digit .limbHigh (by simp)
    simp only [Piece.of] at lo hi
    exact (Nat.mod_add_div _ _).symm.trans (by rw [lo,hi,Nat.mod_add_div])

/-- Each key has a scalar slot. Recover its value using the checked bounds of all fields of that word. -/
theorem Package.laned_same {P : Package} (parted : P.Parted) (fixed : P.fixedLanes = true)
    {t : Spec.Table} (laned : P.laned t = true) {s u : Spec.State}
    (same : ∀ c, P.layout.Valid c → P.cells s c = P.cells u c)
    (hs : Spec.Valid P.spec s) (hu : Spec.Valid P.spec u) {ks : List Nat} (len : ks.length = t.keys.length)
    (small : ∀ x ∈ ks.zip t.keys, x.1 < x.2.bound.getD modulus) : s t.name ks = u t.name ks := by
  have all := ((Bool.and_eq_true _ _).mp laned).2
  split at all
  · next n eq =>
    rw [eq] at len small
    obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp len
    have lt : k < n := small (k,.index n) List.mem_cons_self
    obtain ⟨x,m,good⟩ := List.any_eq_true.mp (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp all).2 k (List.mem_range.mpr lt))
    simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at good
    obtain ⟨⟨name,part⟩,all⟩ := good
    split at part
    · next i w lane =>
      have key : i = k := eq_of_beq part
      subst i
      let c : Storage.Cell := ⟨x.2.entry,[],x.2.field⟩
      have hit : x ∈ P.among c.entry c.field := Package.among_iff.mpr ⟨m,rfl,rfl⟩
      have equal := same c ((P.lane_cell fixed m (all x hit) []).mpr rfl)
      by_cases wide : ∃ y ∈ P.among c.entry c.field, 256 ≤ P.room y.1 y.2
      · obtain ⟨y,hy,large⟩ := wide
        have only := (parted.alone hy large).1
        rw [only,List.mem_singleton] at hit
        have e := parted.same_wide m (hit.symm ▸ large) equal
        rw [lane,name] at e
        exact e
      have fits {v} (hv : Spec.Valid P.spec v) : P.Fitting (Exec.spread v) c :=
        fun y my => P.lane_bound hv (all y my) (Nat.not_le.mp fun le => wide ⟨y,my,le⟩) _
      have a := parted.value (fits hs) hit
      rw [hold_spread,equal,← hold_spread] at a
      have e := a.trans (parted.value (fits hu) hit).symm
      rw [lane,name] at e
      exact e
    · contradiction
  · contradiction

/-- Two valid states with the same storage and the same code have the same tables. So no table and no part of a string is missing in
what `Stands` and `Valid` say. -/
theorem Package.housed_same {P : Package} (ok : P.housed = true) {t : Spec.Table} (mem : t ∈ P.spec.tables)
    {s u : Spec.State} (same : ∀ c, P.layout.Valid c → P.cells s c = P.cells u c)
    {code : EVM.Bytes} (fs : P.Fixed code s) (fu : P.Fixed code u) (hs : Spec.Valid P.spec s) (hu : Spec.Valid P.spec u) {ks : List Nat} (len : ks.length = t.keys.length)
    (small : ∀ x ∈ ks.zip t.keys, x.1 < x.2.bound.getD modulus) : s t.name ks = u t.name ks := by
  have all := ok
  simp only [Package.housed,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true] at all
  rcases all.2.2 t mem with (((placed | graven) | computed) | capped) | ⟨fixed,laned⟩
  · exact P.placed_same ok placed same len small hs hu mem
  · exact Package.graven_same graven fs fu len small
  rotate_right
  · exact P.laned_same (P.housed_parted ok) fixed laned same hs hu len small
  rotate_left
  · simp only [Package.capped,Bool.and_eq_true,decide_eq_true_eq] at capped
    obtain ⟨whole,capped⟩ := capped
    obtain ⟨i,rule,capped⟩ := List.any_eq_true.mp capped
    rw [Option.any_eq_true] at capped
    obtain ⟨m,caps,capped⟩ := capped
    obtain ⟨⟨name,p⟩,there,here⟩ := List.any_eq_true.mp capped
    simp only [Bool.and_eq_true,beq_iff_eq] at here
    obtain ⟨⟨rfl,part⟩,here⟩ := here
    rw [Option.any_eq_true] at here
    obtain ⟨e,at_,room⟩ := here
    have one : t.keys.length = 1 := by
      unfold Spec.Rule.zeroFrom at caps
      split at caps
      · split at caps
        · next ok => exact ok.2.1 ▸ ok.2.2
        · cases caps
      · cases caps
    obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp (len.trans one)
    obtain ⟨ty,tys⟩ := List.length_eq_one_iff.mp one
    have fit : Spec.keysFit t.keys [k] := by
      rw [tys]
      refine ⟨?_,trivial⟩
      have := small (k,ty) (by rw [tys]; exact List.mem_cons_self)
      unfold Spec.Ty.has
      cases b : ty.bound with
      | none => rfl
      | some n => rw [b] at this; simpa using this
    by_cases low : k < m
    · cases e with
      | chain first rest =>
        obtain ⟨n,counts,big,field⟩ := roomIn_one room
        have cell : P.layout.Valid ⟨p.entry,[k],p.field⟩ :=
          ⟨_,at_,by rw [Storage.Entry.Admits,counts]; exact ⟨⟨Nat.lt_of_lt_of_le low big,trivial⟩,field⟩⟩
        have := (P.housed_parted ok).same hs hu there mem rfl (bounded_words len small) (same _ cell)
        rw [part] at this
        exact this
      | _ => cases room
    · have holds {s : Spec.State} (v : Spec.Valid P.spec s) : ∀ r ∈ P.spec.invariants.map (·.rule), r.Holds s := fun _ m => by
        obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
        exact v.2 j mj
      rw [Spec.Rule.zeroFrom_zero caps hs.1 (holds hs) (hs.2 i rule) fit (Nat.not_lt.mp low),
        Spec.Rule.zeroFrom_zero caps hu.1 (holds hu) (hu.2 i rule) fit (Nat.not_lt.mp low)]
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
