import Hence.Core.Spec.Property
import Hence.Core.Spec.Counters
import Hence.Core.Spec.Limit

/-!
Fields that count entries of a table. Nothing in a specification bounds the
number of calls, so a field that every call raises by one has no limit of its
own. But if each of these calls also fills a new entry of a table, the field
cannot exceed the number of entries, and a table with small keys has only so
many of them.

A tally says that a field is at most `step` for each entry of a table that is
not zero. An entry can belong to one key of the field: `balance(a)` counts the
entries of `owner` with the value `a`, `members(g)` those with the first key `g`.
-/
namespace Hence.Core
namespace Spec

structure Tally where
  counter : String
  /-- The types of the keys of the counter. -/
  fields : List Ty
  table : String
  /-- The types of the keys of the table. -/
  keys : List Ty
  /-- For every key of the counter the place where an entry names it: a key of the table, or its value. -/
  owner : List (Option Nat)
  step : Nat
  deriving Repr, DecidableEq

namespace Tally
variable {x : Tally} {s t u : State} {a : List Nat}

def named (ks : List Nat) (v : Nat) : Option Nat → Nat
  | some i => ks[i]?.getD 0
  | none => v

/-- One if this entry counts for `a`, and zero otherwise. -/
def hit (x : Tally) (a ks : List Nat) (v : Nat) : Nat :=
  if v ≠ 0 ∧ x.owner.map (named ks v) = a then 1 else 0

def hits (x : Tally) (s : State) (a : List Nat) (xs : List (List Nat)) : Nat :=
  (xs.map fun k => x.hit a k (s x.table k)).sum

/-- A counter rises by at most `step` for every new entry, and falls for every removed one. `xs`
    contains all entries that change. -/
def Moves (x : Tally) (s t : State) (a : List Nat) : Prop :=
  ∃ xs : List (List Nat), xs.Nodup ∧ (∀ k ∈ xs, keysFit x.keys k) ∧ (∀ k, k ∉ xs → t x.table k = s x.table k) ∧
    t x.counter a + x.step * x.hits s a xs ≤ s x.counter a + x.step * x.hits t a xs

/-- A change of the state that the tally survives. -/
def Step (x : Tally) (s t : State) : Prop := ∀ a, keysFit x.fields a → x.Moves s t a

/-- The counter does not exceed the entries that it counts. -/
def Holds (x : Tally) (s : State) : Prop := ∀ a, keysFit x.fields a → ∃ l : List (List Nat), l.Nodup ∧
  (∀ k ∈ l, keysFit x.keys k ∧ x.hit a k (s x.table k) = 1) ∧ s x.counter a ≤ x.step * l.length

theorem hit_le (x : Tally) (a ks : List Nat) (v : Nat) : x.hit a ks v ≤ 1 := by unfold hit; split <;> omega

theorem Step.refl (x : Tally) (s : State) : x.Step s s := fun _ _ =>
  ⟨[],.nil,by simp,fun _ _ => rfl,Nat.le_refl _⟩

theorem Holds.empty (x : Tally) : x.Holds .empty := fun _ _ =>
  ⟨[],.nil,by simp,Nat.zero_le _⟩

private theorem ones (f : List Nat → Nat) (le : ∀ k, f k ≤ 1) (xs : List (List Nat)) :
    (xs.filter fun k => f k = 1).length = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    have := le k
    rw [List.map_cons,List.sum_cons,← ih,List.filter_cons]
    by_cases one : f k = 1
    · simp [one]; omega
    · have : f k = 0 := by omega
      simp [this]

private theorem length_le {xs ys : List (List Nat)} (nd : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    have mem := sub List.mem_cons_self
    have := ih (ys := ys.erase x) nd fun k m =>
      (List.mem_erase_of_ne fun e => no (by rw [← e]; exact m)).mpr (sub (List.mem_cons_of_mem _ m))
    rw [List.length_erase_of_mem mem] at this
    have := List.length_pos_of_mem mem
    rw [List.length_cons]; omega

private theorem filter_parts (f : List Nat → Bool) (l : List (List Nat)) :
    l.length = (l.filter f).length + (l.filter fun k => !f k).length := by
  induction l with
  | nil => rfl
  | cons k l ih => cases h : f k <;> simp [h,ih] <;> omega

theorem Step.holds (h : x.Step s t) (now : x.Holds s) : x.Holds t := by
  intro a fit
  obtain ⟨l,nd,each,le⟩ := now a fit
  obtain ⟨xs,nx,typed,same,move⟩ := h a fit
  let old := l.filter fun k => decide (k ∉ xs)
  let gone := l.filter fun k => !decide (k ∉ xs)
  let new := xs.filter fun k => x.hit a k (t x.table k) = 1
  have hold := ones (fun k => x.hit a k (s x.table k)) (fun k => x.hit_le ..) xs
  have hnew : new.length = _ := ones (fun k => x.hit a k (t x.table k)) (fun k => x.hit_le ..) xs
  have parts : l.length = old.length + gone.length := filter_parts ..
  have less : gone.length ≤ (xs.filter fun k => x.hit a k (s x.table k) = 1).length := by
    refine length_le (nd.filter _) fun k m => ?_
    obtain ⟨m,inside⟩ := List.mem_filter.mp m
    exact List.mem_filter.mpr ⟨by simpa using inside,by simpa using (each k m).2⟩
  refine ⟨old ++ new,List.nodup_append.mpr ⟨nd.filter _,nx.filter _,?_⟩,?_,?_⟩
  · rintro k m k' m' rfl
    exact absurd (List.mem_filter.mp m').1 (by simpa using (List.mem_filter.mp m).2)
  · intro k m
    rcases List.mem_append.mp m with m | m
    · obtain ⟨m,outside⟩ := List.mem_filter.mp m
      rw [same k (by simpa using outside)]
      exact each k m
    · obtain ⟨m,one⟩ := List.mem_filter.mp m
      exact ⟨typed k m,by simpa using one⟩
  · unfold hits at move
    rw [List.length_append,hnew,Nat.mul_add]
    rw [hold] at less
    rw [parts,Nat.mul_add] at le
    have := Nat.mul_le_mul_left x.step less
    omega

/-! ### How many entries there are -/

/-- The number of keys if those at the places `pins` are given, counted from `i`. -/
def room (pins : List (Option Nat)) : List Ty → Nat → Option Nat
  | [], _ => some 1
  | t :: ts, i => if some i ∈ pins then room pins ts (i+1) else do return (← t.bound) * (← room pins ts (i+1))

private theorem heads (b r : Nat) (l : List (List Nat)) (small : ∀ k ∈ l, k.headD 0 < b)
    (each : ∀ h < b, (l.filter fun k => k.headD 0 = h).length ≤ r) : l.length ≤ b * r := by
  induction b generalizing l with
  | zero => cases l with
    | nil => simp
    | cons k l => exact absurd (small k List.mem_cons_self) (Nat.not_lt_zero _)
  | succ b ih =>
    have parts := filter_parts (fun k => decide (k.headD 0 = b)) l
    have rest := ih (l.filter fun k => !decide (k.headD 0 = b)) (fun k m => by
        obtain ⟨m,ne⟩ := List.mem_filter.mp m
        have := small k m
        have : k.headD 0 ≠ b := by simpa using ne
        omega) fun h lt => by
      refine Nat.le_trans ?_ (each h (by omega))
      rw [List.filter_filter]
      refine length_filter fun k => ?_
      simp only [Bool.and_eq_true]
      exact fun x => x.1
    have := each b (Nat.lt_succ_self b)
    rw [Nat.succ_mul]; omega
where
  length_filter {l : List (List Nat)} {p q : List Nat → Bool} (h : ∀ k, p k = true → q k = true) :
      (l.filter p).length ≤ (l.filter q).length := by
    rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter]
    exact List.countP_mono_left fun k _ => h k

private theorem tails {l : List (List Nat)} {h : Nat} {t : Ty} {ts : List Ty} (nd : l.Nodup)
    (fit : ∀ k ∈ l, keysFit (t :: ts) k ∧ k.headD 0 = h) :
    (l.map List.tail).Nodup ∧ ∀ k ∈ l.map List.tail, keysFit ts k ∧ h :: k ∈ l := by
  have whole : ∀ k ∈ l, k = h :: k.tail ∧ keysFit ts k.tail := by
    intro k m
    obtain ⟨f,e⟩ := fit k m
    cases k with
    | nil => exact f.elim
    | cons a k => cases e; exact ⟨rfl,f.2⟩
  refine ⟨?_,fun k m => ?_⟩
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb ne e => ?_) (List.nodup_iff_pairwise_ne.mp nd)
    exact ne (by rw [(whole a ha).1,(whole b hb).1,e])
  · obtain ⟨k',there,rfl⟩ := List.mem_map.mp m
    exact ⟨(whole k' there).2,by rw [← (whole k' there).1]; exact there⟩

theorem room_bounds {pins : List (Option Nat)} : ∀ (ts : List Ty) (i n : Nat) (l : List (List Nat)), room pins ts i = some n →
    l.Nodup → (∀ k ∈ l, keysFit ts k) → (∀ k ∈ l, ∀ k' ∈ l, ∀ j, some (i+j) ∈ pins → k[j]? = k'[j]?) → l.length ≤ n
  | [], _, _, l, known, nd, fit, _ => by
    cases known
    refine length_le (ys := [[]]) nd fun k m => ?_
    have := fit k m
    cases k with
    | nil => exact List.mem_singleton.mpr rfl
    | cons => exact this.elim
  | t :: ts, i, n, l, known, nd, fit, agree => by
    -- the entries with one first key
    have one (h r : Nat) (e : room pins ts (i+1) = some r) (l' : List (List Nat)) (sub : ∀ k ∈ l', k ∈ l)
        (nd' : l'.Nodup) (first : ∀ k ∈ l', k.headD 0 = h) : l'.length ≤ r := by
      obtain ⟨n',each⟩ := tails (h := h) nd' fun k m => ⟨fit k (sub k m),first k m⟩
      rw [← List.length_map (f := List.tail)]
      refine room_bounds ts (i+1) r _ e n' (fun k m => (each k m).1) fun k m k' m' j pin => ?_
      have := agree _ (sub _ (each k m).2) _ (sub _ (each k' m').2) (j+1) (by rwa [← Nat.add_assoc,Nat.add_right_comm])
      simpa using this
    unfold room at known
    split at known
    · next pin =>
      cases l with
      | nil => exact Nat.zero_le _
      | cons k l =>
        refine one (k.headD 0) n known _ (fun _ m => m) nd fun k' m => ?_
        have := agree k' m k List.mem_cons_self 0 (by simpa using pin)
        rw [List.headD_eq_head?_getD,List.headD_eq_head?_getD,List.head?_eq_getElem?,List.head?_eq_getElem?,this]
    · simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at known
      obtain ⟨b,hb,r,hr,rfl⟩ := known
      refine heads b r l (fun k m => ?_) fun h _ =>
        one h r hr _ (fun k m => (List.mem_filter.mp m).1) (nd.filter _) fun k m => by simpa using (List.mem_filter.mp m).2
      have := fit k m
      cases k with
      | nil => exact this.elim
      | cons a k => simpa [Ty.has,hb] using this.1

private theorem long : ∀ (ts : List Ty) (k : List Nat), keysFit ts k → k.length = ts.length
  | [], [], _ => rfl
  | _ :: ts, _ :: k, h => congrArg (· + 1) (long ts k h.2)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- What a tally says about the counter alone. -/
def limit (x : Tally) : Option Limit := (room x.owner x.keys 0).map fun n => ⟨x.counter,x.fields.map Ty.key,x.step * n⟩

theorem Holds.limit {l : Limit} (h : x.Holds s) (known : x.limit = some l) : l.Holds s := by
  unfold Tally.limit at known
  obtain ⟨n,hn,rfl⟩ := Option.map_eq_some_iff.mp known
  intro a fit
  obtain ⟨l,nd,each,le⟩ := h a (keysFit_key fit)
  refine Nat.le_trans le (Nat.mul_le_mul_left _ (room_bounds x.keys 0 n l hn nd (fun k m => (each k m).1) ?_))
  -- entries that count for the same key of the counter agree where they name it
  intro k m k' m' j pin
  rw [Nat.zero_add] at pin
  have names (k) (m : k ∈ l) : x.owner.map (named k (s x.table k)) = a := by
    have := (each k m).2
    unfold hit at this
    split at this
    · next y => exact y.2
    · contradiction
  have same : named k (s x.table k) (some j) = named k' (s x.table k') (some j) :=
    List.map_inj_left.mp ((names k m).trans (names k' m').symm) _ pin
  have := (long _ _ (each k m).1).trans (long _ _ (each k' m').1).symm
  by_cases lt : j < k.length
  · have lt' : j < k'.length := this ▸ lt
    simp only [named,List.getElem?_eq_getElem lt,List.getElem?_eq_getElem lt',Option.getD_some] at same
    rw [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem lt',same]
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

/-! ### Entries that keep a tally -/

theorem Moves.of {counter table : String} {fields keys : List Ty} {owner : List (Option Nat)} {step : Nat}
    {us : List Update} (change : Changes us s t) (xs : List (List Nat)) (nd : xs.Nodup)
    (cover : ∀ u ∈ us, u.table = table → u.keys ∈ xs) (typed : ∀ k ∈ xs, keysFit keys k)
    (h : t counter a + step * (xs.map fun k => if s table k ≠ 0 ∧ owner.map (named k (s table k)) = a then 1 else 0).sum ≤
      s counter a + step * (xs.map fun k => if t table k ≠ 0 ∧ owner.map (named k (t table k)) = a then 1 else 0).sum) :
    Moves ⟨counter,fields,table,keys,owner,step⟩ s t a := ⟨xs,nd,typed,change.still cover,h⟩

theorem still (x : Tally) : Spec.Still x.Step := Step.refl x

/-- `Method.Safe` for a tally. -/
def Safe (p : Core.Spec) (x : Tally) (m : Method) : Prop :=
  ∀ s c args, c.Real → Valid p s → Claimed [] s → accepts m.inputs args = true → (c.value = 0 ∨ m.payable = true) →
    Spec.Safe p [] x.Step s (m.body.run p false c {state := s, env := args}
      (finish p false m.outputs) (finish p false m.outputs []))

def Starts (p : Core.Spec) (x : Tally) (m : Method) : Prop :=
  ∀ c args, c.Real → accepts m.inputs args = true → (c.value = 0 ∨ m.payable = true) →
    Spec.Safe p [] x.Step State.empty (m.body.run p true c {state := State.empty, env := args}
      (finish p true m.outputs) (finish p true m.outputs []))

end Tally
end Spec

/-- The constructor and every entry keep the tally. -/
structure Spec.Counts (p : Spec) (x : Spec.Tally) : Prop where
  starts : ∀ c args, c.Real → Spec.Safe p [] x.Step .empty (p.create c args)
  lasts : ∀ s c i, c.Real → Spec.Valid p s → Spec.Safe p [] x.Step s (p.enter s c i)

/-- These limits hold in every state that a history reaches, because each of them follows from a tally. -/
def Spec.Limited (p : Spec) (ls : List Spec.Limit) : Prop :=
  ls = [] ∨ p.assumes = [] ∧ ∀ l ∈ ls, ∃ x : Spec.Tally, p.Counts x ∧ x.limit = some l

namespace Spec
variable {p : Core.Spec} {x : Tally}

theorem counts (start : x.Starts p p.creation) (each : ∀ m ∈ p.methods, x.Safe p m)
    (pay : ∀ m ∈ p.receive, x.Safe p m) : p.Counts x where
  starts c args real := flow_safe fun fits pays => start c args real fits pays
  lasts s c i real valid := by
    cases i with
    | invalid => trivial
    | plain =>
      unfold Spec.enter; dsimp only
      split
      · next m e => exact flow_safe fun fits pays => pay m e s c [] real valid claimed_nil fits pays
      · trivial
    | method sig args =>
      unfold Spec.enter; dsimp only
      split
      · next m e =>
        exact flow_safe fun fits pays => each m (List.mem_of_find?_eq_some e) s c args real valid claimed_nil fits pays
      · trivial

/-! ### What may be counted

These are only proposals. Each has to be proved. -/

/-- Counters whose raising entries all write a table with room for finitely many keys. -/
def tallies (p : Core.Spec) : List Tally :=
  -- the answers of a contract about which something is assumed need a history of their own
  if !p.assumes.isEmpty then [] else
  p.counters.flatMap fun (counter,step) =>
  -- a declared limit needs no tally
  (p.tables.filter fun c => c.name == counter && c.value.bound.isNone).flatMap fun c =>
  let raising := p.entries.filter fun m => (m.body.raise counter).getD 0 != 0
  (p.tables.filter fun t => t.name != counter && raising.all fun m => m.body.writes.any (·.1 == t.name)).flatMap fun t =>
  let owners := c.keys.foldl (init := [[]]) fun rows ty => rows.flatMap fun row =>
    ((t.keys.zipIdx.filter (·.1 == ty)).map fun (_,i) => row ++ [some i]) ++
      if t.value == ty then [row ++ [none]] else []
  (owners.map fun owner => ⟨counter,c.keys,t.name,t.keys,owner,step⟩).filter fun x : Tally =>
    -- otherwise the limit says nothing about a machine word
    x.limit.any (·.most + step < 2^256)

end Spec
end Hence.Core
