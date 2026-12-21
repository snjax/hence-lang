import Hence.IR.Auto.Retention
import Hence.IR.Auto.Footprint

/-! A finite migration of an Auto layout between transactions. Each write is
    interpreted against the same pre-migration snapshot. These definitions do
    not run an EVM migration or authorize a change of implementation. -/
namespace Hence.IR.Auto
open EVM DSL

namespace Migration

inductive Encoding where
  | word (name : String)
  | packed (lo hi : String) (bits bias : Nat)
  | low (name : String)
  | high (name : String)
  | clear
  deriving DecidableEq, Repr

def Encoding.eval (st : DSL.State) : Encoding → Nat
  | .word x => st (.scalar x)
  | .packed x y bits bias => st (.scalar x) + (st (.scalar y) - bias) * 2^bits
  | .low x => st (.scalar x) % modulus
  | .high x => st (.scalar x) / modulus
  | .clear => 0

/-- Prove the encoding is lossless before using truncated subtraction or
    splitting a value between limbs. No out-of-range result wraps. -/
def Encoding.Safe (st : DSL.State) (f : Encoding) : Prop :=
  f.eval st < modulus ∧ match f with
  | .packed x y bits bias => 0 < bits ∧ bits < 256 ∧ st (.scalar x) < 2^bits ∧ bias ≤ st (.scalar y)
  | .low x | .high x => st (.scalar x) < modulus * modulus
  | _ => True

abbrev Plan := List (Nat × Encoding)

def apply (p : Plan) (l : Layout) (s : Storage.State) : Storage.State :=
  {s with current := fun k => match p.lookup k with
    | some f => Encoding.eval (state l s) f
    | none => s.current k}

variable {l l' : Layout} {s : Storage.State} {p : Plan} {k : Nat}

/-- The migration cannot duplicate a target, overwrite a bank, touch private
    slots or leave stale data at a retired location. -/
def Checked (p : Plan) (l l' : Layout) : Prop :=
  (p.map Prod.fst).Nodup ∧ (occupied l).Nodup ∧ (occupied l').Nodup ∧
  (∀ w ∈ p, w.1 < modulus ∧ (w.1 ∈ occupied l ∨ w.1 ∈ occupied l') ∧
    (∀ b ∈ banks l', w.1 < b.2 ∨ b.2 + 2^160 ≤ w.1)) ∧
  (∀ k ∈ occupied l, k ∈ occupied l' ∨ p.lookup k = some .clear) ∧
  (∀ b ∈ banks l, b ∈ banks l')

theorem unchanged (outside : k ∉ p.map Prod.fst) : (apply p l s).current k = s.current k := by
  have none : p.lookup k = none := List.lookup_eq_none_iff.mpr fun w hw =>
    bne_iff_ne.mpr fun eq => outside (List.mem_map.mpr ⟨w,hw,eq.symm⟩)
  simp [apply,none]

theorem valid (before : s.Valid)
    (fits : ∀ w ∈ p, Encoding.Safe (state l s) w.2) : (apply p l s).Valid := by
  intro key bound
  simp only [apply]
  split
  next f h =>
    obtain ⟨a,b,rfl,_⟩ := List.lookup_eq_some_iff.mp h
    exact (fits (key,f) (by simp)).1
  next => exact before key bound

theorem vacant (checked : Checked p l l') (before : Vacant l s) :
    Vacant l' (apply p l s) := by
  obtain ⟨_,_,_,allowed,removed,kept⟩ := checked
  intro k free
  have outside : k ∉ occupied l' := fun hk => free (.inl hk)
  by_cases old : k ∈ occupied l
  · simp [apply,(removed _ old).resolve_left outside,Encoding.eval]
  have miss : k ∉ p.map Prod.fst := by
    intro h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    exact outside ((allowed _ hw).2.1.resolve_left old)
  rw [unchanged miss]
  apply before
  rintro (h | ⟨b,hb,within⟩)
  · exact old h
  · exact free (.inr ⟨b,kept b hb,within⟩)

theorem bank (checked : Checked p l l') (name : String) (owner : Nat) :
    state l' (apply p l s) (.field name owner) = state l' s (.field name owner) := by
  simp only [state]
  split
  next base h =>
    split
    next bound =>
      apply unchanged
      intro mem
      obtain ⟨w,hw,eq⟩ := List.mem_map.mp mem
      have hb : (name,base) ∈ banks l' := by
        obtain ⟨x,y,eq',_⟩ := List.lookup_eq_some_iff.mp h
        rw [eq']; simp
      have := (checked.2.2.2.1 w hw).2.2 _ hb
      simp only at this
      omega
    next => rfl
  next => rfl

end Migration

def RetainedAcross (d : Contract) (l : Layout) (d' : Contract) (l' : Layout)
    (s t : Storage.State) : Prop :=
  (∀ k ∈ d'.scalars ++ d'.addresses, state l' t (.scalar k) =
     if k ∈ d.scalars ++ d.addresses then state l s (.scalar k) else 0) ∧
  ∀ k ∈ d'.fields, ∀ owner, state l' t (.field k owner) =
     if k ∈ d.fields then state l s (.field k owner) else 0

namespace Migration

def scalarNames (l : Layout) := l.filterMap fun (x,v) =>
  match v with
  | .bank _ => none
  | _ => some x

def Declared (d : Contract) (l : Layout) : Prop :=
  (∀ k ∈ scalarNames l, k ∈ d.scalars ++ d.addresses) ∧
  (∀ p ∈ banks l, p.1 ∈ d.fields)

private theorem scalarZero {d l s x} (names : Declared d l) (outside : x ∉ d.scalars ++ d.addresses) :
    state l s (.scalar x) = 0 := by
  simp only [state]
  cases h : l.lookup x with
  | none => rfl
  | some v =>
    obtain ⟨a,b,rfl,_⟩ := List.lookup_eq_some_iff.mp h
    cases v <;> first | rfl | exact False.elim (outside (names.1 x (by simp [scalarNames])))

private theorem fieldZero {d l s x} (names : Declared d l) (outside : x ∉ d.fields) (owner : Nat) :
    state l s (.field x owner) = 0 := by
  have h : (banks l).lookup x = none := List.lookup_eq_none_iff.mpr fun w hw =>
    bne_iff_ne.mpr fun eq => outside (eq.symm ▸ names.2 _ hw)
  simp [state,h]

/-- Lift finite scalar checks and owner-parametric bank checks to equality
    for every logical lookup. Reuse this equality for nonlinear invariants. -/
theorem equal {d d' l l' s t}
    (a : Declared d l) (b : Declared d' l')
    (scalars : ∀ k ∈ d.scalars ++ d.addresses, k ∈ d'.scalars ++ d'.addresses)
    (fields : ∀ k ∈ d.fields, k ∈ d'.fields)
    (kept : RetainedAcross d l d' l' s t) : state l' t = state l s := by
  funext key
  cases key with
  | relation => rfl
  | scalar x =>
    by_cases new : x ∈ d'.scalars ++ d'.addresses
    · rw [kept.1 x new]
      split
      · rfl
      next h => exact (scalarZero a h).symm
    · rw [scalarZero b new, scalarZero a (fun old => new (scalars x old))]
  | field x owner =>
    by_cases new : x ∈ d'.fields
    · rw [kept.2 x new owner]
      split
      · rfl
      next h => exact (fieldZero a h owner).symm
    · rw [fieldZero b new, fieldZero a (fun old => new (fields x old))]

end Migration

/-- Every admissible snapshot, including every reachable one. -/
def Migrates (p : Migration.Plan) (d : Contract) (l : Layout) (d' : Contract) (l' : Layout) : Prop :=
  Migration.Checked p l l' ∧
  ((∀ k ∈ d.scalars, k ∈ d'.scalars) ∧ (∀ k ∈ d.addresses, k ∈ d'.addresses) ∧
    (∀ k ∈ d.fields, k ∈ d'.fields) ∧ d.relations = [] ∧ d'.relations = [] ∧
    BankLayout d l ∧ BankLayout d' l') ∧
  ∀ s, Ready d l s →
    (∀ w ∈ p, Migration.Encoding.Safe (state l s) w.2) ∧
    Ready d' l' (Migration.apply p l s) ∧ RetainedAcross d l d' l' s (Migration.apply p l s)

/-- Apply the proved transform after any prior transaction history. The
    replacement constructor is never applied to the transformed storage. -/
theorem Migrates.transactions {d d' l l' p s t u raw raw' init rt init' rt' param param'}
    {sender addr value gas access c paid data} (h : Migrates p d l d' l')
    (a : StorageMap d l) (b : StorageMap d' l')
    (before : Version raw d l init rt param) (after : Version raw' d' l' init' rt' param')
    (caller : sender < 2^160) (suffix : param = false → data = [])
    (created : Deployment.run (init ++ data) sender addr value gas access = .created c s paid)
    (earlier : Transactions c s t) (later : Transactions rt' (Migration.apply p l t) u) :
    Ready d' l' (Migration.apply p l t) ∧ RetainedAcross d l d' l' t (Migration.apply p l t) ∧
    Ready d' l' u := by
  obtain ⟨rfl,start⟩ := before.fresh caller suffix created
  obtain ⟨_,ok,retained⟩ := h.2.2 t (before.runtime.transactions a.stable start earlier)
  exact ⟨ok,retained,after.runtime.transactions b.stable ok later⟩

/-- The request pins the plan, optional retention policies, both approved
    sources, both creation images and both runtimes. -/
def MigratedVersion (fromLayout toLayout : Layout) (p : Migration.Plan) (abi behavior first second : Bool)
    (a : List Nat) (ca ra : Bytes) (b : List Nat) (cb rb : Bytes) : Prop :=
  ∃ left right,
    Version a left fromLayout ca ra first ∧ Version b right toLayout cb rb second ∧
    StorageMap left fromLayout ∧ StorageMap right toLayout ∧
    Migrates p left fromLayout right toLayout ∧
    (abi = true → Retention.KeepsABI ⟨left,[]⟩ ⟨right,[]⟩) ∧
    (behavior = true → Retention.KeepsBehavior left right)

end Hence.IR.Auto
