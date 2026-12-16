import FormalEVM.IR.Auto.Property

namespace FormalEVM.IR.Auto
open EVM Proof.Inventory.Boot

/-- Unallocated words remain available for subsequent implementations.
The address is fresh. Proxy bookkeeping slots need a disjoint projection. -/
def Vacant (l : Layout) (s : Storage.State) := ∀ k, ¬ Allocated l k → s.current k = 0
def Ready (d : DSL.Contract) (l : Layout) (s : Storage.State) := Good d l s ∧ Vacant l s

variable {d d' : DSL.Contract} {l l' : Layout} {s t : Storage.State} {raw : List Nat}
  {init rt : Bytes} {xs : Genesis}

theorem Verified.fresh (v : Verified raw d l xs init rt) {sender addr value gas access c paid}
    (caller : sender < 2^160)
    (h : Deployment.run init sender addr value gas access = .created c s paid) :
    c = rt ∧ Ready d l s := by
  obtain ⟨_,eq,_,good,_⟩ := v.installed caller h
  refine ⟨eq,good,?_⟩
  rw [v.creation] at h
  dsimp only [Genesis.receipt,Deployment.install,Deployment.reject] at h
  split at h
  · split at h
    · contradiction
    split at h
    · contradiction
    cases h
    intro key outside
    refine Genesis.untouched (fun x hx h => outside (.inl (h.symm ▸ v.inBounds x hx))) ?_
    intro x hx eq
    obtain ⟨inside,fit⟩ := v.fields x hx
    obtain ⟨p,member,base⟩ := List.mem_map.mp inside
    rw [Genesis.Endow.address caller fit,←base] at eq
    exact outside (.inr ⟨p,member,by omega⟩)
  · split at h <;> first | contradiction | split at h <;> contradiction

/-- Every call, including failed dispatch and out of gas, preserves the
physical reserve. This is stronger than a fact about decoded field values. -/
theorem Runtime.ready (v : Runtime d l rt) (i : Input) {e : Storage.Env} (gas : Nat)
    (valid : e.Valid) (ok : Ready d l s) : Ready d l (Storage.run rt i e gas s).2 := by
  rcases v i e s valid ok.1 with bad | ⟨m,_,_,_,r,u,_,_,_,good,run,frame,_⟩
  · rcases outcomes bad.2 gas with h|h <;> rw [h] <;> exact ok
  · rcases settled run gas with h|h
    · rw [h]; exact ok
    · rw [h]
      exact ⟨good,fun k free => (frame k free).trans (ok.2 k free)⟩

/-- Each address field owns a distinct interval of EVM words, disjoint from
    all scalar slots. A layout cannot silently omit a declared field. -/
def BankLayout (d : DSL.Contract) (l : Layout) : Prop :=
  (banks l).map Prod.fst = d.fields ∧ d.fields.Nodup ∧
  ∀ p ∈ banks l, p.2 + 2^160 ≤ 2^256 ∧
    (∀ k ∈ occupied l, k < p.2 ∨ p.2 + 2^160 ≤ k) ∧
    ∀ q ∈ banks l, p = q ∨ p.2 + 2^160 ≤ q.2 ∨ q.2 + 2^160 ≤ p.2

theorem Allocated.extend {k : Nat}
    (slots : ∀ k ∈ occupied l, k ∈ occupied l')
    (fields : ∀ p ∈ banks l, p ∈ banks l') (h : Allocated l k) : Allocated l' k := by
  rcases h with a | ⟨p,hp,b⟩
  · exact .inl (slots k a)
  · exact .inr ⟨p,fields p hp,b⟩

/-- Reduce initialization of a whole address range to two finite layout checks.
    The arithmetic proof is independent of the concrete 256-bit offsets. -/
theorem Vacant.fieldZero {owner base : Nat} (free : Vacant l s) (bound : owner < 2^160)
    (slots : ∀ k ∈ occupied l, k < base ∨ base + 2^160 ≤ k)
    (fields : ∀ p ∈ banks l, p.2 + 2^160 ≤ base ∨ base + 2^160 ≤ p.2) :
    s.current (base + owner) = 0 := by
  apply free
  rintro (h | ⟨p,hp,lower,upper⟩)
  · have := slots _ h
    omega
  · have := fields p hp
    omega

/-- Quantification includes every owner, even one absent from all previous calls. -/
def Retained (d : DSL.Contract) (l : Layout) (d' : DSL.Contract) (l' : Layout)
    (s : Storage.State) : Prop :=
  (∀ k ∈ d'.scalars ++ d'.addresses, state l' s (.scalar k) =
    if k ∈ d.scalars ++ d.addresses then state l s (.scalar k) else 0) ∧
  ∀ k ∈ d'.fields, ∀ owner, state l' s (.field k owner) =
    if k ∈ d.fields then state l s (.field k owner) else 0

/-- Identity on concrete storage. Existing names retain their meaning,
new fields read as zero and no old field may disappear or change its type. -/
def Compatible (d : DSL.Contract) (l : Layout) (d' : DSL.Contract) (l' : Layout) :=
  ((∀ k ∈ d.scalars, k ∈ d'.scalars) ∧ (∀ k ∈ d.addresses, k ∈ d'.addresses) ∧
    (∀ k ∈ d.fields, k ∈ d'.fields) ∧ d.relations = [] ∧ d'.relations = [] ∧
    BankLayout d l ∧ BankLayout d' l' ∧ (∀ p ∈ banks l, p ∈ banks l')) ∧
  ∀ s, Ready d l s → Ready d' l' s ∧ Retained d l d' l' s

/-- Actual storage is threaded through an arbitrary number of calls. The
execution environment supplies the per-transaction original slot values. -/
inductive History (code : Bytes) (start : Storage.State) : Storage.State → Prop where
  | nil : History code start start
  | next {prev : Storage.State} (i : Input) (e : Storage.Env) (gas : Nat) :
      History code start prev → e.Valid → History code start (Storage.run code i e gas prev).2

theorem Runtime.history (v : Runtime d l rt) (ok : Ready d l s)
    (steps : History rt s t) : Ready d l t := by
  induction steps with
  | nil => exact ok
  | next i e gas _ valid ih => exact v.ready i gas valid ih

/-- Replacing code while keeping every physical word, between any two calls.
This judgment does not grant authority to replace code at an address. -/
theorem Compatible.migrate {raw' xs' init' rt' sender addr value gas access c paid u}
    (upgrade : Compatible d l d' l')
    (before : Verified raw d l xs init rt) (after : Verified raw' d' l' xs' init' rt')
    (caller : sender < 2^160)
    (created : Deployment.run init sender addr value gas access = .created c s paid)
    (earlier : History c s t) (later : History rt' t u) :
    Ready d' l' t ∧ Retained d l d' l' t ∧ Ready d' l' u := by
  obtain ⟨rfl,start⟩ := before.fresh caller created
  obtain ⟨a,b⟩ := upgrade.2 t (before.runtime.history start earlier)
  exact ⟨a,b,after.runtime.history a later⟩

/-- A certificate binds both specifications to both literal code images.
Only storage compatibility is asserted. An upgrade may change the API. -/
def Replacement (a : List Nat) (createA rtA : Bytes)
    (b : List Nat) (createB rtB : Bytes) : Prop :=
  ∃ left fromLayout fromInit right toLayout toInit,
    Verified a left fromLayout fromInit createA rtA ∧
    Verified b right toLayout toInit createB rtB ∧
    Compatible left fromLayout right toLayout

end FormalEVM.IR.Auto
