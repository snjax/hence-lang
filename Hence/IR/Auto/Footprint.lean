import Hence.IR.Auto.World
import Hence.IR.Auto.Transactions

namespace Hence.IR.Auto
open EVM World.Execution

/-- Every bit of a writable word must have a DSL owner, including the
    complement of a packed low field. An arbitrary derived expression is
    not evidence for ownership. The equations hold for *all* words. -/
inductive Represents (d : DSL.Contract) (l : Layout) (k : Nat) : List DSL.Key → Prop
  | direct (x : String) (decl : x ∈ d.scalars ++ d.addresses)
      (read : ∀ s : Storage.State, state l s (.scalar x) = s.current k) :
      Represents d l k [.scalar x]
  /-- Each word is recoverable independently from the one logical value. -/
  | limb (x : String) (decode : Nat → Nat) (decl : x ∈ d.scalars)
      (read : ∀ s : Storage.State, s.Valid → decode (state l s (.scalar x)) = s.current k) :
      Represents d l k [.scalar x]
  | account (x : String) (a : Nat) (decl : x ∈ d.fields) (bound : a < 2^160)
      (read : ∀ s : Storage.State, state l s (.field x a) = s.current k) :
      Represents d l k [.field x a]
  | packed (x y : String) (bits bias : Nat) (width : 0 < bits ∧ bits < 256)
      (names : x ≠ y ∧ x ∈ d.scalars ++ d.addresses ∧ y ∈ d.scalars ++ d.addresses)
      (lo : ∀ s : Storage.State, state l s (.scalar x) = s.current k % 2^bits)
      (hi : ∀ s : Storage.State, state l s (.scalar y) = s.current k / 2^bits + bias) :
      Represents d l k [.scalar x, .scalar y]

structure StorageMap (d : DSL.Contract) (l : Layout) : Prop where
  lookup : ∀ m ∈ d.methods, d.method m.name = some m
  stable : Durable l
  slots : ∀ k ∈ occupied l, ∃ keys, Represents d l k keys
  fields : ∀ p ∈ banks l, p.1 ∈ d.fields ∧ (banks l).lookup p.1 = some p.2

variable {d : DSL.Contract} {l : Layout} {c : Bytes} {j : State} {f : World.Frame}
  {k : Nat} {s t : Storage.State} {writes : List DSL.Update}

theorem StorageMap.covers (plan : StorageMap d l) (h : Allocated l k) :
    ∃ keys, Represents d l k keys := by
  rcases h with slot | ⟨⟨x,base⟩,mem,lb,ub⟩
  · exact plan.slots k slot
  obtain ⟨decl,lookup⟩ := plan.fields _ mem
  change base ≤ k at lb
  change k < base + 2^160 at ub
  have bound : k - base < 2^160 := by omega
  refine ⟨_, .account x (k - base) decl bound ?_⟩
  intro u
  change (banks l).lookup x = some base at lookup
  simp [state,lookup,bound,Nat.add_sub_of_le lb]

/-- Frame condition on both the logical keys and their physical backing.
    Quantifying over *every* representation also exposes the two lane
    equations in the case where only one of the packed keys is in scope. -/
structure Unchanged (d : DSL.Contract) (l : Layout) (s t : Storage.State)
    (writes : List DSL.Update) : Prop where
  logical : ∀ key, (∀ u ∈ writes, u.target ≠ key) → state l t key = state l s key
  physical : ∀ k, t.current k = s.current k ∨
    (∃ keys, Represents d l k keys) ∧
    ∀ keys, Represents d l k keys → ∃ u ∈ writes, u.target ∈ keys
  low : ∀ k bits x, (∀ a : Storage.State, state l a (.scalar x) = a.current k % 2^bits) →
    (∀ u ∈ writes, u.target ≠ .scalar x) → t.current k % 2^bits = s.current k % 2^bits
  high : ∀ k bits bias y, (∀ a : Storage.State, state l a (.scalar y) = a.current k / 2^bits + bias) →
    (∀ u ∈ writes, u.target ≠ .scalar y) → t.current k / 2^bits = s.current k / 2^bits

theorem StorageMap.frame (plan : StorageMap d l) (vs : s.Valid) (vt : t.Valid)
    (keep : Preserves l s t)
    (eq : DSL.Equations writes (state l s) (state l t)) : Unchanged d l s t writes := by
  have low : ∀ k bits x, (∀ a : Storage.State, state l a (.scalar x) = a.current k % 2^bits) →
      (∀ u ∈ writes, u.target ≠ .scalar x) → t.current k % 2^bits = s.current k % 2^bits :=
    fun _ _ _ read h => (read t).symm.trans ((eq.frame h).trans (read s))
  have high : ∀ k bits bias y, (∀ a : Storage.State, state l a (.scalar y) = a.current k / 2^bits + bias) →
      (∀ u ∈ writes, u.target ≠ .scalar y) → t.current k / 2^bits = s.current k / 2^bits :=
    fun _ _ _ _ read h => Nat.add_right_cancel ((read t).symm.trans ((eq.frame h).trans (read s)))
  refine ⟨fun _ h => eq.frame h, ?_, low, high⟩
  intro i
  by_cases same : t.current i = s.current i
  · exact .inl same
  refine .inr ⟨plan.covers (Classical.byContradiction fun outside => same (keep i outside)), ?_⟩
  intro keys view
  apply Classical.byContradiction
  intro missing
  have untouched : ∀ key ∈ keys, ∀ u ∈ writes, u.target ≠ key :=
    fun _ mem u hu e => missing ⟨u,hu,e.symm ▸ mem⟩
  apply same
  cases view with
  | direct _ _ read | account _ _ _ _ read =>
    exact (read t).symm.trans ((eq.frame (untouched _ (List.Mem.head _))).trans (read s))
  | limb _ decode _ read =>
    rw [← read t vt, ← read s vs, eq.frame (untouched _ (List.Mem.head _))]
  | packed x y bits bias _ _ lo hi =>
    have hl := low i bits x lo (untouched _ (by simp))
    have hh := high i bits bias y hi (untouched _ (by simp))
    apply (Nat.mod_add_div (t.current i) (2^bits)).symm.trans
    rw [hl, hh, Nat.mod_add_div]

/-- No caller-supplied write set. Recover it from the selected method's
    execution on the initial journal, including its dynamic owner keys. -/
def Footprint (d : DSL.Contract) (l : Layout) (j : State) (f : World.Frame) (o : Outcome) : Prop :=
  let s := project j f.owner
  let t := project o.pending f.owner
  let i := World.Pure.input f
  (o.exit.success = false → o.pending = j) ∧
  (o.exit.success = true → ∃ m ∈ d.methods, StaticABI.Decodes m i ∧
    ∃ p, m.execute (context l s (World.Execution.context j f) m i) [] = some p ∧
      Unchanged d l s t p.updates)

theorem Runtime.footprint (cert : Runtime d l c) (plan : StorageMap d l)
    (h : WorldReady d l c j f) {o : Outcome} (exec : run j f = some o)
    (post : WorldPost d l c j f o) : Footprint d l j f o := by
  refine ⟨post.rollback, ?_⟩
  intro success
  obtain ⟨m,mem,hit,n,trace,adm,_⟩ := cert.success h o exec success
  obtain ⟨_,_,_,ha⟩ := adm
  rw [plan.lookup m mem] at ha
  obtain ⟨p,applied,result,real⟩ := ha
  have status : p.result = .success n := (congrArg DSL.Outcome.result result).symm
  unfold DSL.Plan.realizes at real
  rw [status] at real
  exact ⟨m,mem,hit,p,applied,plan.frame h.good.1 post.ready.good.1 post.preserved real.1⟩

end Hence.IR.Auto
