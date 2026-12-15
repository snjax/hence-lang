import FormalEVM.IR.Auto.Property
import FormalEVM.IR.Auto.Transactions
import FormalEVM.IR.Auto.World
import FormalEVM.World.Series

/-! Transport scalar source properties to the receipts of actual World runs.
    Each call is an entered frame. A new transaction may reset the journal
    when the layout decodes state from persistent storage alone. -/
namespace FormalEVM.IR.Auto
open EVM World.Execution DSL.Property

variable {d : DSL.Contract} {l : Layout} {c : Bytes} {j : State} {f : World.Frame}
    {o : Outcome} {raw query : List Nat} {measure : DSL.Expr} {ord : DSL.Property.Order}

namespace WorldProperty

/-- The anchor supplies the active storage and code addresses. It is never
    executed implicitly. The restriction applies to the first call too. -/
def Follows (l : Layout) (f : World.Frame) (i : Invocation) : Prop :=
  i.frame.owner = f.owner ∧ i.frame.codeAt = f.codeAt ∧
  (i.opening.isSome = true → Durable l)

def read (l : Layout) (f : World.Frame) (j : State) : DSL.State :=
  state l (project j f.owner)

def Linked (d : DSL.Contract) (l : Layout) (c : Bytes) (f : World.Frame)
    (j : State) (a : DSL.State) : Prop :=
  WorldReady d l c j f ∧ a = read l f j

/-- Attach the comparison to the very receipt explained by the certificate,
    including unknown selectors, explicit reverts and exceptional halts. -/
def Measured (d : DSL.Contract) (l : Layout) (c : Bytes)
    (measure : DSL.Expr) (ord : DSL.Property.Order)
    (j : State) (a : DSL.State) (f : World.Frame) (o : Outcome) (b : DSL.State) : Prop :=
  WorldPost d l c j f o ∧ Auto.Explains d l j f o ∧ Ordered measure a b ord

theorem Follows.enter {i : Invocation} (same : Follows l f i) (h : WorldReady d l c j f) :
    Linked d l c f (i.enter j) (read l f j) := by
  unfold Invocation.enter
  cases opening : i.opening with
  | none => exact ⟨h,rfl⟩
  | some op =>
    have eq : read l f j = read l f (op.enter j) :=
      (same.2.2 (by simp [opening])).same rfl
    refine ⟨⟨h.ordinary,h.installed,h.good.1,h.good.1,?_⟩,eq⟩
    change d.invariant (read l f (op.enter j))
    rw [← eq]
    exact h.good.2

end WorldProperty

/-- A failed execution stutters in the model while retaining its receipt
    in the World trace. A successful execution extends the source history. -/
theorem Runtime.worldStepHistory (cert : Runtime d l c) (h : WorldReady d l c j f)
    (exec : run j f = some o) (post : WorldPost d l c j f o) :
    DSL.Property.History d (WorldProperty.read l f j) (WorldProperty.read l f o.pending) := by
  cases ok : o.exit.success with
  | false => rw [post.rollback ok]; exact .nil
  | true =>
    obtain ⟨_,_,_,_,_,adm,_⟩ := cert.success h o exec ok
    exact .next .nil adm

/-- Every finite series of calls has actual receipts, preserves readiness,
    and satisfies the requested comparison both end to end and at each step. -/
def WorldProperty (d : DSL.Contract) (l : Layout) (c : Bytes)
    (measure : DSL.Expr) (ord : DSL.Property.Order) : Prop :=
  ∀ {j : State} {f : World.Frame} (calls : List Invocation), WorldReady d l c j f →
    (∀ i ∈ calls, WorldProperty.Follows l f i) →
    ∃ receipts final, series calls j = some (receipts,final) ∧
      WorldReady d l c final f ∧
      Ordered measure (WorldProperty.read l f j) (WorldProperty.read l f final) ord ∧
      World.Execution.Explains (WorldProperty.Linked d l c f)
        (WorldProperty.Measured d l c measure ord)
        calls j (WorldProperty.read l f j) receipts final (WorldProperty.read l f final)

theorem Runtime.worldHistories (cert : Runtime d l c)
    (total : ∀ s, Ordered measure s s ord) (steps : Monotone d measure ord) :
    WorldProperty d l c measure ord := by
  have orderedHistory {a b} (path : DSL.Property.History d a b) : Ordered measure a b ord := by
    induction path with
    | nil => exact total _
    | next _ step ih => exact ih.trans (steps _ _ _ _ _ step)
  intro j f calls ready follows
  induction calls generalizing j with
  | nil =>
    exact ⟨[],j,rfl,ready,total _,.nil ⟨ready,rfl⟩⟩
  | cons i rest ih =>
    have same := follows i (by simp)
    have entry := same.enter ready
    have start := entry.1.reframe same.1 same.2.1
    obtain ⟨a,exec,post⟩ := cert.receipt start
    have next := post.ready.reframe same.1.symm same.2.1.symm
    have step := orderedHistory (cert.worldStepHistory start exec post)
    have ordered : Ordered measure (WorldProperty.read l f j)
        (WorldProperty.read l f a.pending) ord := by
      rw [entry.2]
      simpa only [WorldProperty.read,same.1] using step
    obtain ⟨receipts,final,tail,done,history,path⟩ :=
      ih next (fun call mem => follows call (by simp [mem]))
    refine ⟨a :: receipts,final,?_,done,ordered.trans history,
      .cons ⟨ready,rfl⟩ entry exec ⟨post,cert.explains start exec,ordered⟩ path⟩
    simp [series,exec,tail]

theorem Verified.worldHistories {xs init} (v : Verified raw d l xs init c)
    (claim : Claim raw query ord) (parsed : (parse raw query).toOption = some measure) :
    WorldProperty d l c measure ord := by
  obtain ⟨total,steps⟩ := v.propertyFacts claim parsed
  exact v.runtime.worldHistories total steps

end FormalEVM.IR.Auto
