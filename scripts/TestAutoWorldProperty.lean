import FormalEVM.IR.Auto.WorldProperty

namespace TestAutoWorldProperty
open FormalEVM IR.Auto World.Execution DSL.Property

variable {d : DSL.Contract} {l : Layout} {c init : EVM.Bytes}
    {raw query : List Nat} {measure : DSL.Expr} {ord : DSL.Property.Order}
    {j : State} {f g : World.Frame}

-- Same statement and witness as an automatically generated package.
example {xs} (cert : Verified raw d l xs init c) (claim : Claim raw query ord)
    (parsed : (parse raw query).toOption = some measure) :
    WorldProperty d l c measure ord :=
  cert.worldHistories claim parsed

-- No implicit invocation of the anchor, even when it has a nonempty payload.
example (proof : WorldProperty d l c measure ord) (start : WorldReady d l c j f) :
    series [] j = some ([],j) ∧
    Ordered measure (WorldProperty.read l f j) (WorldProperty.read l f j) ord := by
  obtain ⟨_,_,empty,_,holds,_⟩ := proof [] start (by simp)
  simp [series] at empty
  rcases empty with ⟨rfl,rfl⟩
  exact ⟨rfl,holds⟩

-- A single frame really is run. Specializing to a frame supplied by a caller
-- recovers the comparison on that exact receipt, with no existential stand-in.
example (proof : WorldProperty d l c measure ord) (start : WorldReady d l c j f)
    (o : Outcome) (actual : run j f = some o) :
    Ordered measure (WorldProperty.read l f j) (WorldProperty.read l f o.pending) ord ∧
    IR.Auto.Explains d l j f o := by
  obtain ⟨os,last,one,_,holds,path⟩ := proof [⟨f,none⟩] start (by
    simp [WorldProperty.Follows])
  simp [series,Invocation.enter,actual] at one
  rcases one with ⟨rfl,rfl⟩
  cases path with
  | cons _ _ _ step _ => exact ⟨holds,step.2.1⟩

-- A changed sender, gas budget, static flag, calldata and attached value
-- remain admissible. Both frame addresses are checked independently.
example (proof : WorldProperty d l c measure ord) (start : WorldReady d l c j f)
    (owner : g.owner = f.owner) (codeAt : g.codeAt = f.codeAt) :
    ∃ a b last, series [⟨g,none⟩,⟨f,none⟩] j = some ([a,b],last) ∧
      WorldReady d l c last f ∧
      Ordered measure (WorldProperty.read l f j) (WorldProperty.read l f last) ord := by
  obtain ⟨os,last,exec,ready,holds,path⟩ :=
    proof [⟨g,none⟩,⟨f,none⟩] start (by
      intro i hi
      simp at hi
      rcases hi with rfl|rfl <;> simp [WorldProperty.Follows,owner,codeAt])
  cases path with
  | cons _ _ _ _ tail =>
    cases tail with
    | cons _ _ _ _ done =>
      cases done
      exact ⟨_,_,_,exec,ready,holds⟩

example (bad : g.owner ≠ f.owner) :
    ¬ (∀ i ∈ ([⟨g,none⟩,⟨f,none⟩] : List Invocation), WorldProperty.Follows l f i) :=
  fun allowed => bad (allowed ⟨g,none⟩ (by simp)).1

example (bad : g.codeAt ≠ f.codeAt) :
    ¬ (∀ i ∈ ([⟨f,none⟩,⟨g,none⟩] : List Invocation), WorldProperty.Follows l f i) :=
  fun allowed => bad (allowed ⟨g,none⟩ (by simp)).2.1

example (op : Opening) (ok : Durable l) :
    WorldProperty.Follows l f ⟨f,some op⟩ := ⟨rfl,rfl,fun _ => ok⟩

-- A computed field that reads refunds can change under a reset. Such a
-- layout can only be reused directly within the existing transaction.
private def fragile : Layout := [("fee",.derived (fun s => s.refund.toNat))]

example : WorldProperty.Follows fragile f ⟨f,none⟩ := by
  simp [WorldProperty.Follows]

example (op : Opening) : ¬WorldProperty.Follows fragile f ⟨f,some op⟩ := by
  intro yes
  have bad := (show Durable fragile from yes.2.2 rfl).1 {} {refund := 1} rfl
  contradiction

#print axioms FormalEVM.IR.Auto.Verified.worldHistories
end TestAutoWorldProperty
