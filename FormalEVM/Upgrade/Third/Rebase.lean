import FormalEVM.Upgrade.Third.History

namespace FormalEVM.Upgrade.Third
open World World.Calls World.Execution World.Examples.Quota
open Proxy (Addresses committed stored)
set_option maxRecDepth 5000

/-- Storage relation for the new schema, stated independently of the old
    logical model. No grants or counters are fetched during the migration. -/
structure ReportRep (st : EVM.Storage.State) (t : DSL.State) : Prop where
  valid : st.Valid
  invariant : reporting.invariant t
  route : st.current 0 = 2
  marked : st.current 1 = 2^160 + t admin
  spent : ∀ a : Address, t (reported a.val) = st.current (slot (.spent a)).val * 1000
  grant : ∀ a : Address, t (remaining a.val) * 1000 + t (reported a.val) =
    st.current (slot (.ceiling a)).val * 1000

variable {d : Addresses} {j : State} {f : Frame} {creator addr : Address} {s t : DSL.State}
  {a : Outcome} {b : Bool} {st : EVM.Storage.State}

/-- All fields visible in the V3 schema are uniquely determined by storage. -/
theorem ReportRep.agree (x : ReportRep st s) (y : ReportRep st t) (u : Address) :
    s admin = t admin ∧ s (remaining u.val) = t (remaining u.val) ∧
      s (reported u.val) = t (reported u.val) := by
  have adm := x.marked.symm.trans y.marked
  have used := (x.spent u).trans (y.spent u).symm
  have grants := (x.grant u).trans (y.grant u).symm
  omega

theorem reportRep (valid : Valid creator s true) (rep : Represents st (encode true s)) :
    ReportRep st (remap s) := by
  have inv := (history valid.reach).1
  refine ⟨rep.valid,migratedInvariant inv,(rep.atCell .tag).trans (valid.active rfl),
    rep.atCell .administrator,?_,?_⟩
  · intro u
    exact ((amounts s u.val).2).trans (congrArg (· * 1000)
      ((rep.atCell (.spent u)).trans (encode_used true s u.val)).symm)
  · intro u
    exact (entitlement inv u.isLt).trans (congrArg (· * 1000)
      ((rep.atCell (.ceiling u)).trans (encode_limit true s u.val)).symm)

theorem remapVersion (s : DSL.State) :
    remap (DSL.replace s version 3) = remap s := by
  funext k
  unfold remap
  split <;> rfl

/-- Only the admin can migrate from V2. The old remaining allowance and the
    new scaled report are both fixed for every account, including zero. -/
theorem Ready.migrated (h : Ready d j f creator s b)
    (hit : Hits .rebase (Pure.input f)) (trace : Execution.run j f = some a)
    (ok : a.exit.success = true) :
    f.sender = creator ∧ s version = 2 ∧ b = false ∧ f.readOnly = false ∧
    migration.admits "rebase" (ctx s (Execution.context j f) []) []
      ⟨.success 0,[]⟩ (DSL.replace s version 3) ∧
    ReportRep (project a.pending f.owner) (remap (DSL.replace s version 3)) ∧
    a.pending.ledger.state.current f.owner 1 = 2^160 + creator.val ∧
    (∀ k, k ≠ 1 → a.pending.ledger.state.current f.owner k = j.ledger.state.current f.owner k) ∧
    (∀ u : Address, remap s (remaining u.val) + s (used u.val) = s (limit u.val) ∧
      remap s (reported u.val) = s (used u.val) * 1000) := by
  obtain ⟨r,post,done,eq,_⟩ := h.applied trace ok
  cases Third.unique done.hit hit
  obtain ⟨two,off,caller,writable⟩ := done.allowed
  have adm := (history h.valid.reach).2.1
  have auth : f.sender = creator := Fin.ext (caller.trans adm)
  rw [eq,stored,remapVersion]
  refine ⟨auth,two,off,writable,done.source.1,reportRep done.valid done.model,?_,?_,?_⟩
  · change (project (committed d j f post) f.owner).current 1 = _
    rw [stored,← adm]
    exact done.model.atCell .administrator
  · intro k ne
    change (project (committed d j f post) f.owner).current k = _
    rw [stored]
    exact done.frame k (by simp [slotOf,ne])
  · intro u
    exact ⟨Nat.sub_add_cancel ((invariant.mp (history h.valid.reach).1).2.2.1 _ u.isLt),
      (amounts s u.val).2⟩

/-- As soon as the admin's V2 call has sufficient gas, migration is guaranteed. -/
theorem Ready.progress (h : Ready d j f creator s b) (hit : Hits .rebase (Pure.input f)) :
    ∃ need, ∀ gas, (∃ a, Execution.run j {f with gas} = some a ∧ a.exit.success = true) ↔
      s version = 2 ∧ b = false ∧ f.sender = creator ∧ f.readOnly = false ∧
        j.depth < 1024 ∧ need ≤ gas := by
  obtain ⟨need,run⟩ := h.available hit
  refine ⟨need,fun gas => ?_⟩
  rw [run]
  simp only [Permitted,Execution.context,(history h.valid.reach).2.1,Fin.ext_iff,and_assoc]

end FormalEVM.Upgrade.Third
