import FormalEVM.Stable.SeedReceipt

namespace FormalEVM.Stable.Seed
open World World.Execution DSL.Examples.Stable
set_option maxRecDepth 16000
set_option maxHeartbeats 850000

variable {k : Scopes} {z : System} {p q : Process}

abbrev Paid (k : Scopes) (z : System) (p q : Process) : Prop :=
  Batch.SeedPaid (k 30) (k 40) (k 50) (z.tokens 30) (z.tokens 40) (z.tokens 50) p q

theorem settle (h : Linked k p.journal z) (loc : AtPool p.env) (ok : Allowed p.env z.pool)
    (fit : Batch.fits (Pure.input p.env)) (paid : Paid k z p q) :
    ∃ u v w, Payments k z p q u v w ∧ Children z p u v w ∧
      Settled k q z.pool (seededBooks z.tokens u v w) ∧
      Custody (seeded p.env.sender.val (Batch.n p)) (seededBooks z.tokens u v w) ∧
      Batch.n p * 10^12 ≤ 10^24 := by
  obtain ⟨u,v,w,ea,eb,ec,mid,mid2,pa,pb,pc⟩ := paid.payments
  have ca : Child (z.tokens 30) "transferFrom" [p.env.sender.val,p.env.owner.val,Batch.n p*10^12] u :=
    pa.child
  have cb : Child (z.tokens 40) "transferFrom" [p.env.sender.val,p.env.owner.val,Batch.n p] v :=
    pb.child
  have cc : Child (z.tokens 50) "transferFrom" [p.env.sender.val,p.env.owner.val,Batch.n p] w :=
    pc.child
  rw [loc.fixed] at ca cb cc
  have start := initial h.valid.valid ok
  have cust := h.valid
  rw [start] at cust
  obtain ⟨valid,amount⟩ := cust.seed (n:=Batch.n p) p.env.sender.isLt ok.1 ok.2.2 fit ca cb cc
  refine ⟨u,v,w,⟨ea,eb,ec,mid,mid2,pa,pb,pc⟩,⟨ca,cb,cc⟩,?_,valid,amount⟩
  have kept := paid.kept
  have owner : q.env.owner = p.env.owner := by rw [kept.env]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨owner.trans loc.owner,by rw [kept.env]; exact loc.target⟩
  · rw [image,kept.code,kept.env]; exact h.image (f := p.env) loc
  · intro a li; rw [kept.code]; exact h.token a li
  · rw [owner]; exact (h.rep loc).stable kept.pool.1
  · intro a li
    rcases li with rfl|rfl|rfl
    · exact pa.rep
    · exact pb.rep
    · exact pc.rep
  · rw [owner]; exact kept.lock
  · rw [kept.env]; exact paid.mutable

theorem finish (h : Linked k p.journal z) (loc : AtPool p.env) (ok : Allowed p.env z.pool)
    (fit : Batch.fits (Pure.input p.env)) (paid : Paid k z p q)
    (calls : Seen k z p q q.observations) (path : Path p q)
    (cap : Funded z p → p.env.gas ≤ q.env.gas + 114000) (entry : State) :
    (V1.Abort p ∧ ¬ Funded z p) ∨ ∃ r, eval entry p = some r ∧ Receipt k z p r := by
  obtain ⟨u,v,w,payments,children,settled,valid,amount⟩ := settle h loc ok fit paid
  have small : 3 * (10^12 * Batch.n p) < 2^96 := by omega
  have smallQ : 3 * SeedCommit.quantity (Pure.input q.env) < 2^96 := by
    rw [paid.kept.env]
    exact small
  have run := SeedCommit.execute settled.installed settled.mutable (SeedCommit.bridge paid.kept)
    smallQ
  by_cases low : q.env.gas < (SeedCommit.meter q).need
  · have fail : V1.Abort q := .exception (fun j => by
      rw [run,V1.Commit.receipt,ite_eq_left low])
    refine .inl ⟨fail.prev path,fun f => ?_⟩
    have b : (SeedCommit.meter q).need ≤ SeedCommit.reserve := SeedCommit.bound _ _ _
    have le := cap f
    have full := f.2.1
    unfold reserve at full
    omega
  have exec := run entry
  rw [V1.Commit.receipt,ite_eq_right low] at exec
  have start := initial h.valid.valid ok
  have old := settled.pool
  rw [start] at old
  have rep : StorageRep (SeedCommit.post q) (seeded p.env.sender.val (Batch.n p)) := by
    unfold SeedCommit.post
    rw [paid.kept.env]
    rw [paid.kept.env] at old
    exact SeedCommit.rep (e := context q.journal p.env) old p.env.sender.isLt small
  refine .inr ⟨_,path entry _ exec,q,u,v,w,?_,rfl,paid,payments,children,settled.publish rep valid,
    ?_,calls,?_,rfl,Nat.le_of_not_gt low,rfl⟩
  · intro out after
    rw [requestFor,start,paid.mutable]
    exact seed_iff (lots := Batch.n p) p.env.sender.isLt ok.1 ok.2.2 (by omega)
  · have owner : q.env.owner = p.env.owner := by rw [paid.kept.env]
    unfold Free
    rw [←owner]
    exact free_publish q _
  · change (SeedCommit.post q).logs = _
    unfold SeedCommit.post
    rw [paid.kept.env]
    rfl

end FormalEVM.Stable.Seed
