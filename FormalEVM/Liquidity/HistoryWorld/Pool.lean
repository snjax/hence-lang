import FormalEVM.Liquidity.HistoryWorld.Economics
import FormalEVM.Liquidity.Profile

namespace FormalEVM.Liquidity.HistoryWorld
open World World.Execution
set_option maxRecDepth 13000
set_option maxHeartbeats 360000

/-- Each actual receipt is indexed by the decoded method and carries its
    own EVM effect. A failed child or a parent fault rolls back all three
    mathematical ledgers, even if an earlier child succeeded. -/
inductive Effect (k : Scopes) (j : State) (z : System) (f : Frame) (out : Outcome) :
    Method → System → Prop
  | aborted {m} (same : out.pending = j) (bad : out.exit.success = false) :
      Effect k j z f out m z
  | read {q : View.Query} {n : Nat}
      (spec : Admits q.method f z.pool [] {result := .success n} z.pool)
      (returned : out.exit = .returned (EVM.write 32 n))
      (same : out.pending.ledger = j.ledger) :
      Effect k j z f out q.method z
  | transfer {s : DSL.State} (proof : LP.Receipt j f z.pool out s) :
      Effect k j z f out .transfer {z with pool := s}
  | payment {t : Job} {a b u v}
      (proof : t.Receipt k z (t.stage j f z.pool) a b u v out) :
      Effect k j z f out t.api ⟨t.post (t.stage j f z.pool).env z.pool,u,v⟩

inductive Pool (k : Scopes) (j : State) (z : System) (f : Frame) (out : Outcome) : System → Prop
  | rejected (bad : ¬ Free j f ∨ ∀ m, ¬ Decodes m (Pure.input f))
      (no : Rejects j f) (same : out.pending = j) (fail : out.exit.success = false) :
      Pool k j z f out z
  | decoded {m t} (free : Free j f) (dec : Decodes m (Pure.input f))
      (only : ∀ n, Decodes n (Pure.input f) → m = n)
      (response : Response k z j f m) (effect : Effect k j z f out m t) :
      Pool k j z f out t

variable {k : Scopes} {z : System} {j : State} {f : Frame} {m : Method} {out : Outcome}

private theorem transferLinked {s : DSL.State} (h : Linked k j z) (loc : AtPool f)
    (r : LP.Receipt j f z.pool out s) : Linked k out.pending {z with pool := s} := by
  refine ⟨by rw [r.code]; exact h.installed, by rw [r.code]; exact h.assetA,
    by rw [r.code]; exact h.assetB, by rw [←loc.owner]; exact r.model,?_,?_,
    h.valid.call r.relation ⟨rfl,rfl⟩⟩
  · exact fun c hc => (r.unchanged 30 c.slot (.inl (by rw [loc.owner]; decide))).trans (h.left c hc)
  · exact fun c hc => (r.unchanged 40 c.slot (.inl (by rw [loc.owner]; decide))).trans (h.right c hc)

private theorem rejectedAt (no : Rejects j f) :
    ∃ out, run j f = some out ∧ out.pending = j ∧ out.exit.success = false := by
  obtain ⟨cost,exec⟩ := no
  split at exec <;> exact ⟨_,exec,rfl,rfl⟩

private theorem settle (h : Linked k j z) (loc : AtPool f) (response : Response k z j f m) :
    ∃ out t, run j f = some out ∧ Effect k j z f out m t ∧ Linked k out.pending t := by
  cases response with
  | read q spec =>
    obtain ⟨n,_,_,rel,exec,same⟩ := spec
    refine ⟨_,z,exec,?_,h.rebase same⟩
    unfold View.Query.receipt
    split
    · exact .aborted rfl rfl
    · exact .read (q := q) ((rel _ _).mpr ⟨rfl,rfl⟩) rfl (View.noWrite q j f)
  | units spec =>
    obtain ⟨out,exec,failed|⟨_,proof⟩⟩ := spec.outcome
    · exact ⟨out,z,exec,.aborted failed.1 failed.2,by rw [failed.1]; exact h⟩
    · exact ⟨out,_,exec,.transfer proof,transferLinked h loc proof⟩
  | write t spec =>
    cases spec with
    | denied _ _ no =>
      obtain ⟨out,exec,same,bad⟩ := rejectedAt no
      exact ⟨out,z,exec,.aborted same bad,by rw [same]; exact h⟩
    | readonly _ _ _ exec => exact ⟨_,z,exec,.aborted rfl rfl,h⟩
    | execute _ _ result _ =>
      rcases result with ⟨e,left,seen,why,exec⟩ | ⟨out,exec,a,b,u,v,proof⟩
      · have fail : e.success = false := by rcases why with ⟨rfl,_⟩|rfl <;> rfl
        exact ⟨_,z,exec,.aborted rfl fail,h⟩
      · exact ⟨out,_,exec,.payment proof,proof.linked⟩

theorem preservesOf (cert : Implements code) : Preserves Pool := by
  intro k j z f h loc tracked
  by_cases bad : ¬ Free j f ∨ ∀ m, ¬ Decodes m (Pure.input f)
  · have no := cert.rejects j f loc h.installed bad
    obtain ⟨out,run,same,fail⟩ := rejectedAt no
    exact ⟨out,z,run,.rejected bad no same fail,by rw [same]; exact h⟩
  have free : Free j f := Classical.byContradiction (fun locked => bad (.inl locked))
  obtain ⟨m,dec⟩ := Classical.byContradiction
    (fun miss : ¬ ∃ m, Decodes m (Pure.input f) => bad (.inr (fun m d => miss ⟨m,d⟩)))
  have response := cert.responds k z j f m loc h.installed h.assetA h.assetB
    h.pool h.left h.right h.valid tracked free dec
  obtain ⟨out,t,run,proof,linked⟩ := settle h loc response
  exact ⟨out,t,run,.decoded free dec (fun n => cert.unique _ _ n dec) response proof,linked⟩

private theorem encoded {ty : DSL.Ty} {n : Nat} {data : EVM.Bytes}
    (ret : V1.Returned ty n data) :
    data = if ty = .unit then [] else EVM.write 32 n := by
  cases ret <;> rfl

theorem refines : Refines Pool := by
  intro k j z f out t step
  cases step with
  | rejected _ _ _ fail => exact .aborted fail
  | decoded _ dec _ _ eff =>
    cases eff with
    | aborted _ bad => exact .aborted bad
    | @read q n spec returned =>
      refine .committed dec spec (n := n) rfl ?_ ⟨rfl,rfl⟩
      rw [method_wire,returned]
      cases q <;> rfl
    | @transfer s proof =>
      refine .committed (rs := []) (n := 1)
        (response := (DSL.Examples.Liquidity.transferPlan f.sender.val
          (LP.toAccount f) (LP.quantity f)).toOutcome)
        dec proof.relation rfl proof.returned ⟨rfl,rfl⟩
    | @payment job a b u v proof =>
      let p := job.stage j f z.pool
      have spec := (proof.spec (job.plan p.env z.pool).toOutcome
        (job.post p.env z.pool)).mpr ⟨rfl,rfl⟩
      have input : Admits job.api f z.pool DSL.Examples.V1.replies
          (job.plan p.env z.pool).toOutcome (job.post p.env z.pool) := by
        have msg : message job.api p.env z.pool = message job.api f z.pool := by
          rw [show p.env = _ from Job.stageEnv ..]; rfl
        unfold Admits
        rw [← msg]
        exact spec
      obtain ⟨n,ok,ret⟩ := proof.returned
      refine .committed dec input ok ?_ proof.committed
      rw [proof.exit,method_wire,encoded ret]

end FormalEVM.Liquidity.HistoryWorld
