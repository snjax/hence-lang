import FormalEVM.V1.Certified
import FormalEVM.V1.Direct

namespace FormalEVM.V1
open World World.Execution
set_option maxRecDepth 13000
set_option maxHeartbeats 300000

inductive Supported (k : Scopes) (f : Frame) : Prop
  | pool (loc : AtPool f) (scope : Tracked k f.sender.val)
  | tokenA (visit : Token.External.Visit 256 30 k.left f)
  | tokenB (visit : Token.External.Visit 256 40 k.right f)

inductive Effect (k : Scopes) (j : State) (z : System) (f : Frame) (out : Outcome) : System → Prop
  | unchanged (same : out.pending.ledger = j.ledger) : Effect k j z f out z
  | payment {t : Job} {a b u v}
      (proof : t.Receipt k z (t.stage j f z.pool) a b u v out) :
      Effect k j z f out ⟨t.post (t.stage j f z.pool).env z.pool,u,v⟩

inductive Step (k : Scopes) (j : State) (z : System) (f : Frame) (out : Outcome) : System → Prop
  | rejected (loc : AtPool f) (bad : ¬ Free j f ∨ ∀ m, ¬ Decodes m (Pure.input f))
      (no : Rejects j f) (same : out.pending = j) : Step k j z f out z
  | decoded {m t} (loc : AtPool f) (free : Free j f) (dec : Decodes m (Pure.input f))
      (response : Response k z j f m) (effect : Effect k j z f out t) : Step k j z f out t
  | tokenA {t} (visit : Token.External.Visit 256 30 k.left f)
      (proof : Token.External.Direct 256 k.left z.left t j f out) :
      Step k j z f out {z with left := t}
  | tokenB {t} (visit : Token.External.Visit 256 40 k.right f)
      (proof : Token.External.Direct 256 k.right z.right t j f out) :
      Step k j z f out {z with right := t}

variable {k : Scopes} {z : System} {j : State} {f : Frame} {m : Method}

private theorem rejectedAt (no : Rejects j f) :
    ∃ out, run j f = some out ∧ out.pending = j := by
  obtain ⟨cost,exec⟩ := no
  split at exec <;> exact ⟨_,exec,rfl⟩

private theorem settle (h : Linked k j z) (response : Response k z j f m) :
    ∃ out t, run j f = some out ∧ Effect k j z f out t ∧ Linked k out.pending t := by
  cases response with
  | read q spec =>
    obtain ⟨n,_,_,_,run,same⟩ := spec
    exact ⟨_,_,run,.unchanged same,h.rebase same⟩
  | write t spec =>
    cases spec with
    | denied _ _ no =>
      obtain ⟨out,exec,same⟩ := rejectedAt no
      exact ⟨out,_,exec,.unchanged (by rw [same]),by rw [same]; exact h⟩
    | readonly _ _ _ exec => exact ⟨_,_,exec,.unchanged rfl,h⟩
    | execute _ _ result _ =>
      rcases result with ⟨e,left,seen,_,exec⟩ | ⟨out,exec,a,b,u,v,proof⟩
      · exact ⟨_,_,exec,.unchanged rfl,h⟩
      · exact ⟨out,_,exec,.payment proof,proof.linked⟩

theorem single (h : Linked k j z) (call : Supported k f) :
    ∃ out t, run j f = some out ∧ Step k j z f out t ∧ Linked k out.pending t := by
  cases call with
  | tokenA visit =>
    obtain ⟨out,t,run,proof,linked⟩ := h.visitA visit
    exact ⟨out,_,run,.tokenA visit proof,linked⟩
  | tokenB visit =>
    obtain ⟨out,t,run,proof,linked⟩ := h.visitB visit
    exact ⟨out,_,run,.tokenB visit proof,linked⟩
  | pool loc scope =>
    by_cases bad : ¬ Free j f ∨ ∀ m, ¬ Decodes m (Pure.input f)
    · have no := certified.rejects j f loc h.installed bad
      obtain ⟨out,run,same⟩ := rejectedAt no
      exact ⟨out,z,run,.rejected loc bad no same,by rw [same]; exact h⟩
    have free : Free j f := Classical.byContradiction (fun locked => bad (.inl locked))
    obtain ⟨m,dec⟩ := Classical.byContradiction
      (fun miss : ¬ ∃ m, Decodes m (Pure.input f) => bad (.inr (fun m d => miss ⟨m,d⟩)))
    have response := respond h loc scope free dec
    obtain ⟨out,t,run,proof,linked⟩ := settle h response
    exact ⟨out,t,run,.decoded loc free dec response proof,linked⟩

/-- Multi-call refinement across frame and transaction boundaries. -/
theorem history {calls : List Invocation} (h : Linked k j z)
    (ok : ∀ i ∈ calls, Supported k i.frame) :
    ∃ receipts final last, series calls j = some (receipts,final) ∧
      Explains (Linked k) (Step k) calls j z receipts final last ∧ Linked k final last :=
  explainSeries Linked.opening single h ok

namespace Creation

theorem lifetime (pool left right : Request) (k : Scopes)
    (nzA : left.creator.val ≠ 0) (nzB : right.creator.val ≠ 0)
    (sepA : Token.Apart k.left (.balance left.creator.val))
    (sepB : Token.Apart k.right (.balance right.creator.val))
    (funds : deployGas pool.access ≤ pool.gas)
    (fundsA : left.assetPrice 30 ≤ left.gas) (fundsB : right.assetPrice 40 ≤ right.gas)
    (calls : List Invocation) (ok : ∀ i ∈ calls, Supported k i.frame) :
    ∃ j receipts final last,
      activate (pool.deploy init 256) (left.deploy Token.init 30) (right.deploy Token.init 40) =
        some j ∧ series calls j = some (receipts,final) ∧
      Explains (Linked k) (Step k) calls j (model left right) receipts final last ∧
      Linked k final last := by
  obtain ⟨j,installed,h,_⟩ := bootstrap pool left right k nzA nzB sepA sepB funds fundsA fundsB
  obtain ⟨receipts,final,last,ran,steps,linked⟩ := history h ok
  exact ⟨j,receipts,final,last,installed,ran,steps,linked⟩

end Creation
end FormalEVM.V1
