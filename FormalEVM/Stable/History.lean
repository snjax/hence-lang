import FormalEVM.Stable.Certified
import FormalEVM.Stable.Direct

namespace FormalEVM.Stable
open World World.Execution DSL.Examples.Stable
set_option maxRecDepth 16000
set_option maxHeartbeats 350000

/-- A user can call the pool or any listed token. The token case permits
    arbitrary methods, including approvals, donations, and malformed data. -/
inductive Supported (k : Scopes) (f : Frame) : Prop
  | pool (loc : AtPool f) (scope : Tracked k f.sender.val)
  | token (a : Nat) (li : listed a) (visit : Token.External.Visit 257 (addr a) (k a) f)

inductive Effect (k : Scopes) (j : State) (z : System) (f : Frame) (out : Outcome) : System → Prop
  | unchanged (same : out.pending.ledger = j.ledger) : Effect k j z f out z
  | seed {q u v w} (proof : Seed.Success k z (Seed.prepared j f) q u v w out) :
      Effect k j z f out (Seed.next z (Seed.prepared j f) u v w)
  | trade {d : Route} {q u w r v g dl tail}
      (price : Priced d z.pool (Trade.dx f) (Trade.minimum f) r v)
      (proof : Trade.Success k z d (Trade.stage j f d z.pool v g dl tail) q v
        (Trade.mem d z.pool (Trade.dx f) v dl tail) u w out) :
      Effect k j z f out
        (Trade.nextState z d (Trade.dx (Trade.stage j f d z.pool v g dl tail).env) v u w)

inductive Step (k : Scopes) (j : State) (z : System) (f : Frame) (out : Outcome) : System → Prop
  | rejected (loc : AtPool f) (bad : ¬ Free j f ∨ ∀ m, ¬ Decodes m (Pure.input f))
      (no : Trade.Rejects j f) (same : out.pending = j) : Step k j z f out z
  | decoded {m t} (loc : AtPool f) (free : Free j f) (dec : Decodes m (Pure.input f))
      (response : Response k z j f m) (effect : Effect k j z f out t) : Step k j z f out t
  | token {a t} (li : listed a) (visit : Token.External.Visit 257 (addr a) (k a) f)
      (proof : Token.External.Direct 257 (k a) (z.tokens a) t j f out) :
      Step k j z f out (replaceToken z a t)

variable {k : Scopes} {z t : System} {j : State} {f : Frame} {m : Method}

private theorem rejectedAt (no : Trade.Rejects j f) :
    ∃ out, run j f = some out ∧ out.pending = j := by
  obtain ⟨cost,exec⟩ := no
  split at exec <;> exact ⟨_,exec,rfl⟩

private def SettledCall (k : Scopes) (j : State) (z : System) (f : Frame) :=
  ∃ out t, run j f = some out ∧ Effect k j z f out t ∧ Linked k out.pending t

private theorem rollback (h : Linked k j z) (fail : V1.Job.Rollback j f) :
    SettledCall k j z f := by
  obtain ⟨e,left,seen,_,exec⟩ := fail
  exact ⟨_,_,exec,.unchanged rfl,h⟩

private theorem unchanged (h : Linked k j z) (no : Trade.Rejects j f) :
    SettledCall k j z f := by
  obtain ⟨out,exec,same⟩ := rejectedAt no
  exact ⟨out,_,exec,.unchanged (by rw [same]),by rw [same]; exact h⟩

private theorem settle (h : Linked k j z) (response : Response k z j f m) :
    SettledCall k j z f := by
  cases response with
  | read q spec =>
    obtain ⟨n,_,_,_,run,same⟩ := spec
    exact ⟨_,_,run,.unchanged same,h.rebase same⟩
  | seed spec =>
    cases spec with
    | denied _ _ exec => exact unchanged h ⟨Seed.cost j f,exec⟩
    | readonly _ _ _ exec => exact ⟨_,_,exec,.unchanged rfl,h⟩
    | execute _ _ every =>
      rcases every f.gas with ⟨fail,_⟩ | ⟨out,exec,q,u,v,w,proof⟩
      · exact rollback h fail
      · exact ⟨out,_,exec,.seed proof,proof.linked⟩
  | trade d spec =>
    cases spec with
    | denied _ _ no => exact unchanged h no
    | readonly _ _ _ exec => exact ⟨_,_,exec,.unchanged rfl,h⟩
    | execute _ _ r v g dl tail price _ every =>
      rcases every f.gas with ⟨fail,_⟩ | ⟨out,exec,q,u,w,proof⟩
      · exact rollback h fail
      · exact ⟨out,_,exec,.trade price proof,proof.linked⟩

theorem single (h : Linked k j z) (call : Supported k f) :
    ∃ out t, run j f = some out ∧ Step k j z f out t ∧ Linked k out.pending t := by
  cases call with
  | token a li visit =>
    obtain ⟨out,t,run,proof,linked⟩ := h.visit li visit
    exact ⟨out,_,run,.token li visit proof,linked⟩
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

/-- Composition for every finite history. Receipts contain the interpreter's
    actual pending states, so a successful direct approval affects the next
    pool call. Rejected frames can be followed by further calls. -/
theorem history {calls : List Invocation} (h : Linked k j z)
    (ok : ∀ i ∈ calls, Supported k i.frame) :
    ∃ receipts final last, series calls j = some (receipts,final) ∧
      Explains (Linked k) (Step k) calls j z receipts final last ∧ Linked k final last :=
  explainSeries Linked.opening single h ok

namespace Creation

/-- Specialize the history theorem to a clean deployment of the pool and
    its three token contracts. The caller supplies no prior token state. -/
theorem lifetimeWith (A B C : Token.External.Issue)
    (pool one two three : Request) (k : Scopes)
    (nzA : one.creator.val ≠ 0) (nzB : two.creator.val ≠ 0) (nzC : three.creator.val ≠ 0)
    (sepA : Token.Apart (k 30) (.balance one.creator.val))
    (sepB : Token.Apart (k 40) (.balance two.creator.val))
    (sepC : Token.Apart (k 50) (.balance three.creator.val))
    (funds : deployGas pool.access ≤ pool.gas)
    (fundsA : A.cost one.creator.val 30 one.access ≤ one.gas) (fundsB : B.cost two.creator.val 40 two.access ≤ two.gas)
    (fundsC : C.cost three.creator.val 50 three.access ≤ three.gas)
    (calls : List Invocation) (ok : ∀ i ∈ calls, Supported k i.frame) :
    ∃ j receipts final last,
      activate (pool.deploy init 257) (one.deploy A.init 30)
        (two.deploy B.init 40) (three.deploy C.init 50) = some j ∧
      series calls j = some (receipts,final) ∧
      Explains (Linked k) (Step k) calls j (model one two three) receipts final last ∧
      Linked k final last := by
  obtain ⟨j,installed,h,_⟩ :=
    bootstrapWith A B C pool one two three k nzA nzB nzC sepA sepB sepC funds fundsA fundsB fundsC
  obtain ⟨receipts,final,last,ran,steps,linked⟩ := history h ok
  exact ⟨j,receipts,final,last,installed,ran,steps,linked⟩

theorem lifetime (pool one two three : Request) (k : Scopes)
    (nzA : one.creator.val ≠ 0) (nzB : two.creator.val ≠ 0) (nzC : three.creator.val ≠ 0)
    (sepA : Token.Apart (k 30) (.balance one.creator.val))
    (sepB : Token.Apart (k 40) (.balance two.creator.val))
    (sepC : Token.Apart (k 50) (.balance three.creator.val))
    (funds : deployGas pool.access ≤ pool.gas)
    (fundsA : one.assetPrice 30 ≤ one.gas) (fundsB : two.assetPrice 40 ≤ two.gas)
    (fundsC : three.assetPrice 50 ≤ three.gas)
    (calls : List Invocation) (ok : ∀ i ∈ calls, Supported k i.frame) :
    ∃ j receipts final last,
      activate (pool.deploy init 257) (one.deploy Token.init 30)
        (two.deploy Token.init 40) (three.deploy Token.init 50) = some j ∧
      series calls j = some (receipts,final) ∧
      Explains (Linked k) (Step k) calls j (model one two three) receipts final last ∧
      Linked k final last :=
  lifetimeWith Token.External.fixed Token.External.fixed Token.External.fixed
    pool one two three k nzA nzB nzC sepA sepB sepC funds fundsA fundsB fundsC calls ok

end Creation

end FormalEVM.Stable
