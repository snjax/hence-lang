import FormalEVM.DSL.Fixed.Assumed
import FormalEVM.IR.Auto.Batch.PeerProperty

/-! Conditional properties backed by the actual STATICCALL observations.
The support obligation still concerns the installed code map. Only the
additional state property uses the explicitly supplied law on replies. -/
namespace FormalEVM.IR.Auto.Batch.Timed
open EVM World.Execution DSL.Fixed Coverage FrameProof

variable {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode : σ → List Nat} {inv P : σ → Prop} {router : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {groups : List (Group σ)}
    {ready : σ → Storage.State → Prop} {law : Request → Nat → Prop}
    {addr target : World.Address} {j final : State} {f : World.Frame} {o : Outcome}
    {a b : σ} {calls : List Invocation} {receipts : List Outcome}

/-- Match the observed caller, destination, and entire encoded request.
A selector collision must satisfy the law for every matching interpretation.
Neither failed frames nor malformed responses constrain the environment. -/
def TrustedRead (law : Request → Nat → Prop) (addr : World.Address) (o : Outcome) :=
  ∀ obs ∈ o.observed, obs.kind = .staticCall → obs.frame.sender = addr →
    ∀ req, Remote.readOK req → req.target = obs.frame.codeAt.val →
      obs.frame.data = Remote.calldata req →
      ∀ x, Remote.decode obs.exit = .returned [x] → law req x

def Replies (law : Request → Nat → Prop) (addr : World.Address) (receipts : List Outcome) :=
  ∀ o ∈ receipts, TrustedRead law addr o

private theorem trustedAnswer {p : Process} {req : Request} {child : Outcome}
    (trust : TrustedRead law addr o) (owner : p.env.owner = addr)
    (read : Remote.readOK req) (address : req.target = target.val)
    (seen : Remote.visits p target req child ⊆ o.observed) :
    Assumed.Allows law req (Remote.decode child.exit) := by
  unfold Assumed.Allows
  split
  next x eq =>
    exact fun _ => trust _ (seen (List.mem_cons_self ..)) rfl owner req read address rfl x eq
  · trivial

private theorem splitObserved {xs ys zs : List Observation} (h : xs ++ ys ⊆ zs) :
    xs ⊆ zs ∧ ys ⊆ zs :=
  ⟨fun _ mem => h (List.mem_append_left _ mem),fun _ mem => h (List.mem_append_right _ mem)⟩

section
variable {Q : Remote.Postcondition σ} {held : Bool} {obs : List Observation}
  {prog : DSL.Fixed.Flow (DSL.Fixed.Result σ)} {entry : State}

/-- Restrict only the branches selected by real responses, including the
prefix of a failed frame. A depth denial has no child observation. -/
private theorem filterReads (trust : TrustedRead law f.owner o)
    (proof : Remote.Handles j f held Q obs prog (some o)) :
    obs ⊆ o.observed ∧ Remote.Handles j f held Q obs (Assumed.restrict law prog) (some o) := by
  generalize eq : some o = out at proof
  induction proof with
  | exhausted => cases eq; exact ⟨List.Subset.refl _,.exhausted⟩
  | denied => cases eq; exact ⟨List.Subset.refl _,.denied⟩
  | returned dep state ok => cases eq; exact ⟨List.Subset.refl _,.returned dep state ok⟩
  | unsupported => contradiction
  | deep site full _ ih =>
    obtain ⟨seen,next⟩ := ih eq
    refine ⟨seen,?_⟩
    rw [Assumed.restrict]
    exact .deep site full (by simpa only [Assumed.Allows,↓reduceIte] using next)
  | @answered _ _ _ _ target _ _ site fits actual safe _ ih =>
    obtain ⟨seen,next⟩ := ih eq
    obtain ⟨before,added⟩ := splitObserved seen
    have allowed := trustedAnswer trust site.owner
      ⟨site.view,site.inputs,site.outputs,by rw [site.address]; exact target.isLt⟩ site.address added
    refine ⟨before,?_⟩
    rw [Assumed.restrict]
    exact .answered site fits actual safe (by simpa only [allowed,↓reduceIte] using next)

private theorem filterMixed (trust : TrustedRead law f.owner o)
    (proof : Remote.Sequence.Handles entry f Q j obs prog (some o)) :
    obs ⊆ o.observed ∧
      Remote.Sequence.Handles entry f Q j obs (Assumed.restrict law prog) (some o) := by
  generalize eq : some o = out at proof
  induction proof with
  | exhausted => cases eq; exact ⟨List.Subset.refl _,.exhausted⟩
  | denied => cases eq; exact ⟨List.Subset.refl _,.denied⟩
  | explained => cases eq; exact ⟨List.Subset.refl _,.explained⟩
  | returned dep state logs ok => cases eq; exact ⟨List.Subset.refl _,.returned dep state logs ok⟩
  | unsupported => contradiction
  | deep site full _ ih =>
    obtain ⟨seen,next⟩ := ih eq
    refine ⟨seen,?_⟩
    rw [Assumed.restrict]
    exact .deep site full (by simpa only [Assumed.Allows,↓reduceIte] using next)
  | @answered _ _ req _ _ _ kind child _ site fits actual safe _ ih =>
    obtain ⟨seen,next⟩ := ih eq
    obtain ⟨before,added⟩ := splitObserved seen
    have allowed : Assumed.Allows law req (kind.reply child.exit) := by
      cases kind with
      | read =>
        obtain ⟨_,_,_,_,point,_⟩ := site.before
        exact trustedAnswer trust point.owner site.site.1 site.address added
      | move =>
        obtain ⟨_,_,_,_,_,typed⟩ := site.site.2
        have nonview := typed.typed
        simp [Remote.Token.valid] at nonview
        unfold Assumed.Allows
        split <;> simp [nonview]
    refine ⟨before,?_⟩
    rw [Assumed.restrict]
    exact .answered site fits actual safe (by simpa only [allowed,↓reduceIte] using next)
end

private theorem filterEffect {d : Endpoint σ} {mode : Mode σ}
    (checked : Checked encode d a j f mode) (actual : World.Execution.run j f = some o)
    (free : ¬ Gate.locked j f.owner) (trust : TrustedRead law f.owner o)
    (effect : Effect encode j f (Remote.program d a j f) o) :
    Effect encode j f (Assumed.restrict law (Remote.program d a j f)) o := by
  cases calls : mode.calls with
  | true =>
    cases mode with
    | remote =>
      have receipt := Remote.PricedReceipt.receipt checked f.gas
      simp only [actual] at receipt
      exact Effect.remote (d := d) (filterReads trust receipt).2 free
    | sequence =>
      have receipt := Remote.Sequence.PricedReceipt.receipt checked f.gas
      simp only [actual] at receipt
      exact Effect.sequence (d := d) (filterMixed trust receipt).2 free
    | _ => contradiction
  | false =>
    have metered := checked.metered calls
    generalize Remote.program d a j f = prog at metered effect ⊢
    cases metered with
    | returned | rejected | explained => exact effect
    | staticViolation _ _ ex =>
      cases Option.some.inj (actual.symm.trans ex)
      exact .abort rfl rfl

/-- Choose a successful transcript supported by the observed bytes. An
arbitrary existential transcript in Step.commit need not have that property.
No injectivity hypothesis on the layout is necessary. -/
theorem Certified.assumedNext
    (v : Certified init rt plan ctor encode inv router events ds groups ready)
    (methods : Assumed.Preserves law P ds)
    (initial : Online addr rt ready j a) (pre : P a) (direct : Direct addr f)
    (actual : World.Execution.run j f = some o) (trust : TrustedRead law addr o) :
    ∃ b, StrictStep router ds groups encode j a f o b ∧ Online addr rt ready o.pending b ∧ P b := by
  obtain ⟨_,step,post⟩ := v.runtime.strictNext v.supplied v.closed initial direct actual
  obtain ⟨image,own⟩ := direct
  rw [← own] at initial image trust post ⊢
  have native : World.Calls.precompile f.codeAt = false := by
    cases h : World.Calls.precompile f.codeAt
    · rfl
    · simp [World.Execution.run,h] at actual
  cases step.step with
  | abort fail back => exact ⟨_,step,post,pre⟩
  | @commit d mem hit free allow tr r path output change release =>
    obtain ⟨_,_,_,checked⟩ := v.runtime.checked v.supplied (by rw [image,initial.1])
      native image initial.2 free mem hit allow
    cases filterEffect checked actual free trust (.commit tr r path output change release) with
    | abort fail => rw [output] at fail; contradiction
    | commit tr' r' path' output' change' release' =>
      have original := Assumed.success path'
      have source := methods d mem a (Surface.message j f)
        (Surface.params d.header (World.Pure.input f)) pre (canonical j f)
      unfold Assumed.All at source
      have holds := source.success path'
      exact ⟨_,⟨actual,.commit mem hit free allow tr' r' original output' change' release',
        step.classified⟩,⟨post.1,(v.closed.post mem initial.2).success original change'⟩,
        holds⟩

/-- Replay the same physical frames with a possibly different logical
witness for each state, preserving the property across openings too. -/
theorem Certified.assumedSeries {start : σ}
    (v : Certified init rt plan ctor encode inv router events ds groups ready)
    (methods : Assumed.Preserves law P ds)
    (path : Explains (Online addr rt ready) (StrictStep router ds groups encode)
      calls j a receipts final b)
    (initial : Online addr rt ready j start) (pre : P start)
    (direct : ∀ i ∈ calls, Direct addr i.frame) (trust : Replies law addr receipts) :
    ∃ stop, Explains (Online addr rt (fun x s => ready x s ∧ P x))
      (StrictStep router ds groups encode) calls j start receipts final stop ∧
      Online addr rt ready final stop ∧ P stop := by
  induction path generalizing start with
  | nil => exact ⟨_,.nil ⟨initial.1,initial.2,pre⟩,initial,pre⟩
  | @cons i _ j _ o _ _ _ _ _ _ exec _ _ ih =>
    have enter : Online addr rt ready (i.enter j) start := by
      unfold Invocation.enter
      split
      · exact initial
      · exact ⟨initial.1,v.closed.openTxn initial.2 rfl⟩
    obtain ⟨_,step,post,holds⟩ := v.assumedNext methods enter pre
      (direct i (by simp)) exec (trust o (by simp))
    obtain ⟨_,tail,last⟩ := ih post holds
      (fun k h => direct k (List.mem_cons_of_mem _ h))
      (fun k h => trust k (List.mem_cons_of_mem _ h))
    exact ⟨_,.cons ⟨initial.1,initial.2,pre⟩ ⟨enter.1,enter.2,pre⟩ exec step tail,last⟩

/-- Totality, rollback, gas classification and the original invariants are
unconditional with respect to the reply law. Its only use is in the second
conjunct, after the real receipts have been determined. -/
def AssumedProperty (init rt : Bytes) (plan : Plan) (ctor : Constructor σ)
    (encode : σ → List Nat) (inv : σ → Prop) (router : Bucket.Plan) (ds : List (Endpoint σ))
    (groups : List (Group σ)) (ready : σ → Storage.State → Prop)
    (law : Request → Nat → Prop) (P : σ → Prop) :=
  TotalWithPeers init rt plan ctor encode inv router ds groups ready ∧
  ∀ {r : Creation.Request} {data code : Bytes} {s : Storage.State} {fee : Nat}
      (peers : World.Calls.Ledger Accounts) (op : Opening) (calls : List Invocation),
    Creation.run (init ++ data) r = .created code s fee →
    World.Calls.precompile r.addr = false →
    (∀ i ∈ calls, Direct r.addr i.frame) →
    SupportedSeries r.addr rt ready ds groups
      (fun a => if a = r.addr then rt else peers.code a) calls →
    ∃ receipts final, series calls (Creation.activate r.addr code s peers op) = some (receipts,final) ∧
      final.ledger.code = (fun a => if a = r.addr then rt else peers.code a) ∧
      r.value = 0 ∧ plan.acceptsLength data.length ∧ code = rt ∧
      ∃ a, invoke ctor r (decode plan.types.length data) = .done a ∧
        Exact (encode a) s ∧ inv a ∧ P a ∧
        (Replies law r.addr receipts → ∃ b,
          Explains (Online r.addr rt (WithExact encode (fun x s => ready x s ∧ P x)))
            (StrictStep router ds groups encode) calls
            (Creation.activate r.addr code s peers op) a receipts final b ∧
          Online r.addr rt ready final b ∧ P b ∧ DSL.Fixed.History ds a b ∧
          Exact (encode b) (project final r.addr) ∧ final.ledger.state.transient r.addr 0 = 0)

theorem Certified.assumed
    (v : Certified init rt plan ctor encode inv router events ds groups ready)
    (methods : Assumed.Preserves law P ds)
    (initial : ∀ r args a, invoke ctor r args = .done a → inv a → P a) :
    AssumedProperty init rt plan ctor encode inv router ds groups ready law P := by
  refine ⟨v.totalWithPeers,?_⟩
  intro r data code s fee peers op calls deployed native direct supported
  obtain ⟨outs,last,ran,images,zero,len,img,start,_,source,slots,good,path,_⟩ :=
    v.totalWithPeers peers op calls deployed native direct supported
  have first := initial _ _ _ source good
  refine ⟨outs,last,ran,images,zero,len,img,start,source,slots,good,first,?_⟩
  intro trust
  have online : Online r.addr rt ready (Creation.activate r.addr code s peers op) start := by
    cases path <;> assumption
  have base : Exact (encode start) (project (Creation.activate r.addr code s peers op) r.addr) := by
    unfold Exact
    rw [Creation.activated.2]
    exact slots
  obtain ⟨stop,tracked,post,result⟩ := v.assumedSeries methods path online first direct trust
  have plain := projectStrict tracked
  exact ⟨stop,exactSeries tracked v.width direct base,post,result,sourceHistory plain,
    Exact.preserved v.width base rfl direct plain⟩

end FormalEVM.IR.Auto.Batch.Timed
