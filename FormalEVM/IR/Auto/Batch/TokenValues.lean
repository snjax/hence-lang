import FormalEVM.IR.Auto.Batch.TokenRead

/-! Read-only dependencies of a checked client. Methods that also WRITE to
the client can use exactly the same certificate. A separate payment proof
handles methods making non-static calls. -/
namespace FormalEVM.IR.Auto.Batch.Timed
open EVM World.Execution DSL.Fixed Coverage FrameProof
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {groups : List (Group σ)}
    {ready : σ → Storage.State → Prop} {targets : σ → List Nat}
    {hs : List Header} {ns : List Nat} {j : State} {f : World.Frame} {o : Outcome}
    {prog : DSL.Fixed.Flow (DSL.Fixed.Result σ)} {obs final : List Observation}

namespace Calls

abbrev AllowedRead (hs : List Header) (ns : List Nat) (req : Request) :=
  (req.target ∈ ns ∧ req.method ∈ hs) ∧ req.method.view = true

/-- Each entered frame is backed by a real run and appends exactly its
observations, in order. A depth refusal consumes no child observation. -/
inductive Reads (j : State) (f : World.Frame) (hs : List Header) (ns : List Nat)
    (final : List Observation) (P : Request → State → World.Frame → Outcome → Prop) :
    List Observation → Transcript → Prop where
  | done : Reads j f hs ns final P final []
  | deep {obs req tail} (allowed : AllowedRead hs ns req) (full : j.depth+1 > 1024)
      (sub : Reads j f hs ns final P obs tail) :
      Reads j f hs ns final P obs ((req,.reverted)::tail)
  | answered {obs req tail entry frame a}
      (allowed : AllowedRead hs ns req)
      (valid : req.method.accepts req.args = true)
      (child : Remote.Child j.ledger.code f.owner req entry frame)
      (current : frame.codeAt ≠ f.owner →
        entry.ledger.state.current frame.codeAt = j.ledger.state.current frame.codeAt)
      (ran : World.Execution.run entry frame = some a)
      (outcome : P req entry frame a)
      (sub : Reads j f hs ns final P
        (obs ++ ⟨.staticCall,frame,a.exit,a.gasLeft⟩ :: a.observed) tail) :
      Reads j f hs ns final P obs ((req,Remote.decode a.exit)::tail)

abbrev RawReads (j : State) (f : World.Frame) (hs : List Header) (ns : List Nat)
    (final : List Observation) := Reads j f hs ns final (fun _ _ _ _ => True)

abbrev TokenReads (j : State) (f : World.Frame) (hs : List Header) (ns : List Nat)
    (final : List Observation) (book : Books) :=
  Reads j f hs ns final (fun req entry frame a => ReadOutcome req (book frame.codeAt) entry frame a)

theorem Reads.tokens {tr : Transcript} {book : Books}
    (h : RawReads j f hs ns final obs tr) (effects : TokenPeer.Effects hs Token.code)
    (initial : Ready (listed ns) (readKeys tr) f.owner j book) :
    TokenReads j f hs ns final book obs tr := by
  suffices ∀ tail : Transcript, ∀ seen, RawReads j f hs ns final seen tail → tail ⊆ tr →
      TokenReads j f hs ns final book seen tail from this tr obs h (List.Subset.refl _)
  intro tail seen path
  induction path with
  | done => exact fun _ => .done
  | deep allowed full _ ih =>
    exact fun sub => .deep allowed full (ih (fun _ mem => sub (List.mem_cons_of_mem _ mem)))
  | @answered history req rest entry frame a allowed valid child current ran _ _ ih =>
    intro sub
    have selected : listed ns frame.codeAt := by unfold listed; rw [←child.target]; exact allowed.1.1
    obtain ⟨other,native,loaded,reach,rep⟩ := initial frame.codeAt selected
    have before : Token.Represents (readKeys tr frame.codeAt) (project entry frame.owner)
        (book frame.codeAt) := by
      intro k member
      change entry.ledger.state.current frame.owner k.slot = _
      rw [←child.direct,current other]
      exact rep k member
    have covered : ∀ k ∈ readCells req, readKeys tr frame.codeAt k := by
      intro k cell
      exact List.mem_flatMap.mpr ⟨_,sub (List.mem_cons_self ..),by simp [child.target,cell]⟩
    exact .answered allowed valid child current ran
      (readOutcome effects allowed.1.2 allowed.2 valid child ran native loaded reach before covered)
      (ih (fun _ mem => sub (List.mem_cons_of_mem _ mem)))

/-- A convenient projection of the ordered trace onto the DSL replies.
No result is inferred from a depth rejection or an exceptional child. -/
theorem Reads.value {tr : Transcript} {book : Books} (h : TokenReads j f hs ns final book obs tr)
    {req : Request} {n : Nat} (got : (req,.returned [n]) ∈ tr) :
    ∃ target : World.Address, req.target = target.val ∧ readValue req (book target) = some n := by
  induction h with
  | done => contradiction
  | deep _ _ _ ih => exact ih (by simpa using got)
  | @answered _ q _ _ frame _ _ _ child _ _ answer _ ih =>
    rcases List.mem_cons.mp got with eq | rest
    · obtain ⟨rflt,resp⟩ := Prod.mk.inj eq
      subst q
      obtain ⟨v,read,_,_,_,_,reply⟩ := answer
      rw [reply] at resp
      split at resp
      · contradiction
      simp at resp
      exact ⟨frame.codeAt,child.target,by rw [resp];exact read⟩
    · exact ih rest

private def Replay (encode : σ → List Nat) (j : State) (f : World.Frame) (hs : List Header)
    (ns : List Nat) (obs : List Observation) (prog : DSL.Fixed.Flow (DSL.Fixed.Result σ))
    (o : Outcome) : Prop :=
  ∃ tr r, prog.replay tr = some (.success r) ∧ o.exit = .returned (payload r.values) ∧
    Applied encode (project j f.owner) r.state (project o.pending f.owner) ∧
    RawReads j f hs ns o.observed obs tr

private theorem remoteReplay {held : Bool} {header : Header}
    (h : Remote.Handles j f held (Remote.Agrees encode header (project j f.owner)) obs prog (some o))
    (access : prog.Requests (AllowedRead hs ns)) (success : o.exit.success = true) :
    Replay encode j f hs ns obs prog o := by
  generalize he : some o = out at h
  induction h with
  | exhausted | denied => cases he; contradiction
  | unsupported => contradiction
  | @returned _ r t k _ _ _ ledger ok =>
    cases he
    refine ⟨[],_,rfl,congrArg World.Exit.returned ok.2.1,?_,.done⟩
    change k.ledger.state.current f.owner = _
    rw [ledger]
    simpa only [patch,ite_true] using ok.2.2.2.2
  | deep _ full _ ih =>
    obtain ⟨tr,r,replay,output,post,path⟩ := ih (access.2 _) he
    exact ⟨_,r,by simp [DSL.Fixed.Flow.replay,replay],output,post,.deep access.1 full path⟩
  | answered site fits actual _ _ ih =>
    obtain ⟨tr,r,replay,output,post,path⟩ := ih (access.2 _) he
    exact ⟨_,r,by simp [DSL.Fixed.Flow.replay,replay],output,post,
      .answered access.1 site.inputs (site.child fits) (site.others _) actual trivial path⟩

private theorem sequenceReplay {entry : State} {header : Header}
    (h : Remote.Sequence.Handles entry f
      (Remote.Sequence.Agrees encode header (project entry f.owner)) j obs prog (some o))
    (same : entry = j) (access : prog.Requests (AllowedRead hs ns))
    (success : o.exit.success = true) : Replay encode j f hs ns obs prog o := by
  generalize he : some o = out at h
  induction h with
  | exhausted | denied | explained => cases he; contradiction
  | unsupported => contradiction
  | @returned _ j _ r t k _ _ ledger _ ok =>
    cases he
    refine ⟨[],r,rfl,congrArg World.Exit.returned ok.2.1,?_,.done⟩
    change k.ledger.state.current f.owner = _
    rw [ledger,←same]
    simpa only [patch,ite_true] using ok.2.2.2
  | deep _ full _ ih =>
    obtain ⟨tr,r,replay,output,post,path⟩ := ih same (access.2 _) he
    exact ⟨_,r,by simp [DSL.Fixed.Flow.replay,replay],output,post,.deep access.1 full path⟩
  | @answered j _ req _ p target kind child _ site fits actual _ _ ih =>
    cases kind with
    | move =>
      obtain ⟨_,_,_,_,_,typed⟩ := site.site.2
      have nonview := typed.typed
      simp [Remote.Token.valid,access.1.2] at nonview
    | read =>
      obtain ⟨_,_,_,_,point,_⟩ := site.before
      obtain ⟨tr,r,replay,output,post,path⟩ := ih same (access.2 _) he
      refine ⟨_,r,?_,output,post,.answered access.1 site.site.1.2.1 (site.child fits)
        ?_ actual trivial path⟩
      · simp only [Remote.Sequence.Kind.reply] at replay
        simp [DSL.Fixed.Flow.replay,replay]
      · intro other
        change target ≠ f.owner at other
        change p.journal.ledger.state.current target = j.ledger.state.current target
        rw [point.ledger]
        simp [patch,Remote.base,writeTransient,other]

private theorem checkedReplay {d : Endpoint σ} {a : σ} {mode : Mode σ}
    {tr : Transcript} {r : DSL.Fixed.Result σ}
    (h : Checked encode d a j f mode) (actual : World.Execution.run j f = some o)
    (access : (Remote.program d a j f).Requests (AllowedRead hs ns))
    (success : o.exit.success = true)
    (path : (Remote.program d a j f).replay tr = some (.success r))
    (output : o.exit = .returned (payload r.values))
    (change : Applied encode (project j f.owner) r.state (project o.pending f.owner)) :
    Replay encode j f hs ns [] (Remote.program d a j f) o := by
  cases calls : mode.calls with
  | true =>
    cases mode with
    | remote =>
      have receipt := Remote.PricedReceipt.receipt h f.gas
      simp only [actual] at receipt
      exact remoteReplay receipt access success
    | sequence =>
      have receipt := Remote.Sequence.PricedReceipt.receipt h f.gas
      simp only [actual] at receipt
      exact sequenceReplay receipt rfl access success
    | _ => contradiction
  | false =>
    have metered := h.metered calls
    generalize Remote.program d a j f = m at metered path ⊢
    cases metered with
    | returned _ _ bill =>
      obtain ⟨_,_,_,ran⟩ := bill
      have observed : o.observed = [] := by
        have eq := Option.some.inj (actual.symm.trans (ran f.gas))
        rw [eq]; split <;> rfl
      cases tr with
      | nil => exact ⟨[],r,path,output,change,by rw [observed]; exact .done⟩
      | cons => contradiction
    | rejected | explained => cases tr <;> simp [DSL.Fixed.Flow.replay] at path
    | staticViolation _ _ ex =>
      cases Option.some.inj (actual.symm.trans ex)
      contradiction

end Calls

/-- A client with mixed read providers can recover the actual transcript
without assuming anything about the providers' return values. -/
def BoundReads (rt : Bytes) (router : Bucket.Plan) (ds : List (Endpoint σ))
    (groups : List (Group σ)) (encode : σ → List Nat) (ready : σ → Storage.State → Prop)
    (hs : List Header) (targets : σ → List Nat) : Prop :=
  ∀ d ∈ ds, NoSends d →
    ∀ ⦃j : State⦄ ⦃a⦄ ⦃f : World.Frame⦄ ⦃o b⦄, j.ledger.code f.codeAt = rt →
    f.codeAt = f.owner → ready a (project j f.owner) →
    StrictStep router ds groups encode j a f o b → Hit f d → o.exit.success = true →
    ∃ tr r, (Remote.program d a j f).replay tr = some (.success r) ∧
      o.exit = .returned (payload r.values) ∧
      Applied encode (project j f.owner) r.state (project o.pending f.owner) ∧
      ((∀ x y, encode x = encode y → x = y) → b = r.state) ∧
      Calls.RawReads j f hs (targets a) o.observed [] tr

theorem Certified.reads
    (certified : Certified init rt plan ctor encode inv router events ds groups ready)
    (uses : FixedPeers targets ds ∧ Interfaces hs ds) :
    BoundReads rt router ds groups encode ready hs targets := by
  intro d mem silent j a f o b image direct start step hit success
  have actual := step.actual
  have native : World.Calls.precompile f.codeAt = false := by
    cases h : World.Calls.precompile f.codeAt
    · rfl
    · simp [World.Execution.run,h] at actual
  cases step.step with
  | abort failed _ => simp [failed] at success
  | @commit e member tag free allow tr r path output change _ =>
    have eq := certified.runtime.unique member mem (tag.symm.trans hit)
    subst e
    obtain ⟨_,_,_,checked⟩ := certified.runtime.checked certified.supplied image native
      direct start free mem hit allow
    have access : (Remote.program d a j f).Requests (Calls.AllowedRead hs (targets a)) :=
      (uses.1.interfaces uses.2 d mem a (Surface.message j f)
        (Surface.params d.header (World.Pure.input f))).both (silent a _ _)
    obtain ⟨tr',r',replay,ex,post,observed⟩ :=
      Calls.checkedReplay checked actual access success path output change
    exact ⟨tr',r',replay,ex,post,fun inj => Calls.same inj certified.width change post, observed⟩

/-- Read every requested key from a single ledger at entry. The key set is
computed from the actual transcript. The caller need not assume a response,
storage separation, or a price for external requests. -/
def BoundTokenValues (rt : Bytes) (router : Bucket.Plan) (ds : List (Endpoint σ))
    (groups : List (Group σ)) (encode : σ → List Nat) (ready : σ → Storage.State → Prop)
    (hs : List Header) (targets : σ → List Nat) : Prop :=
  ∀ d ∈ ds, NoSends d →
    ∀ ⦃j : State⦄ ⦃a⦄ ⦃f : World.Frame⦄ ⦃o b⦄, j.ledger.code f.codeAt = rt →
    f.codeAt = f.owner → ready a (project j f.owner) →
    StrictStep router ds groups encode j a f o b → Hit f d → o.exit.success = true →
    ∃ tr r, (Remote.program d a j f).replay tr = some (.success r) ∧
      o.exit = .returned (payload r.values) ∧
      Applied encode (project j f.owner) r.state (project o.pending f.owner) ∧
      ((∀ x y, encode x = encode y → x = y) → b = r.state) ∧
      Calls.RawReads j f hs (targets a) o.observed [] tr ∧
      ∀ book, Calls.Ready (Calls.listed (targets a)) (Calls.readKeys tr) f.owner j book →
        Calls.TokenReads j f hs (targets a) o.observed book [] tr ∧
        ∀ ⦃req n⦄, (req,.returned [n]) ∈ tr →
          ∃ target : World.Address, req.target = target.val ∧
            Calls.readValue req (book target) = some n

theorem Certified.tokenValues
    (certified : Certified init rt plan ctor encode inv router events ds groups ready)
    (effects : TokenPeer.Effects hs Token.code)
    (uses : FixedPeers targets ds ∧ Interfaces hs ds) :
    BoundTokenValues rt router ds groups encode ready hs targets := by
  intro d mem silent j a f o b image direct start step hit success
  obtain ⟨tr,r,replay,ex,post,same,observed⟩ :=
    certified.reads uses d mem silent image direct start step hit success
  refine ⟨tr,r,replay,ex,post,same,observed,?_⟩
  intro book initial
  have tokens := Calls.Reads.tokens observed effects initial
  exact ⟨tokens,fun _ _ got => Calls.Reads.value tokens got⟩

end FormalEVM.IR.Auto.Batch.Timed
