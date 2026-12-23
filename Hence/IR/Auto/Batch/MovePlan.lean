import Hence.IR.Auto.Batch.MoveCost

/-! Backward funding for a lifted chain of ERC-20 getters and transfers.
    The logical prediction advances each token book immediately. The checker
    recovers that book from the actual child execution before proceeding. -/
namespace Hence.IR.Auto.Batch.Timed.Calls
open EVM World.Execution DSL.Fixed FrameProof
open FrameProof.Remote (Point payment fund calldata)
open FrameProof.Remote.Sequence (Trace Kind)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {σ : Type} {j entry : State} {f : World.Frame}
  {Q : Remote.Postcondition σ} {pc d ret : Nat} {xs ws scratch : List Nat}
  {t : Storage.State} {prog : DSL.Fixed.Flow (DSL.Fixed.Result σ)} {tr : Trace}
  {r : DSL.Fixed.Result σ} {p : Process} {target : World.Address}
  {budget : Nat} {methods : List Header} {book : Books} {peers : Peers} {keys : Keys}
  {req : Request} {mode : AbiCall.Ack} {m : Token.Method} {post : DSL.State}

/-- Shared address, method and key obligations for both outcomes.
    A rejection still has to come from the actual installed token. -/
structure Addressed (peers : Peers) (keys : Keys) (owner : World.Address)
    (req : Request) (target : World.Address)
    (m : Token.Method) : Prop where
  address : req.target = target.val
  listed : peers target
  method : IsTransferMethod m
  tag : req.method = TokenPeer.interface m
  scope : ∀ i (e : Storage.Env), Token.arguments m i = req.args → e.caller = owner.val →
    Token.Covers (keys target) i e m

/-- The requested method is enabled on this book, with the supplied key
    scope. All facts here are about the DSL or addresses, independent of
    bytecode execution and available gas. -/
structure Planned (peers : Peers) (keys : Keys) (owner : World.Address)
    (book : Books) (req : Request) (target : World.Address)
    (m : Token.Method) (post : DSL.State) : Prop extends Addressed peers keys owner req target m where
  step : ∃ effects, DSL.Examples.Token.admits (Token.method m).name
    {args := req.args, sender := owner.val, read := book target} []
    {result := .success 1,trace := effects} post

inductive PredictedMoves (peers : Peers) (keys : Keys) (owner : World.Address) :
    Disposition σ → Books → DSL.Fixed.Flow (DSL.Fixed.Result σ) → List Header → Prop where
  | done {r : DSL.Fixed.Result σ} {book : Books} : PredictedMoves peers keys owner (.done r) book (.done r) []
  | fail {book : Books} : PredictedMoves peers keys owner (.denied []) book .fail []
  | reason {msg : Reason} {book : Books} : PredictedMoves peers keys owner (.denied msg.encode) book (.reason msg) []
  | query {out : Disposition σ} {book : Books} {req : Request} {target : World.Address} {n : Nat}
      {k : Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)} {rest : List Header}
      (addr : req.target = target.val) (listed : peers target)
      (isView : req.method.view = true) (supported : TokenPeer.supports [req.method] = true)
      (seen : ∀ cell ∈ readCells req, keys target cell)
      (read : readValue req (book target) = some n)
      (tail : PredictedMoves peers keys owner out book (k (.returned [n])) rest) :
      PredictedMoves peers keys owner out book (.call req k) (req.method::rest)
  | send {out : Disposition σ} {book : Books} {req : Request} {target : World.Address} {m : Token.Method}
      {post : DSL.State} {k : Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)} {rest : List Header}
      (step : Planned peers keys owner book req target m post)
      (tail : PredictedMoves peers keys owner out (put book target post) (k (.returned [1])) rest) :
      PredictedMoves peers keys owner out book (.call req k) (req.method::rest)
  | blocked {book : Books} {req : Request} {target : World.Address} {m : Token.Method}
      {k : Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)} {rest : List Header}
      (step : Addressed peers keys owner req target m)
      (disabled : ¬ Eligible m owner req.args (book target)) :
      PredictedMoves peers keys owner (.denied []) book (.call req k) (req.method::rest)

theorem Addressed.declined {peers : Peers} {keys : Keys} {book : Books} {m : Token.Method}
    (step : Addressed peers keys f.owner req target m)
    (disabled : ¬ Eligible m f.owner req.args (book target))
    (initial : Ready peers keys f.owner j book) (depth : j.depth + 1 ≤ 1024) :
    Declined j f req target := by
  obtain ⟨away,native,image,reach,rep⟩ := initial target step.listed
  refine ⟨step.address,depth,away,?_⟩
  intro k child frame before ro valid
  have addr : child.codeAt = target := Fin.ext (frame.target.symm.trans step.address)
  have owner := frame.direct.symm.trans addr
  have known : m ∈ TokenPeer.entries := by rcases step.method with rfl|rfl <;> decide
  obtain ⟨dec,args⟩ := TokenPeer.decode known step.tag frame valid
  have sender : (context k child).caller = f.owner.val := congrArg Fin.val frame.sender
  have config : Token.External.Configured (keys target) (book target) k child := by
    refine ⟨by rw [addr];exact native,?_,reach,?_,?_⟩
    · rw [frame.imagesEq,addr,image]; exact Token.External.standard
    · rw [owner]
      intro cell h
      unfold Token.Cell.Matches
      rw [before]
      exact rep cell h
    · intro x other;rw [←Token.unambiguous dec other]
      exact step.scope _ _ args sender
  obtain ⟨a,ran,summary⟩ := config.exec
  refine ⟨a,ran,Bool.eq_false_iff.mpr fun ok => disabled ?_⟩
  have bool : (Token.method m).output = .bool := by rcases step.method with rfl|rfl <;> rfl
  obtain ⟨effects,next,spec,_⟩ := (summary.success dec bool ok).transition
  have admits := (spec _ _).mpr ⟨rfl,rfl⟩
  have mutable : (context k child).static = false := by
    change child.readOnly = false;rw [ro,step.tag];rcases step.method with rfl|rfl <;> rfl
  rw [Token.Admits,args,sender,mutable] at admits
  exact ⟨effects,next,admits⟩

theorem Addressed.mutable {owner} (step : Addressed peers keys owner req target m) :
    req.method.view = false := by
  rw [step.tag];rcases step.method with rfl|rfl <;> rfl

/-- Turn a funded, successful child into the exact predicted state, retaining
    the identity of the physical child input in the existing payment rule. -/
private theorem Planned.advance {a : Outcome}
    (step : Planned peers keys f.owner book req target m post)
    (before : Ready peers keys f.owner (AbiCall.entry p target) book)
    (owner : p.env.owner = f.owner) (mutable : p.env.readOnly = false)
    (valid : Remote.Token.valid req = true)
    (paid : Moved p target req mode ret xs (keys target) (book target) m budget a) :
    Ready peers keys f.owner ((Kind.move mode).after j f a) (put book target post) := by
  obtain ⟨_,_,_,reach,rep⟩ := before target step.listed
  let k := AbiCall.entry p target
  let child := AbiCall.child p target (calldata req)
  have atChild : Remote.Child p.journal.ledger.code p.env.owner req k child :=
    ⟨rfl,Nat.zero_lt_succ _,paid.depth,by
      change (target == target || p.journal.warm target) = true
      simp,step.address,rfl,rfl,rfl,rfl,by
        rw [step.tag];rcases step.method with rfl | rfl <;> nofun⟩
  simp only [Remote.Token.valid,Bool.and_eq_true] at valid
  have known : m ∈ TokenPeer.entries := by rcases step.method with rfl|rfl <;> decide
  obtain ⟨dec,args⟩ := TokenPeer.decode known step.tag atChild valid.1.1.2
  have sender : (context k child).caller = f.owner.val := congrArg Fin.val owner
  obtain ⟨effects,spec⟩ := step.step
  have intended : Token.Admits m (World.Pure.input child) (context k child) (book target)
      ⟨.success 1,effects⟩ post := by
    rw [Token.Admits,args,sender,show (context k child).static = false from mutable]
    exact spec
  obtain ⟨ev,next,unique,reachable,after,logs⟩ := paid.success.transition
  have eq := ((unique _ _).mp intended).2
  subst next
  exact Ready.after (p:=p) (mode:=mode) (req:=req) (m:=m) before
    ⟨step.tag,paid.ran,dec,args,reach,rep,step.scope _ _ args sender,paid.summary,
      paid.success,reachable,after,ev,unique,logs⟩

/-- Code, depth and all unrelated persistent slots survive one isolated child. -/
structure Preserved (j : State) (owner target : World.Address) (k : State) : Prop where
  depth : k.depth = j.depth
  code : k.ledger.code = j.ledger.code
  other : ∀ x, x ≠ owner → x ≠ target → (project k x).current = (project j x).current

theorem preserved {a : Outcome} {stack : List Nat}
    (pt : Point j f true pc stack ws t p) (mode : AbiCall.Ack)
    (isolated : a.pending = patch (AbiCall.entry p target) target (project a.pending target)) :
    Preserved j f.owner target ((Kind.move mode).after j f a) := by
  refine ⟨rfl,?_,?_⟩
  · change a.pending.ledger.code = _
    rw [isolated]
    exact congrArg (fun l => l.code) pt.ledger
  · intro x away diff
    change a.pending.ledger.state.current x = _
    rw [isolated]
    change (if x = target then _ else p.journal.ledger.state.current x) = _
    rw [ite_eq_right diff,pt.ledger]
    simp [patch,Remote.base,writeTransient,project,away]

/-- An adapter must justify the actual payment at every reached site and
    provide its physical postcondition to the remaining calls. -/
def WriteRule (j : State) (f : World.Frame) (limit : Nat)
    (req : Request) (post : State → Prop) : Prop :=
  ∀ {R : Outcome → Prop} {success : Bool} {entry : State}
    {pc d ret budget : Nat} {xs scratch : List Nat} {t : Storage.State}
    {p : Process} {mode : AbiCall.Ack}, Remote.Ready j f true →
    Point j f true pc (Remote.Token.stack req mode ret xs) (Remote.Token.words req scratch) t p →
    Remote.Token.valid req = true →
    Remote.Token.check mode (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc d ret = true →
    (mode.rest req.target ret xs).length ≤ 1017 →
    (∀ k, Remote.Ready k f true → post k →
      k.ledger.code f.codeAt = j.ledger.code f.codeAt → context k f = context j f →
      ∀ v u, u.current = t.current → u.logs = k.ledger.state.logs →
      ∀ q, Point k f true ret xs (v::(req.args++scratch)) u q →
      Remote.Reserve.Runs (payment entry q) budget R success) →
    Remote.Reserve.Runs (payment entry p) (writeBill limit mode budget) R success

theorem Declined.send {entry : State} {mode : AbiCall.Ack} {ret d : Nat}
    {stack scratch : List Nat} {rate : Nat}
    (rule : Declined j f req target) (minimum : 2944 ≤ rate)
    (ready : Remote.Ready j f true) (pt : Point j f true pc xs ws t p)
    (site : Remote.Token.Site p req mode pc d ret stack scratch) :
    Remote.Reserve.Runs (payment entry p) (writeBill rate mode budget)
      (Disposition.matchesOutcome f.owner entry Q (.denied [])) false := by
  rw [Remote.Sequence.moveBill.eq entry site,show (⟨req.target,site.bound⟩ : World.Address) = target
    from Fin.ext rule.address]
  intro gas paid
  let q := Remote.fund p gas
  have dep : q.journal.depth + 1 ≤ 1024 := by change p.journal.depth + 1 ≤ _;rw [pt.depth];exact rule.depth
  have fee : AbiCall.fee q target ≤ gas := by
    have cold := Remote.Reserve.cold q target
    unfold writeBill Remote.Reserve.call at paid
    unfold AbiCall.fee; omega
  have valid := site.typed
  simp only [Remote.Token.valid,Bool.and_eq_true,Bool.not_eq_true'] at valid
  have mutable : req.method.view = p.env.readOnly := by
    rw [pt.env];exact valid.1.1.1.1.trans (ready.writable rfl).symm
  have declined := rule.reply (pt.fund gas) valid.1.1.2
  rw [mutable] at declined
  obtain ⟨a,ran,failed⟩ := declined
  change World.Execution.run (AbiCall.entry q target) (AbiCall.child q target (Remote.calldata req)) = some a at ran
  have rejects : mode.allowed a.exit = false := by simp [AbiCall.Ack.allowed,failed]
  unfold Remote.Sequence.moveBill
  dsimp only
  rw [ite_eq_right (Nat.not_lt.mpr fee),ite_eq_right (Nat.not_lt.mpr dep),ran,Option.bind_some,
    AbiCall.Ack.settle,ite_eq_right (by simp [rejects])]
  have cost : 64 * (mode.price a.exit + 5) ≤ rate := by
    apply Nat.le_trans _ minimum
    cases mode <;> simp [AbiCall.Ack.price,AbiCall.coinCost,failed]
  exact retained (target:=target) (p:=q) paid cost (Nat.le_add_right _ a.gasLeft)

inductive WriteReply (j : State) (f : World.Frame) (limit : Nat) (req : Request) :
    Disposition σ → (State → Prop) → Prop where
  | accepted {out : Disposition σ} {post : State → Prop} (rule : WriteRule j f limit req post) :
      WriteReply j f limit req out post
  | refused {target : World.Address} (rule : Declined j f req target) (enough : 2944 ≤ limit) :
      WriteReply j f limit req (.denied []) (fun _ => False)

inductive FundedCalls (f : World.Frame) (rate : Header → Nat) (limit : Nat) :
    Disposition σ → State → DSL.Fixed.Flow (DSL.Fixed.Result σ) → List Header → Prop where
  | done {r : DSL.Fixed.Result σ} {j : State} : FundedCalls f rate limit (.done r) j (.done r) []
  | fail {j : State} : FundedCalls f rate limit (.denied []) j .fail []
  | reason {msg : Reason} {j : State} : FundedCalls f rate limit (.denied msg.encode) j (.reason msg) []
  | query {out : Disposition σ} {j : State} {req : Request} {target : World.Address} {n : Nat}
      {k : Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)} {rest : List Header}
      (addr : req.target = target.val) (isView : req.method.view = true)
      {resume : Prop} (rule : ReadReply j f true rate req target out n resume)
      (tail : resume → FundedCalls f rate limit out j (k (.returned [n])) rest) :
      FundedCalls f rate limit out j (.call req k) (req.method::rest)
  | send {out : Disposition σ} {j : State} {req : Request} {post : State → Prop}
      {k : Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)} {rest : List Header}
      (isView : req.method.view = false) (rule : WriteReply j f limit req out post)
      (tail : ∀ j', post j' → FundedCalls f rate limit out j' (k (.returned [1])) rest) :
      FundedCalls f rate limit out j (.call req k) (req.method::rest)

theorem Planned.rule
    (initial : Ready peers keys f.owner j book)
    (depth : j.depth + 1 ≤ 1024) (sender : f.owner.val ≠ 0)
    (step : Planned peers keys f.owner book req target m post) :
    WriteRule j f Token.MaxGas.reserve req (fun k =>
      Preserved j f.owner target k ∧ Ready peers keys f.owner k (put book target post)) := by
  intro R success entry pc d ret budget xs scratch t p mode ready pt abi ok room next
  have before : Ready peers keys f.owner (AbiCall.entry p target) book :=
    initial.reframe (base:=Remote.base j f true) rfl rfl pt.ledger
  obtain ⟨_,native,installed,reach,rep⟩ := before target step.listed
  have rw : p.env.readOnly = false := by rw [pt.env]; exact ready.writable rfl
  have site : Remote.Token.Site p req mode pc d ret xs scratch :=
    ⟨by rw [pt.code];exact ok,abi,pt.cpu,room⟩
  have profile : Token.External.Profile (p.journal.ledger.code target) := by
    rw [show p.journal.ledger.code target = Token.code from installed]
    exact Token.External.standard
  obtain ⟨events,spec⟩ := step.step
  refine moveRuns site step.address step.method step.tag (by rw [pt.depth];exact depth)
    native profile reach rep (by rw [pt.owner];exact step.scope)
    (by rw [pt.owner];exact sender) rw (by rw [pt.owner];exact ⟨_,_,spec⟩) ?_
  intro g a paid
  have site' : Remote.Token.Site (fund p g) req mode pc d ret xs scratch :=
    ⟨site.code,site.typed,site.cpu,site.room⟩
  obtain ⟨locked,gate⟩ := (pt.fund g).protected ready rfl
  have ans := site'.answer gate locked step.address ⟨paid.paid,paid.depth⟩ paid.ran paid.allowed paid.budget
  obtain ⟨ready',img,ctx,slots,pt'⟩ := Remote.Sequence.rebase (pt.fund g) ready ans
  exact next _ ready' ⟨preserved (pt.fund g) mode paid.summary.isolated,
    step.advance (p:=fund p g) before pt.owner rw abi paid⟩ img ctx _ _ slots
    (by simp [Kind.after,writeTransient,project,ans.pending]) _ pt'

/-- A predicted call can reach neither a plain revert nor a typed revert.
    Both are still replayed against the bytes and the failure semantics. -/
private theorem liveExit {edge : Trace} {k : Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)}
    (mem : edge ∈ tr.frontier)
    (model : Remote.Sequence.Models j f Q edge xs t ws (.call req k)) :
    edge ∈ exits tr := by
  refine List.mem_filter.mpr ⟨mem,?_⟩
  cases edge <;> try rfl
  all_goals simp [Remote.Sequence.Models,Trace.eval] at model

private def boundary : Trace → Prop
  | .invoke .. | .direct .. | .move .. | .done | .reply | .revert | .reason => True
  | _ => False

private theorem atBoundary {edge : Trace} (mem : edge ∈ tr.frontier) : boundary edge := by
  induction tr <;> simp only [Trace.frontier,List.mem_cons,List.mem_append] at mem
  case branch left right => exact Or.elim mem left right
  all_goals first
    | subst edge; trivial
    | solve | apply_assumption; exact mem
    | rcases mem with rfl|mem <;> first | trivial | apply_assumption; exact mem

private theorem finishRuns (ready : Remote.Ready j f true)
    (edge : tr.AtEdge j f Q (.done r) p) :
    Remote.Reserve.Runs (payment entry p) 104 (Returned f.owner Q r) := by
  obtain ⟨edge,mem,pc,xs,ws,t,ok,model,pt,_⟩ := edge
  have valid := atBoundary mem
  have ended : edge = .done ∨ edge = .reply := by
    unfold Remote.Sequence.Models at model
    cases edge <;> try contradiction
    all_goals first | exact .inl rfl | exact .inr rfl | simp [Trace.eval] at model
  rcases ended with rfl | rfl
  · simp only [Trace.check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    unfold Remote.Sequence.Models at model
    rw [Trace.eval] at model
    split at model <;> try contradiction
    next room =>
      rw [pt.billDone entry ready ⟨ok.1,ok.2.1,ok.2.2.1⟩ (.stop ok.2.2.2) room]
      exact Remote.Reserve.Runs.returned (fun _ => ⟨t,_,rfl,congrArg Storage.State.current pt.slots,model.2⟩)
  · rcases xs with _|⟨off,_|⟨len,xs⟩⟩ <;> try contradiction
    rcases ws with _|⟨v,ws⟩ <;> try contradiction
    simp only [Trace.check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    unfold Remote.Sequence.Models at model
    rw [Trace.eval] at model
    split at model <;> try contradiction
    next h =>
      obtain ⟨rfl,rfl,room⟩ := h
      rw [pt.billDone entry ready ⟨ok.1,ok.2.1,ok.2.2.1⟩ (.word ok.2.2.2) (by simp; omega)]
      exact Remote.Reserve.Runs.returned (fun _ => ⟨t,_,rfl,congrArg Storage.State.current pt.slots,model.2⟩)

private theorem rejectRuns (edge : tr.AtEdge j f Q .fail p) :
    Remote.Reserve.Runs (payment entry p) 104 (Disposition.matchesOutcome f.owner entry Q (.denied [])) false := by
  obtain ⟨edge,mem,pc,xs,ws,t,ok,model,pt,_⟩ := edge
  have valid := atBoundary mem
  unfold Remote.Sequence.Models at model
  have denied : edge = .revert := by
    cases edge <;> try contradiction
    all_goals first | rfl | simp [Trace.eval] at model
  subst edge
  simp only [Trace.check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  rw [Trace.eval] at model
  exact (deniedRuns pt ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩ model.1).weaken (by decide)

/-- The reason payload has already been built and paid for by the local
    trace. The REVERT itself uses zero gas and restores the entry journal. -/
private theorem explainRuns {msg : Reason} (edge : tr.AtEdge j f Q (.reason msg) p) :
    Remote.Reserve.Runs (payment entry p) 104 (Disposition.matchesOutcome f.owner entry Q (.denied msg.encode)) false := by
  obtain ⟨edge,mem,pc,xs,ws,t,ok,model,pt,_⟩ := edge
  have valid := atBoundary mem
  unfold Remote.Sequence.Models at model
  have denied : edge = .reason := by
    cases edge <;> try contradiction
    all_goals first | rfl | simp [Trace.eval] at model
  subst edge
  rcases xs with _|⟨off,_|⟨len,xs⟩⟩ <;> try contradiction
  simp only [Trace.check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  rw [Trace.eval] at model
  intro gas _
  exact ⟨_,halt (halt_pure (Remote.Sequence.explainStep (pt.fund gas) ok model.1 model.2)
    (Nat.zero_le _)) entry,rfl,rfl,rfl⟩

variable {r : Disposition σ}

theorem runCalls {rate : Header → Nat} {limit : Nat}
    (ready : Remote.Ready j f true)
    (prediction : FundedCalls f rate limit r j prog methods)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (model : Remote.Sequence.Models j f Q tr xs t ws prog)
    (pt : Point j f true pc xs ws t p) (plan : CoversBy rate limit methods tr budget) :
    Remote.Reserve.Runs (payment entry p) budget (Disposition.matchesOutcome f.owner entry Q r) r.success := by
  induction prediction generalizing budget tr pc xs t ws p with
  | done =>
    obtain ⟨n,nval,limit⟩ := plan
    exact (tr.runs ready ok model nval pt (by intro h;contradiction)
      (fun _ edge => finishRuns ready edge)).weaken limit
  | fail =>
    obtain ⟨n,nval,limit⟩ := plan
    exact (tr.runs ready ok model nval pt (by intro h;contradiction)
      (fun _ edge => rejectRuns edge)).weaken limit
  | reason =>
    obtain ⟨n,nval,limit⟩ := plan
    exact (tr.runs ready ok model nval pt (by intro h;contradiction)
      (fun _ edge => explainRuns edge)).weaken limit
  | @query out j req target n k headers addr isView resumeOK rule tail ih =>
    obtain ⟨price,b,localEq,total,shared⟩ := plan
    refine (tr.runs (budget:=b) ready ok model localEq pt (by intro h; contradiction) ?_).weaken total
    intro q edge
    obtain ⟨edge,mem,pc',stack,memory,u,guard,body,point,staged⟩ := edge
    have valid := atBoundary mem
    have funds := shared _ (liveExit mem body)
    simp only [isView,↓reduceIte] at funds
    have call : ∃ resume more, nextQuery edge = some (resume,more) := by
      unfold Remote.Sequence.Models at body
      cases edge <;> try contradiction
      all_goals first | exact ⟨_,_,rfl⟩ | simp [Trace.eval,Remote.Token.valid,isView] at body
    obtain ⟨resume,more,call⟩ := call
    obtain ⟨suffixGas,limit,tailPlan⟩ := funds _ _ call
    unfold nextQuery at call
    split at call <;> try contradiction
    · next d ret suffix =>
        obtain ⟨er,et⟩ := Prod.mk.inj (Option.some.inj call)
        subst more resume
        obtain ⟨check,last⟩ := Bool.and_eq_true_iff.mp guard
        unfold Remote.Sequence.Models at body; rw [Trace.eval] at body
        obtain ⟨_,abi,stk,mem,room,_,_,cont⟩ := body
        rw [stk,mem] at point
        refine Remote.Reserve.Runs.weaken ?_ limit
        exact atReadBy (ret:=.jump ret) (d:=d)
          (xs:=stack.drop 6) (scratch:=memory.drop (req.args.length+1))
          ready addr rule point staged abi check True.intro room
          (fun resumeOK small warm _ subPt _ => ih resumeOK ready last (cont n small warm) subPt tailPlan)
    · next d suffix =>
        obtain ⟨er,et⟩ := Prod.mk.inj (Option.some.inj call)
        subst more resume
        obtain ⟨check,last⟩ := Bool.and_eq_true_iff.mp guard
        unfold Remote.Sequence.Models at body; rw [Trace.eval] at body
        obtain ⟨_,abi,stk,mem,room,_,_,cont⟩ := body
        rw [stk,mem] at point
        refine Remote.Reserve.Runs.weaken ?_ limit
        exact atReadBy (ret:=.direct (StaticRead.Resume.after pc' false) false)
          (d:=d)
          (xs:=stack.drop 5) (scratch:=memory.drop (req.args.length+1))
          ready addr rule point staged abi check (by simp [StaticRead.Resume.fits]) room
          (fun resumeOK small warm _ subPt _ => ih resumeOK ready last (cont n small warm) subPt tailPlan)

  | @send out j req post k headers isView rule tail ih =>
    obtain ⟨price,b,localEq,total,shared⟩ := plan
    refine (tr.runs (budget:=b) ready ok model localEq pt (by intro h; contradiction) ?_).weaken total
    intro q edge
    obtain ⟨edge,mem,pc',stack,memory,t,guard,body,point,_⟩ := edge
    have valid := atBoundary mem
    have funds := shared _ (liveExit mem body)
    simp only [isView,Bool.false_eq_true,↓reduceIte] at funds
    have call : ∃ ack more, nextMove edge = some (ack,more) := by
      unfold Remote.Sequence.Models at body
      cases edge <;> try contradiction
      all_goals first | exact ⟨_,_,rfl⟩ | simp [Trace.eval,Remote.readOK,isView] at body
    obtain ⟨ack,more,call⟩ := call
    obtain ⟨suffixGas,limit,tailPlan⟩ := funds _ _ call
    unfold nextMove at call
    split at call <;> try contradiction
    next mode d ret suffix =>
      obtain ⟨er,et⟩ := Prod.mk.inj (Option.some.inj call)
      subst more ack
      obtain ⟨check,last⟩ := Bool.and_eq_true_iff.mp guard
      unfold Remote.Sequence.Models at body
      rw [Trace.eval] at body
      obtain ⟨_,abi,stk,mem,room,_,cont⟩ := body
      rw [stk,mem] at point
      refine Remote.Reserve.Runs.weaken ?_ limit
      cases rule with
      | refused declined enough =>
        exact declined.send (mode:=mode) (ret:=ret) (stack:=stack.drop mode.consumed)
          (scratch:=memory.drop (req.args.length+1)) (d:=d) enough ready point
          ⟨by rw [point.code];exact check,abi,point.cpu,room⟩
      | accepted rule =>
        refine rule (mode:=mode) (d:=d) (ret:=ret) (xs:=stack.drop mode.consumed)
          (scratch:=memory.drop (req.args.length+1)) ready point abi check room ?_
        intro j' ready' tokens img ctx v u cur logs _ point'
        refine ih j' tokens ready' (by rw [img]; exact last) ?_ point' tailPlan
        unfold Remote.Sequence.Models
        rw [ctx,←logs]
        have eq : {t with warm:=u.warm,refund:=u.refund,logs:=u.logs} = u := by
          cases u;cases t;simp only [Storage.State.mk.injEq,and_true];exact cur.symm
        simpa only [eq] using cont j'.ledger.state.timestamp.val v u.warm u.refund u.logs

theorem runMoves
    (ready : Remote.Ready j f true) (initial : Ready peers keys f.owner j book)
    (depth : j.depth + 1 ≤ 1024) (sender : f.owner.val ≠ 0)
    (prediction : PredictedMoves peers keys f.owner r book prog methods)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (model : Remote.Sequence.Models j f Q tr xs t ws prog)
    (pt : Point j f true pc xs ws t p) (plan : Covers methods tr budget) :
    Remote.Reserve.Runs (payment entry p) budget (Disposition.matchesOutcome f.owner entry Q r) r.success := by
  suffices funded : FundedCalls f queryCost Token.MaxGas.reserve r j prog methods from
    runCalls ready funded ok model pt plan
  clear ok model pt plan ready
  induction prediction generalizing j with
  | done => exact .done
  | fail => exact .fail
  | reason => exact .reason
  | @query out book req target n k headers addr listed isView supported seen read tail ih =>
    exact .query addr isView
      (.word (tokenRule (TokenPeer.effects supported) initial depth listed (by simp) seen read))
      (fun _ => ih initial depth)
  | blocked step disabled =>
    exact .send step.mutable (.refused (step.declined disabled initial depth) (by decide))
      (fun _ h => False.elim h)
  | @send out book req target m post k headers step tail ih =>
    refine .send step.toAddressed.mutable (.accepted (step.rule initial depth sender)) ?_
    intro j' h
    exact ih h.2 (by rw [h.1.depth];exact depth)

/-- The computed bound covers every local segment, nested token invocation
    and response guard up to the return or client rejection. The entry
    point is after lock acquisition. The enclosing dispatch is separate.
    The prediction follows only DSL transitions on the initial books. -/
theorem moveEstimateRuns
    (ready : Remote.Ready j f true) (initial : Ready peers keys f.owner j book)
    (depth : j.depth + 1 ≤ 1024) (sender : f.owner.val ≠ 0)
    (prediction : PredictedMoves peers keys f.owner r book prog methods)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (model : Remote.Sequence.Models j f Q tr xs t ws prog)
    (pt : Point j f true pc xs ws t p) (computed : moveEstimate methods tr = some budget) :
    Remote.Reserve.Runs (payment j p) budget (Disposition.matchesOutcome f.owner j Q r) r.success := by
  exact runMoves ready initial depth sender prediction ok model pt (orderedMoves.sound computed)

end Hence.IR.Auto.Batch.Timed.Calls
