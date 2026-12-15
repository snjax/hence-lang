import FormalEVM.IR.Auto.Remote.Sequence.LocalBound
import FormalEVM.IR.Auto.Batch.ReadPlan

/-! Backward funding for a lifted chain of ERC-20 getters and transfers.
    The logical prediction advances each token book immediately. The checker
    recovers that book from the actual child execution before proceeding. -/
namespace FormalEVM.IR.Auto.Batch.Timed.Calls
open EVM World.Execution DSL.Fixed FrameProof
open FrameProof.Remote (Point payment fund calldata)
open FrameProof.Remote.Sequence (Trace Kind)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

private def live : Trace → Bool
  | .revert => false
  | _ => true

private def exits (tr : Trace) := tr.frontier.filter live

private def lastExit : List Trace → Option Nat
  | [.done] => some 104
  | _ => none

private def nextMove : List Trace → Option (AbiCall.Ack × Trace)
  | [.move mode _ _ tail] => some (mode,tail)
  | _ => none

private def nextQuery : List Trace → Option (StaticRead.Resume × Trace)
  | [.invoke _ ret tail] => some (.jump ret,tail)
  | [.direct _ tail] => some (.direct 0 false,tail)
  | _ => none

/-- Each stretch has one possible continuation besides rejection. Its
    estimated price covers every branch, including the rejected ones.
    The lock release and STOP are priced at the last stretch. -/
def movePlan : List Header → Trace → Option (List FuelStep)
  | [], tr => do
    let n ← tr.localLimit
    let k ← lastExit (exits tr)
    return [.localPath (n+k) (n+k)]
  | h::hs, tr => do
    let n ← tr.localLimit
    if h.view then
      let (resume,tail) ← nextQuery (exits tr)
      let rest ← movePlan hs tail
      return .localPath n n :: .read h resume :: rest
    else
      let (mode,tail) ← nextMove (exits tr)
      let rest ← movePlan hs tail
      return .localPath n n :: .move h mode :: rest

def moveEstimate (methods : List Header) (tr : Trace) :=
  (movePlan methods tr).bind (fun steps => estimate steps)

variable {σ : Type} {j entry : State} {f : World.Frame}
  {Q : Remote.Postcondition σ} {pc d ret : Nat} {xs ws scratch : List Nat}
  {t : Storage.State} {prog : DSL.Fixed.Flow (DSL.Fixed.Result σ)} {tr : Trace}
  {r : DSL.Fixed.Result σ} {p : Process} {target : World.Address}
  {budget : Nat} {methods : List Header} {book : Books} {peers : Peers} {keys : Keys}
  {req : Request} {mode : AbiCall.Ack} {m : Token.Method} {post : DSL.State}

/-- The requested method is enabled on this book, with the supplied key
    scope. All facts here are about the DSL or addresses, independent of
    bytecode execution and available gas. -/
structure Planned (peers : Peers) (keys : Keys) (owner : World.Address)
    (book : Books) (req : Request) (target : World.Address)
    (m : Token.Method) (post : DSL.State) : Prop where
  address : req.target = target.val
  listed : peers target
  method : IsTransferMethod m
  tag : req.method = TokenPeer.interface m
  scope : ∀ i (e : Storage.Env), Token.arguments m i = req.args → e.caller = owner.val →
    Token.Covers (keys target) i e m
  step : ∃ effects, DSL.Examples.Token.admits (Token.method m).name
    {args := req.args, sender := owner.val, read := book target} []
    {result := .success 1,trace := effects} post

inductive PredictedMoves (peers : Peers) (keys : Keys) (owner : World.Address)
    (out : DSL.Fixed.Result σ) :
    Books → DSL.Fixed.Flow (DSL.Fixed.Result σ) → List Header → Prop where
  | done {book : Books} : PredictedMoves peers keys owner out book (.done out) []
  | query {book : Books} {req : Request} {target : World.Address} {n : Nat}
      {k : Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)} {rest : List Header}
      (addr : req.target = target.val) (listed : peers target)
      (isView : req.method.view = true) (supported : TokenPeer.supports [req.method] = true)
      (seen : ∀ cell ∈ readCells req, keys target cell)
      (read : readValue req (book target) = some n)
      (tail : PredictedMoves peers keys owner out book (k (.returned [n])) rest) :
      PredictedMoves peers keys owner out book (.call req k) (req.method::rest)
  | send {book : Books} {req : Request} {target : World.Address} {m : Token.Method}
      {post : DSL.State} {k : Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)} {rest : List Header}
      (step : Planned peers keys owner book req target m post)
      (tail : PredictedMoves peers keys owner out (put book target post) (k (.returned [1])) rest) :
      PredictedMoves peers keys owner out book (.call req k) (req.method::rest)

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

private theorem atMove
    (ready : Remote.Ready j f true) (initial : Ready peers keys f.owner j book)
    (depth : j.depth + 1 ≤ 1024) (sender : f.owner.val ≠ 0)
    (step : Planned peers keys f.owner book req target m post)
    (pt : Point j f true pc (Remote.Token.stack req mode ret xs) (Remote.Token.words req scratch) t p)
    (abi : Remote.Token.valid req = true)
    (ok : Remote.Token.check mode (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc d ret = true)
    (room : (mode.rest req.target ret xs).length ≤ 1017)
    (next : ∀ k, Remote.Ready k f true → Ready peers keys f.owner k (put book target post) →
      k.depth + 1 ≤ 1024 → k.ledger.code f.codeAt = j.ledger.code f.codeAt → context k f = context j f →
      ∀ v u, u.current = t.current → u.logs = k.ledger.state.logs →
      ∀ q, Point k f true ret xs (v::(req.args++scratch)) u q →
      Remote.Reserve.Runs (payment entry q) budget (Returned Q r)) :
    Remote.Reserve.Runs (payment entry p) (moveBudget mode budget) (Returned Q r) := by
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
  obtain ⟨locked,_,gate⟩ := (pt.fund g).protected ready rfl
  have ans := site'.answer gate locked step.address ⟨paid.paid,paid.depth⟩ paid.ran paid.allowed paid.budget
  obtain ⟨ready',img,ctx,slots,pt'⟩ := Remote.Sequence.rebase (pt.fund g) ready ans
  exact next _ ready' (step.advance (p:=fund p g) before pt.owner rw abi paid) depth img ctx _ _ slots
    (by simp [Kind.after,writeTransient,project,ans.pending]) _ pt'

private theorem liveExit {edge : Trace} (mem : edge ∈ tr.frontier)
    (model : Remote.Sequence.Models j f Q edge xs t ws prog) (pr : prog ≠ .fail) :
    edge ∈ exits tr := by
  refine List.mem_filter.mpr ⟨mem,?_⟩
  cases edge <;> try rfl
  unfold Remote.Sequence.Models at model
  rw [Trace.eval] at model
  exact absurd model.2 pr

private theorem finishRuns (ready : Remote.Ready j f true)
    (edge : tr.AtEdge j f Q (.done r) p) (fee : lastExit (exits tr) = some budget) :
    Remote.Reserve.Runs (payment entry p) budget (Returned Q r) := by
  obtain ⟨edge,mem,pc,xs,ws,t,ok,model,pt,_⟩ := edge
  have mem := liveExit mem model (fun h => nomatch h)
  unfold lastExit at fee
  split at fee <;> try contradiction
  next eq =>
    rw [eq,List.mem_singleton] at mem
    subst edge
    cases Option.some.inj fee
    simp only [Trace.check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    unfold Remote.Sequence.Models at model
    rw [Trace.eval] at model
    split at model <;> try contradiction
    next room =>
      rw [pt.billDone entry ready ⟨ok.1,ok.2.1,ok.2.2.1⟩ ok.2.2.2 room]
      exact Remote.Reserve.Runs.returned (fun _ => ⟨t,_,rfl,model.2⟩)

private theorem runMoves {steps : List FuelStep}
    (ready : Remote.Ready j f true) (initial : Ready peers keys f.owner j book)
    (depth : j.depth + 1 ≤ 1024) (sender : f.owner.val ≠ 0)
    (prediction : PredictedMoves peers keys f.owner r book prog methods)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (model : Remote.Sequence.Models j f Q tr xs t ws prog)
    (pt : Point j f true pc xs ws t p) (plan : movePlan methods tr = some steps) :
    Remote.Reserve.Runs (payment entry p) (steps.foldr FuelStep.before 0) (Returned Q r) := by
  induction prediction generalizing j steps tr pc xs t ws p with
  | done =>
    simp only [movePlan,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at plan
    obtain ⟨n,nval,k,hk,rfl⟩ := plan
    exact (tr.runs ready ok model nval pt (by intro h;contradiction)
      (fun _ edge => finishRuns ready edge hk)).weaken
        (by simp [FuelStep.before,Remote.Reserve.localCost])
  | @query book req target n k headers addr listed isView supported seen read tail ih =>
    have effects := TokenPeer.effects supported
    have member : req.method ∈ [req.method] := by simp
    simp only [movePlan,isView,ite_true,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at plan
    obtain ⟨price,localEq,⟨resume,more⟩,call,rest,tailPlan,rfl⟩ := plan
    refine (tr.runs (budget:=queryBudget req.method resume (rest.foldr FuelStep.before 0))
      ready ok model localEq pt (by intro h; contradiction) ?_).weaken (by simp [FuelStep.before,Remote.Reserve.localCost])
    intro q edge
    obtain ⟨edge,mem,pc',stack,memory,u,guard,body,point,staged⟩ := edge
    have mem := liveExit mem body (fun h => nomatch h)
    unfold nextQuery at call
    split at call <;> try contradiction
    · next d ret suffix eq =>
        rw [eq,List.mem_singleton] at mem
        subst edge
        obtain ⟨er,et⟩ := Prod.mk.inj (Option.some.inj call)
        subst more resume
        obtain ⟨check,last⟩ := Bool.and_eq_true_iff.mp guard
        unfold Remote.Sequence.Models at body; rw [Trace.eval] at body
        obtain ⟨_,abi,stk,mem,room,_,_,cont⟩ := body
        rw [stk,mem] at point
        exact atRead (ret:=.jump ret) (d:=d)
          (xs:=stack.drop 6) (scratch:=memory.drop (req.args.length+1))
          ready effects initial depth addr listed member seen read point staged abi check True.intro room
          (fun small warm _ subPt _ => ih ready initial depth last (cont n small warm) subPt tailPlan)
    · next d suffix eq =>
        rw [eq,List.mem_singleton] at mem
        subst edge
        obtain ⟨er,et⟩ := Prod.mk.inj (Option.some.inj call)
        subst more resume
        obtain ⟨check,last⟩ := Bool.and_eq_true_iff.mp guard
        unfold Remote.Sequence.Models at body; rw [Trace.eval] at body
        obtain ⟨_,abi,stk,mem,room,_,_,cont⟩ := body
        rw [stk,mem] at point
        exact atRead (ret:=.direct (StaticRead.Resume.after pc' false) false)
          (d:=d)
          (xs:=stack.drop 5) (scratch:=memory.drop (req.args.length+1))
          ready effects initial depth addr listed member seen read point staged abi check (by simp [StaticRead.Resume.fits]) room
          (fun small warm _ subPt _ => ih ready initial depth last (cont n small warm) subPt tailPlan)

  | @send book req target m post k headers step tail ih =>
    have isView : req.method.view = false := by
      rw [step.tag]
      rcases step.method with rfl|rfl <;> rfl
    simp only [movePlan,isView,Bool.false_eq_true,ite_false,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at plan
    obtain ⟨price,localEq,⟨ack,more⟩,call,rest,tailPlan,rfl⟩ := plan
    refine (tr.runs (budget:=moveBudget ack (rest.foldr FuelStep.before 0))
      ready ok model localEq pt (by intro h;contradiction) ?_).weaken
      (by simp [FuelStep.before,Remote.Reserve.localCost])
    intro q edge
    obtain ⟨edge,mem,pc',stack,memory,t,guard,body,point,_⟩ := edge
    have mem := liveExit mem body (fun h => nomatch h)
    unfold nextMove at call
    split at call <;> try contradiction
    next mode d ret suffix eq =>
      rw [eq,List.mem_singleton] at mem
      subst edge
      obtain ⟨er,et⟩ := Prod.mk.inj (Option.some.inj call)
      subst more ack
      obtain ⟨check,last⟩ := Bool.and_eq_true_iff.mp guard
      unfold Remote.Sequence.Models at body
      rw [Trace.eval] at body
      obtain ⟨_,abi,stk,mem,room,_,cont⟩ := body
      rw [stk,mem] at point
      refine atMove (mode:=mode) (d:=d) (ret:=ret) (xs:=stack.drop mode.consumed)
        (scratch:=memory.drop (req.args.length+1)) ready initial depth sender step point abi check room ?_
      intro j' ready' tokens fits img ctx v u cur logs _ point'
      refine ih ready' tokens fits (by rw [img]; exact last) ?_ point' tailPlan
      unfold Remote.Sequence.Models
      rw [ctx,←logs]
      have eq : {t with warm:=u.warm,refund:=u.refund,logs:=u.logs} = u := by
        cases u;cases t;simp only [Storage.State.mk.injEq,and_true];exact cur.symm
      simpa only [eq] using cont j'.ledger.state.timestamp.val v u.warm u.refund u.logs

/-- The computed bound covers every local segment, nested token invocation
    and response guard up to and including release and STOP. The entry point
    is after acquisition of the lock; the enclosing dispatch is separate.
    The prediction follows only DSL transitions on the initial books. -/
theorem moveEstimateRuns
    (ready : Remote.Ready j f true) (initial : Ready peers keys f.owner j book)
    (depth : j.depth + 1 ≤ 1024) (sender : f.owner.val ≠ 0)
    (prediction : PredictedMoves peers keys f.owner r book prog methods)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (model : Remote.Sequence.Models j f Q tr xs t ws prog)
    (pt : Point j f true pc xs ws t p) (computed : moveEstimate methods tr = some budget) :
    Remote.Reserve.Runs (payment j p) budget (Returned Q r) := by
  obtain ⟨steps,plan,h⟩ := Option.bind_eq_some_iff.mp computed
  exact estimate_runs h (runMoves ready initial depth sender prediction ok model pt plan)

end FormalEVM.IR.Auto.Batch.Timed.Calls
