import FormalEVM.IR.Auto.Remote.LocalBound
import FormalEVM.IR.Auto.Batch.TokenPlan

/-! Static derivation of gas plans for lifted ERC-20 read chains.
    Prices are derived from checked stretches, the actual ABI and the
    guard shape. No local prices or child gas assumptions are inputs. -/
namespace FormalEVM.IR.Auto.Batch.Timed.Calls
open EVM World.Execution DSL.Fixed FrameProof
open FrameProof.Remote (Point Staged payment Trace)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

private def continues : Trace → Bool
  | .revert => false
  | _ => true

/-- Exclude only terminal rejections. These still contribute to the maximum
    local price. The checked model below proves them inconsistent with any
    successful DSL prediction. In particular this supports address guards. -/
private def boundaries (tr : Trace) := tr.frontier.filter continues

private def terminal : Trace → Option Nat
  | .reply => some 0
  | .done => some 104
  | _ => none

/-- The direct guard cost is independent of its entry PC. The proof below
    uses the real resume PC checked by `Trace.check` in either case. -/
private def nextRead : Trace → Option (StaticRead.Resume × Trace)
  | .invoke _ ret tail => some (.jump ret,tail)
  | .direct _ short tail => some (.direct 0 short,tail)
  | _ => none

/-- Different local paths may feed the same remaining call schedule.
    No live continuation is dropped when their plans disagree. -/
def readPlanWith (before : FuelStep → Nat → Nat) : List Header → Trace → Option (List FuelStep)
  | [], tr => do
    let n ← tr.localLimit
    let k ← commonPlan (boundaries tr) terminal
    return [.localPath (n+k) (n+k)]
  | h::hs, tr => do
    let n ← tr.localLimit
    let (ret,rest) ← Branch.highest before (planAfter nextRead (readPlanWith before hs)) (boundaries tr)
    return .localPath n n :: .read h ret :: rest

def readPlan := readPlanWith FuelStep.before

def readEstimate (methods : List Header) (tr : Trace) :=
  (readPlan methods tr).bind (fun steps => estimate steps)

/-- A peer-specific tariff enters only at the checked read boundary.
The local route and EIP-150 accounting are shared with ERC-20 calls. -/
def beforeRead (rate : Header → Nat) : FuelStep → Nat → Nat
  | .read h ret => Remote.Reserve.call 2602 (rate h) (rate h) ret.cost
  | op => op.before

theorem beforeRead_token : beforeRead queryCost = FuelStep.before := by
  funext step
  cases step <;> rfl

def priceSchedule (rate : Header → Nat) (methods : List Header) (tr : Trace) :=
  (readPlanWith (beforeRead rate) methods tr).map (fun steps => steps.foldr (beforeRead rate) 0)

variable {σ : Type} {j : State} {f : World.Frame} {held : Bool}
  {Q : Remote.Postcondition σ} {pc : Nat} {xs ws : List Nat}
  {t : Storage.State} {prog : DSL.Fixed.Flow (DSL.Fixed.Result σ)} {tr : Trace}
  {r : DSL.Fixed.Result σ} {p : Process} {target : World.Address}
  {budget : Nat} {hs methods : List Header} {book : Books} {peers : Peers} {keys : Keys}
  {req : Request} {n : Nat}

/-- A purely specification-side path. Each word is obtained by evaluating
    the token getter in the initial book. Only the observed keys need a
    representation. There are no assumptions about EVM success or gas. -/
inductive PredictedReads (hs : List Header) (peers : Peers) (keys : Keys) (book : Books)
    (out : DSL.Fixed.Result σ) :
    DSL.Fixed.Flow (DSL.Fixed.Result σ) → List Header → Prop where
  | done : PredictedReads hs peers keys book out (.done out) []
  | query {req : Request} {target : World.Address} {n : Nat}
      {k : Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)} {rest : List Header}
      (addr : req.target = target.val) (listed : peers target) (member : req.method ∈ hs)
      (seen : ∀ cell ∈ readCells req, keys target cell)
      (read : readValue req (book target) = some n)
      (tail : PredictedReads hs peers keys book out (k (.returned [n])) rest) :
      PredictedReads hs peers keys book out (.call req k) (req.method::rest)

def Returned (Q : Remote.Postcondition σ) (r : DSL.Fixed.Result σ) (o : Outcome) :=
  ∃ t raw, o.exit = .returned raw ∧ Q r t raw

private theorem memberOfBoundary {edge : Trace} (mem : edge ∈ tr.frontier)
    (model : Remote.Models j f held Q edge xs t ws prog) (pr : prog ≠ .fail) :
    edge ∈ boundaries tr := by
  refine List.mem_filter.mpr ⟨mem,?_⟩
  cases edge <;> try rfl
  unfold Remote.Models at model
  rw [Trace.eval] at model
  exact absurd model.2 pr

private theorem lastRuns (ready : Remote.Ready j f held)
    (edge : tr.AtEdge j f held Q (.done r) p) (fee : commonPlan (boundaries tr) terminal = some budget) :
    Remote.Reserve.Runs (payment j p) budget (Returned Q r) := by
  obtain ⟨edge,mem,pc,xs,ws,t,ok,model,pt,_⟩ := edge
  have mem := memberOfBoundary mem model (fun h => nomatch h)
  unfold Remote.Models at model
  have fee := commonPlan_at fee mem
  unfold terminal at fee
  split at fee <;> try contradiction
  · next eq =>
      cases Option.some.inj fee
      rcases xs with _|⟨a,_|⟨b,xs⟩⟩ <;> try contradiction
      rcases ws with _|⟨v,ws⟩ <;> try contradiction
      simp only [Trace.check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
      rw [Trace.eval] at model
      split at model <;> try contradiction
      next h =>
        obtain ⟨rfl,rfl,rfl⟩ := h
        exact fun gas _ => ⟨_,halt (halt_pure ((pt.fund gas).replyStep ok) (Nat.zero_le _)) j,
          rfl,t,_,rfl,model⟩
  · next eq =>
      cases Option.some.inj fee
      simp only [Trace.check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
      rw [Trace.eval] at model
      split at model <;> try contradiction
      next h =>
        obtain ⟨rfl,room⟩ := h
        rw [pt.billDone j ready ⟨ok.1,ok.2.1,ok.2.2.1⟩ (.stop ok.2.2.2) room]
        exact Remote.Reserve.Runs.returned (fun _ => ⟨t,_,rfl,model⟩)

/-- The peer adapter must derive the actual EVM return bytes and remaining
gas at every admissible checkpoint, for every budget above its tariff. -/
def ReadRule (j : State) (f : World.Frame) (held : Bool) (rate : Header → Nat)
    (req : Request) (target : World.Address) (n : Nat) : Prop :=
  ∀ {p : Process} {pc : Nat} {stack ws : List Nat} {t : Storage.State}
    {ret : StaticRead.Resume} {xs : List Nat} {gas reserve : Nat},
    Point j f held pc stack ws t p → Remote.Checkpoint j f held p target req ret xs →
    Remote.Reserve.call 2602 (rate req.method) (rate req.method) ret.cost reserve ≤ gas →
    ∃ a, Remote.Continued (Remote.fund p gas) target req ret xs a ∧
      n < 2^256 ∧ a.exit = .returned (write 32 n) ∧
      reserve ≤ (Remote.resumed (Remote.fund p gas) target req ret xs a).env.gas

inductive FundedReads (j : State) (f : World.Frame) (held : Bool) (rate : Header → Nat)
    (out : DSL.Fixed.Result σ) :
    DSL.Fixed.Flow (DSL.Fixed.Result σ) → List Header → Prop where
  | done : FundedReads j f held rate out (.done out) []
  | query {req : Request} {target : World.Address} {n : Nat}
      {k : Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)} {rest : List Header}
      (addr : req.target = target.val) (rule : ReadRule j f held rate req target n)
      (tail : FundedReads j f held rate out (k (.returned [n])) rest) :
      FundedReads j f held rate out (.call req k) (req.method::rest)

theorem tokenRule (effects : TokenPeer.Effects hs Token.code)
    (initial : Ready peers keys f.owner j book) (depth : j.depth + 1 ≤ 1024)
    (listed : peers target) (member : req.method ∈ hs)
    (seen : ∀ cell ∈ readCells req, keys target cell)
    (read : readValue req (book target) = some n) : ReadRule j f held queryCost req target n := by
  intro p pc stack ws t ret xs gas reserve pt point paid
  obtain ⟨other,native,loaded,reach,rep⟩ := initial target listed
  have code : p.journal.ledger.code target = Token.code := by
    rw [pt.ledger]; cases held <;> exact loaded
  have before : Token.Represents (keys target) (project p.journal target) (book target) := by
    intro cell mem
    change p.journal.ledger.state.current target cell.slot = _
    rw [pt.ledger]
    cases held <;> simpa [patch,Remote.base,writeTransient,other,project,Token.Cell.Matches] using rep cell mem
  obtain ⟨a,m,ans,_⟩ := queryFunded effects member point depth native code reach before seen
    (show queryBudget req.method ret reserve ≤ gas from paid)
  have same : m = n := Option.some.inj (ans.read.symm.trans read)
  subst m
  exact ⟨a,ans.toContinued,ans.fits,ans.returned,ans.remaining⟩

theorem PredictedReads.funded (prediction : PredictedReads hs peers keys book r prog methods)
    (effects : TokenPeer.Effects hs Token.code)
    (initial : Ready peers keys f.owner j book) (depth : j.depth + 1 ≤ 1024) :
    FundedReads j f held queryCost r prog methods := by
  induction prediction with
  | done => exact .done
  | query addr listed member seen read _ ih =>
    exact .query addr (tokenRule effects initial depth listed member seen read) ih

theorem atReadBy {rate : Header → Nat} {entry : State} {ret : StaticRead.Resume} {d : Nat}
    {scratch : List Nat}
    (ready : Remote.Ready j f held) (address : req.target = target.val)
    (rule : ReadRule j f held rate req target n)
    (pt : Point j f held pc (Remote.argsFor req ret xs) (Remote.encoded req ++ scratch) t p)
    (stage : Staged j held p) (abi : Remote.readOK req)
    (ok : Remote.checkedRead (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc d ret = true)
    (small : ret.fits (32 * (Remote.encoded req ++ scratch).length)) (room : xs.length ≤ 1017)
    (next : n < 2^256 → ∀ warm q,
      Point j f held ret.pc (ret.stack n xs) (n::(req.args++scratch)) {t with warm} q →
      Staged j held q → Remote.Reserve.Runs (payment entry q) budget (Returned Q r)) :
    Remote.Reserve.Runs (payment entry p) (Remote.Reserve.call 2602 (rate req.method) (rate req.method) ret.cost budget) (Returned Q r) := by
  have eq : target = ⟨req.target,abi.2.2.2⟩ := Fin.ext address.symm
  obtain ⟨instructions,guard⟩ := Bool.and_eq_true_iff.mp ok
  have point : Remote.Checkpoint j f held p target req ret xs := by
    refine ⟨abi,address,pt.env,pt.depth,?_,?_,?_,d,?_⟩
    · split
      next acquired => rw [←pt.owner]; exact (pt.protected ready acquired).1
      next free => exact stage (Bool.eq_false_iff.mpr free)
    · rw [eq]
      exact pt.callSite instructions abi.2.2.2 room
    · rw [pt.cpu];simp only [payload_size]; exact small
    · rw [pt.code,pt.cpu]; exact guard
  intro gas paid
  obtain ⟨a,ans,fits,returned,remaining⟩ := rule pt point paid
  obtain ⟨warm,newPt,newStage⟩ := (pt.fund gas).resumed stage ans.ran ans.size
  have word : EVM.read 32 (World.Calls.data a.exit) = n := by
    rw [returned]
    exact (read_write 32 n).trans (Nat.mod_eq_of_lt (show n < 256^32 from fits))
  rw [word] at newPt newStage
  rw [point.bill entry, ans.bill]
  let q := Remote.resumed (Remote.fund p gas) target req ret xs a
  have tailRun : Remote.Reserve.Runs (payment entry q) budget (Returned Q r) := by
    unfold q Remote.resumed
    rw [word]
    exact next fits warm _ newPt newStage
  exact tailRun _ remaining

theorem atRead {entry : State} {ret : StaticRead.Resume} {d : Nat}
    {scratch : List Nat}
    (ready : Remote.Ready j f held) (effects : TokenPeer.Effects hs Token.code)
    (initial : Ready peers keys f.owner j book) (depth : j.depth + 1 ≤ 1024)
    (address : req.target = target.val) (listed : peers target) (member : req.method ∈ hs)
    (seen : ∀ cell ∈ readCells req, keys target cell)
    (read : readValue req (book target) = some n)
    (pt : Point j f held pc (Remote.argsFor req ret xs) (Remote.encoded req ++ scratch) t p)
    (stage : Staged j held p) (abi : Remote.readOK req)
    (ok : Remote.checkedRead (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc d ret = true)
    (small : ret.fits (32 * (Remote.encoded req ++ scratch).length)) (room : xs.length ≤ 1017)
    (next : n < 2^256 → ∀ warm q,
      Point j f held ret.pc (ret.stack n xs) (n::(req.args++scratch)) {t with warm} q →
      Staged j held q → Remote.Reserve.Runs (payment entry q) budget (Returned Q r)) :
    Remote.Reserve.Runs (payment entry p) (queryBudget req.method ret budget) (Returned Q r) := by
  exact atReadBy (rate:=queryCost) ready address (tokenRule effects initial depth listed member seen read)
    pt stage abi ok small room next

theorem runPricedPlan {rate : Header → Nat} {steps : List FuelStep}
    (ready : Remote.Ready j f held)
    (prediction : FundedReads j f held rate r prog methods)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (model : Remote.Models j f held Q tr xs t ws prog)
    (pt : Point j f held pc xs ws t p) (stage : Staged j held p)
    (plan : readPlanWith (beforeRead rate) methods tr = some steps) :
    Remote.Reserve.Runs (payment j p) (steps.foldr (beforeRead rate) 0) (Returned Q r) := by
  induction prediction generalizing steps tr pc xs t ws p with
  | done =>
    simp only [readPlanWith,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at plan
    obtain ⟨n,nval,k,hk,rfl⟩ := plan
    exact (tr.runs ready ok model nval pt stage
      (fun _ edge => lastRuns ready edge hk)).weaken
        (by simp [beforeRead,FuelStep.before,Remote.Reserve.localCost])
  | @query req target n k headers addr rule tail ih =>
    simp only [readPlanWith,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at plan
    obtain ⟨price,localEq,⟨resume,rest⟩,shared,rfl⟩ := plan
    refine (tr.runs (budget:=Remote.Reserve.call 2602 (rate req.method) (rate req.method) resume.cost (rest.foldr (beforeRead rate) 0))
      ready ok model localEq pt stage ?_).weaken (by simp [beforeRead,FuelStep.before,Remote.Reserve.localCost])
    intro q edge
    obtain ⟨edge,mem,pc',stack,memory,u,guard,body,point,staged⟩ := edge
    have mem := memberOfBoundary mem body (fun h => nomatch h)
    obtain ⟨more,actual,call,tailPlan,limit⟩ := Branch.forkPlan_at shared mem
    unfold nextRead at call
    split at call <;> try contradiction
    · next d ret suffix eq =>
        obtain ⟨er,et⟩ := Prod.mk.inj (Option.some.inj call)
        subst more resume
        obtain ⟨check,last⟩ := Bool.and_eq_true_iff.mp guard
        unfold Remote.Models at body; rw [Trace.eval] at body
        obtain ⟨abi,stk,mem,room,_,_,cont⟩ := body
        rw [stk,mem] at point
        exact atReadBy (ret:=.jump ret) (d:=d)
          (xs:=stack.drop 6) (scratch:=memory.drop (req.args.length+1))
          ready addr rule point staged abi check True.intro room
          (fun small warm _ subPt subStage => (ih last (cont n small warm) subPt subStage tailPlan).weaken limit)
    · next d short suffix eq =>
        obtain ⟨er,et⟩ := Prod.mk.inj (Option.some.inj call)
        subst more resume
        obtain ⟨check,last⟩ := Bool.and_eq_true_iff.mp guard
        unfold Remote.Models at body; rw [Trace.eval] at body
        obtain ⟨abi,stk,mem,small,room,_,_,cont⟩ := body
        rw [stk,mem] at point
        rw [mem] at small
        exact atReadBy (ret:=.direct (StaticRead.Resume.after pc' short) short)
          (d:=d)
          (xs:=stack.drop 5) (scratch:=memory.drop (req.args.length+1))
          ready addr rule point staged abi check small room
          (fun small warm _ subPt subStage => (ih last (cont n small warm) subPt subStage tailPlan).weaken limit)

theorem priceScheduleRuns {rate : Header → Nat}
    (ready : Remote.Ready j f held)
    (prediction : FundedReads j f held rate r prog methods)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (model : Remote.Models j f held Q tr xs t ws prog)
    (pt : Point j f held pc xs ws t p) (stage : Staged j held p)
    (computed : priceSchedule rate methods tr = some budget) :
    Remote.Reserve.Runs (payment j p) budget (Returned Q r) := by
  obtain ⟨steps,plan,rfl⟩ := Option.map_eq_some_iff.mp computed
  exact runPricedPlan ready prediction ok model pt stage plan

/-- A computed price covers all local work from the given lifted entry,
    all read calls (including EIP-150), and the successful terminal.
    The dispatcher and any lock acquisition before this point are separate. -/
theorem readEstimateRuns
    (ready : Remote.Ready j f held) (effects : TokenPeer.Effects hs Token.code)
    (initial : Ready peers keys f.owner j book) (depth : j.depth + 1 ≤ 1024)
    (prediction : PredictedReads hs peers keys book r prog methods)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (model : Remote.Models j f held Q tr xs t ws prog)
    (pt : Point j f held pc xs ws t p) (stage : Staged j held p)
    (computed : readEstimate methods tr = some budget) :
    Remote.Reserve.Runs (payment j p) budget (Returned Q r) := by
  obtain ⟨steps,plan,h⟩ := Option.bind_eq_some_iff.mp computed
  apply estimate_runs h
  rw [← beforeRead_token]
  exact runPricedPlan ready (prediction.funded effects initial depth) ok model pt stage (by simpa only [beforeRead_token, readPlan] using plan)

end FormalEVM.IR.Auto.Batch.Timed.Calls
