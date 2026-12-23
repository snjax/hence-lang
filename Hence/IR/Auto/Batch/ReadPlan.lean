import Hence.IR.Auto.Remote.LocalBound
import Hence.IR.Auto.Batch.TokenPlan

/-! Static derivation of gas plans for lifted ERC-20 read chains.
    Prices are derived from checked stretches, the actual ABI and the
    guard shape. No local prices or child gas assumptions are inputs. -/
namespace Hence.IR.Auto.Batch.Timed.Calls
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

/-- The postcondition refers to the local slots in the actual EVM outcome.
Releasing a transient lock preserves the full persistent projection. -/
def Returned (owner : World.Address) (Q : Remote.Postcondition σ) (r : DSL.Fixed.Result σ) (o : Outcome) :=
  ∃ t raw, o.exit = .returned raw ∧ o.pending.ledger.state.current owner = t.current ∧ Q r t raw

/-- A terminal of the client DSL. A denial rolls back to the original entry,
    even when intermediate token calls have updated a different state. -/
inductive Disposition (σ : Type) where
  | done (out : DSL.Fixed.Result σ)
  | denied (raw : Bytes)

instance : Coe (DSL.Fixed.Result σ) (Disposition σ) := ⟨Disposition.done⟩

def Disposition.success : Disposition σ → Bool
  | .done _ => true
  | .denied _ => false

def Disposition.matchesOutcome (owner : World.Address) (j : State) (Q : Remote.Postcondition σ) : Disposition σ → Outcome → Prop
  | .done r => Returned owner Q r
  | .denied raw => fun o => o.pending = j ∧ o.exit = .reverted raw

/-- Extra gas on fixed read schedules only. A variable move schedule
    already reserves 104 gas at every terminal, including a revert. -/
def Disposition.padding : Disposition σ → Nat
  | .done _ => 0
  | .denied _ => 5

/-- A purely specification-side path. Each word is obtained by evaluating
    the token getter in the initial book. Only the observed keys need a
    representation. There are no assumptions about EVM success or gas. -/
inductive PredictedReads (hs : List Header) (peers : Peers) (keys : Keys) (book : Books) :
    Disposition σ → DSL.Fixed.Flow (DSL.Fixed.Result σ) → List Header → Prop where
  | done {r : DSL.Fixed.Result σ} : PredictedReads hs peers keys book (.done r) (.done r) []
  | fail {rest : List Header} : PredictedReads hs peers keys book (.denied []) .fail rest
  | query {out : Disposition σ} {req : Request} {target : World.Address} {n : Nat}
      {k : Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)} {rest : List Header}
      (addr : req.target = target.val) (listed : peers target) (member : req.method ∈ hs)
      (seen : ∀ cell ∈ readCells req, keys target cell)
      (read : readValue req (book target) = some n)
      (tail : PredictedReads hs peers keys book out (k (.returned [n])) rest) :
      PredictedReads hs peers keys book out (.call req k) (req.method::rest)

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
    Remote.Reserve.Runs (payment j p) budget (Returned f.owner Q r) := by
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
          rfl,t,_,rfl,congrArg Storage.State.current pt.slots,model⟩
  · next eq =>
      cases Option.some.inj fee
      simp only [Trace.check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
      rw [Trace.eval] at model
      split at model <;> try contradiction
      next h =>
        obtain ⟨rfl,room⟩ := h
        rw [pt.billDone j ready ⟨ok.1,ok.2.1,ok.2.2.1⟩ (.stop ok.2.2.2) room]
        exact Remote.Reserve.Runs.returned (fun _ => ⟨t,_,rfl,congrArg Storage.State.current pt.slots,model⟩)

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

/-- A failed child may consume the entire grant. EIP-150 leaves one
    64th of post-access gas for the caller to check status and revert. -/
theorem retained {entry : State} {q : Process} {rate guard tail : Nat}
    (budget : Remote.Reserve.call 2602 rate rate guard tail ≤ p.env.gas)
    (cost : 64 * n ≤ rate)
    (left : p.env.gas - StaticRead.fee p target - StaticRead.grant p target ≤ q.env.gas) :
    ∃ o, Gate.rejected entry q n = some o ∧ o.exit.success = false ∧
      o.pending = entry ∧ o.exit = .reverted [] := by
  have cold := Remote.Reserve.cold p target
  have fwd : StaticRead.grant p target ≤
      p.env.gas - StaticRead.fee p target - (p.env.gas - StaticRead.fee p target) / 64 :=
    Nat.min_le_right _ _
  unfold Remote.Reserve.call at budget
  have room : n ≤ q.env.gas := by omega
  exact ⟨_,ite_eq_right (Nat.not_lt.mpr room),rfl,rfl,rfl⟩

/-- The adapter must produce a child execution for every grant. Its
    answer can be a revert or an exception, never an unsupported run. -/
structure Declined (j : State) (f : World.Frame) (req : Request) (target : World.Address) : Prop where
  address : req.target = target.val
  depth : j.depth + 1 ≤ 1024
  other : target ≠ f.owner
  refuses : ∀ {u child}, Remote.Child j.ledger.code f.owner req u child →
    (project u target).current = (project j target).current →
    child.readOnly = req.method.view → req.method.accepts req.args = true →
    ∃ a, World.Execution.run u child = some a ∧ a.exit.success = false

theorem Declined.reply (rule : Declined j f req target)
    (pt : Point j f held pc xs ws t p) (valid : req.method.accepts req.args = true) :
    ∃ a, World.Execution.run (StaticRead.entry p target)
      { StaticRead.child p target (Remote.calldata req) with readOnly := req.method.view } =
        some a ∧ a.exit.success = false := by
  have depth : p.journal.depth + 1 ≤ 1024 := by rw [pt.depth]; exact rule.depth
  have code : p.journal.ledger.code = j.ledger.code := by rw [pt.ledger];cases held <;> rfl
  refine rule.refuses ⟨code,Nat.zero_lt_succ _,depth,?_,rule.address,rfl,pt.owner,rfl,rfl,id⟩ ?_ rfl valid
  · change (target == target || p.journal.warm target) = true
    simp
  · change p.journal.ledger.state.current target = _
    rw [pt.ledger]
    cases held <;> simp [patch,Remote.base,writeTransient,rule.other,project]

theorem Declined.read {entry : State} {ret : StaticRead.Resume} {stack : List Nat} {rate : Nat}
    (rule : Declined j f req target) (minimum : 2048 ≤ rate)
    (pt : Point j f held pc xs ws t p) (point : Remote.Checkpoint j f held p target req ret stack) :
    Remote.Reserve.Runs (payment entry p) (Remote.Reserve.call 2602 rate rate ret.cost budget)
      (Disposition.matchesOutcome f.owner entry Q (.denied [])) false := by
  rw [point.bill entry]
  intro gas paid
  let q := Remote.fund p gas
  have dep : q.journal.depth + 1 ≤ 1024 := by change p.journal.depth + 1 ≤ _;rw [pt.depth];exact rule.depth
  have fee : StaticRead.fee q target ≤ gas := by
    have cold := Remote.Reserve.cold q target
    unfold Remote.Reserve.call at paid
    omega
  have declined := rule.reply (pt.fund gas) point.abi.2.1
  rw [point.abi.1] at declined
  obtain ⟨a,ran,failed⟩ := declined
  change World.Execution.run (StaticRead.entry q target) (StaticRead.child q target (Remote.calldata req)) = some a at ran
  unfold Remote.readBill
  dsimp only
  rw [ite_eq_right (Nat.not_lt.mpr fee),ite_eq_right (Nat.not_lt.mpr dep),ran,Option.bind_some,
    StaticRead.Resume.strict,ite_eq_right (by simp [failed])]
  have cost : 64 * ret.failed ≤ rate := by
    apply Nat.le_trans _ minimum
    cases ret with
    | jump => simp [StaticRead.Resume.failed]
    | direct _ short => cases short <;> simp [StaticRead.Resume.failed,StaticRead.Resume.charge,StaticRead.Resume.width]
  exact retained (target:=target) (p:=q) paid cost (Nat.le_add_right _ a.gasLeft)

/-- A failed STATICCALL leaves no word and no continuation to fund.
    The same interface works in a read-only chain and in a mutable one. -/
inductive ReadReply (j : State) (f : World.Frame) (held : Bool) (rate : Header → Nat)
    (req : Request) (target : World.Address) : Disposition σ → Nat → Prop → Prop where
  | word {n : Nat} {out : Disposition σ} (rule : ReadRule j f held rate req target n) :
      ReadReply j f held rate req target out n True
  | refused (rule : Declined j f req target) (enough : 2048 ≤ rate req.method) :
      ReadReply j f held rate req target (.denied []) 0 False

inductive FundedReads (j : State) (f : World.Frame) (held : Bool) (rate : Header → Nat) :
    Disposition σ → DSL.Fixed.Flow (DSL.Fixed.Result σ) → List Header → Prop where
  | done {r : DSL.Fixed.Result σ} : FundedReads j f held rate (.done r) (.done r) []
  | fail {rest : List Header} : FundedReads j f held rate (.denied []) .fail rest
  | query {out : Disposition σ} {req : Request} {target : World.Address} {n : Nat}
      {k : Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)} {rest : List Header}
      {resume : Prop} (addr : req.target = target.val)
      (rule : ReadReply j f held rate req target out n resume)
      (tail : resume → FundedReads j f held rate out (k (.returned [n])) rest) :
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

theorem PredictedReads.funded {r : Disposition σ} (prediction : PredictedReads hs peers keys book r prog methods)
    (effects : TokenPeer.Effects hs Token.code)
    (initial : Ready peers keys f.owner j book) (depth : j.depth + 1 ≤ 1024) :
    FundedReads j f held queryCost r prog methods := by
  induction prediction with
  | done => exact .done
  | fail => exact .fail
  | query addr listed member seen read _ ih =>
    exact .query addr (.word (tokenRule effects initial depth listed member seen read)) (fun _ => ih)

theorem atReadBy {out : Disposition σ} {resume : Prop} {rate : Header → Nat} {entry : State} {ret : StaticRead.Resume} {d : Nat}
    {scratch : List Nat}
    (ready : Remote.Ready j f held) (address : req.target = target.val)
    (reply : ReadReply j f held rate req target out n resume)
    (pt : Point j f held pc (Remote.argsFor req ret xs) (Remote.encoded req ++ scratch) t p)
    (stage : Staged j held p) (abi : Remote.readOK req)
    (ok : Remote.checkedRead (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc d ret = true)
    (small : ret.fits (32 * (Remote.encoded req ++ scratch).length)) (room : xs.length ≤ 1017)
    (next : resume → n < 2^256 → ∀ warm q,
      Point j f held ret.pc (ret.stack n xs) (n::(req.args++scratch)) {t with warm} q →
      Staged j held q → Remote.Reserve.Runs (payment entry q) budget (Disposition.matchesOutcome f.owner entry Q out) out.success) :
    Remote.Reserve.Runs (payment entry p) (Remote.Reserve.call 2602 (rate req.method) (rate req.method) ret.cost budget) (Disposition.matchesOutcome f.owner entry Q out) out.success := by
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
  cases reply with
  | refused rule enough => exact rule.read enough pt point
  | word rule =>
    intro gas paid
    obtain ⟨a,ans,fits,returned,remaining⟩ := rule pt point paid
    obtain ⟨warm,newPt,newStage⟩ := (pt.fund gas).resumed stage ans.ran ans.size
    have word : EVM.read 32 (World.Calls.data a.exit) = n := by
      rw [returned]
      exact (read_write 32 n).trans (Nat.mod_eq_of_lt (show n < 256^32 from fits))
    rw [word] at newPt newStage
    rw [point.bill entry, ans.bill]
    let q := Remote.resumed (Remote.fund p gas) target req ret xs a
    have tailRun : Remote.Reserve.Runs (payment entry q) budget (Disposition.matchesOutcome f.owner entry Q out) out.success := by
      unfold q Remote.resumed
      rw [word]
      exact next trivial fits warm _ newPt newStage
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
      Staged j held q → Remote.Reserve.Runs (payment entry q) budget (Returned f.owner Q r)) :
    Remote.Reserve.Runs (payment entry p) (queryBudget req.method ret budget) (Returned f.owner Q r) := by
  exact atReadBy (rate:=queryCost) (out:=.done r) (Q:=Q) ready address
    (.word (tokenRule effects initial depth listed member seen read)) pt stage abi ok small room (fun _ => next)

/-- The empty revert sequence (JUMPDEST, PUSH0, PUSH0, REVERT) costs five
    gas. This is enough once per read chain, even across nested EIP-150
    reserves. Its normal RETURN terminal may cost zero. -/
theorem deniedRuns {entry : State}
    (pt : Point j f held pc xs ws t p)
    (op : Gate.Deny (j.ledger.code f.codeAt) pc) (room : xs.length ≤ 1022) :
    Remote.Reserve.Runs (payment entry p) 5 (Disposition.matchesOutcome f.owner entry Q (.denied [])) false := by
  rw [pt.billRevert entry op room]
  intro gas enough
  exact ⟨_,ite_eq_right (Nat.not_lt.mpr enough),rfl,rfl,rfl⟩

private def isReadEdge : Trace → Prop
  | .invoke .. | .direct .. | .reply | .done | .revert => True
  | _ => False

private theorem readBoundary {edge : Trace} (mem : edge ∈ tr.frontier) : isReadEdge edge := by
  induction tr <;> simp only [Trace.frontier,List.mem_cons,List.mem_append] at mem
  case branch left right => exact Or.elim mem left right
  all_goals first
    | subst edge; trivial
    | solve | apply_assumption; exact mem
    | rcases mem with rfl|mem <;> first | trivial | apply_assumption; exact mem

private theorem lastDenied (edge : tr.AtEdge j f held Q .fail p) :
    Remote.Reserve.Runs (payment j p) 5 (Disposition.matchesOutcome f.owner j Q (.denied [])) false := by
  obtain ⟨edge,mem,pc,xs,ws,t,ok,model,pt,_⟩ := edge
  have denied : edge = .revert := by
    have valid := readBoundary mem
    unfold Remote.Models at model
    cases edge <;> try contradiction
    all_goals first | rfl | simp [Trace.eval] at model
  subst edge
  simp only [Trace.check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  unfold Remote.Models at model
  rw [Trace.eval] at model
  exact deniedRuns pt ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩ model.1

/-- The read schedule pays for its first local stretch even if it
    rejects before executing its next listed peer call. -/
private theorem planLocal {rate : Header → Nat} {steps : List FuelStep}
    (plan : readPlanWith (beforeRead rate) methods tr = some steps) :
    ∃ n, tr.localLimit = some n ∧ n ≤ steps.foldr (beforeRead rate) 0 := by
  cases methods <;> simp only [readPlanWith,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at plan
  · obtain ⟨n,fee,k,_,rfl⟩ := plan
    exact ⟨n,fee,by simp [beforeRead,FuelStep.before,Remote.Reserve.localCost]⟩
  · obtain ⟨n,fee,⟨ret,tail⟩,_,rfl⟩ := plan
    exact ⟨n,fee,by simp [beforeRead,FuelStep.before,Remote.Reserve.localCost]⟩

variable {r : Disposition σ}

theorem runPricedPlan {rate : Header → Nat} {steps : List FuelStep}
    (ready : Remote.Ready j f held)
    (prediction : FundedReads j f held rate r prog methods)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (model : Remote.Models j f held Q tr xs t ws prog)
    (pt : Point j f held pc xs ws t p) (stage : Staged j held p)
    (plan : readPlanWith (beforeRead rate) methods tr = some steps) :
    Remote.Reserve.Runs (payment j p) (steps.foldr (beforeRead rate) 0 + r.padding)
      (Disposition.matchesOutcome f.owner j Q r) r.success := by
  induction prediction generalizing steps tr pc xs t ws p with
  | done =>
    simp only [readPlanWith,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at plan
    obtain ⟨n,nval,k,hk,rfl⟩ := plan
    simp only [Disposition.padding,Nat.add_zero,Disposition.matchesOutcome,Disposition.success]
    exact (tr.runs ready ok model nval pt stage
      (fun _ edge => lastRuns ready edge hk)).weaken
        (by simp [beforeRead,FuelStep.before,Remote.Reserve.localCost])
  | fail =>
    obtain ⟨n,nval,lower⟩ := planLocal plan
    exact (tr.runs ready ok model nval pt stage (fun _ edge => lastDenied edge)).weaken
      (Nat.add_le_add_right lower 5)
  | @query out req target n k headers resumeOK addr rule tail ih =>
    simp only [readPlanWith,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at plan
    obtain ⟨price,localEq,⟨resume,rest⟩,shared,rfl⟩ := plan
    refine (tr.runs (budget:=Remote.Reserve.call 2602 (rate req.method) (rate req.method) resume.cost (rest.foldr (beforeRead rate) 0 + out.padding))
      ready ok model localEq pt stage ?_).weaken (by
      simp [beforeRead,FuelStep.before,Remote.Reserve.localCost,Remote.Reserve.call];omega)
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
          (fun resumeOK small warm _ subPt subStage =>
            (ih resumeOK last (cont n small warm) subPt subStage tailPlan).weaken (Nat.add_le_add_right limit _))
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
          (fun resumeOK small warm _ subPt subStage =>
            (ih resumeOK last (cont n small warm) subPt subStage tailPlan).weaken (Nat.add_le_add_right limit _))

theorem priceScheduleRuns {rate : Header → Nat}
    (ready : Remote.Ready j f held)
    (prediction : FundedReads j f held rate r prog methods)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (model : Remote.Models j f held Q tr xs t ws prog)
    (pt : Point j f held pc xs ws t p) (stage : Staged j held p)
    (computed : priceSchedule rate methods tr = some budget) :
    Remote.Reserve.Runs (payment j p) (budget + r.padding) (Disposition.matchesOutcome f.owner j Q r) r.success := by
  obtain ⟨steps,plan,rfl⟩ := Option.map_eq_some_iff.mp computed
  exact runPricedPlan ready prediction ok model pt stage plan

/-- A computed price covers all local work from the given lifted entry,
    all executed reads (including EIP-150), and the return or revert.
    The dispatcher and any lock acquisition before this point are separate. -/
theorem readEstimateRuns
    (ready : Remote.Ready j f held) (effects : TokenPeer.Effects hs Token.code)
    (initial : Ready peers keys f.owner j book) (depth : j.depth + 1 ≤ 1024)
    (prediction : PredictedReads hs peers keys book r prog methods)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (model : Remote.Models j f held Q tr xs t ws prog)
    (pt : Point j f held pc xs ws t p) (stage : Staged j held p)
    (computed : readEstimate methods tr = some budget) :
    Remote.Reserve.Runs (payment j p) (budget + r.padding) (Disposition.matchesOutcome f.owner j Q r) r.success := by
  obtain ⟨steps,plan,h⟩ := Option.bind_eq_some_iff.mp computed
  unfold estimate at h
  split at h <;> try contradiction
  cases Option.some.inj h
  rw [← beforeRead_token]
  exact runPricedPlan ready (prediction.funded effects initial depth) ok model pt stage (by simpa only [beforeRead_token, readPlan] using plan)

end Hence.IR.Auto.Batch.Timed.Calls
