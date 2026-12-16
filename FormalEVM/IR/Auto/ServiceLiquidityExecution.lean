import FormalEVM.IR.Auto.ServiceLiquidityResolution
import FormalEVM.IR.Auto.ServiceFirstIssue
import FormalEVM.IR.Auto.ServiceMoreIssue
import FormalEVM.IR.Auto.ServiceRedemption

/-! Entry-to-receipt composition for both LP methods. Intermediate replies
    are shared by the query, price and provisional writes. Only the external
    calls in the terminal expressions depend on a child execution. -/
namespace FormalEVM.IR.Auto.ServiceLiquidityEntry
open DSL.Service (Translation)
open EVM World.Execution ServiceReplay
open World hiding Bytes
open ServiceQuoteResult (Answer readReserve)
open Market.Liquidity.Replay (Bound Source)
open DSL.Exchange.Full (imports)
open DSL.Exchange.Full.Liquidity.Term (Floor defaultFloor)
open DSL.LP (supply)
open scoped Classical
set_option maxRecDepth 12000
set_option maxHeartbeats 120000

/-- The continuation may be replaced at every actual decoded child response.
    The same table gives the priced and paid outcomes for that response. -/
def ReadResult (code : Bytes) (j : State) (p : Process) (token : Address)
    (queryAt : Nat) (site : ServiceReserve.Site) (shares : Nat)
    (out : Option Outcome) (settle : Process → Nat → ServiceLPSettlement.Replies → Prop) : Prop :=
  ∃ replies : ServiceLPSettlement.Replies,
    (∀ k, (∀ b n, Answer code p token queryAt site shares [] b n → replies j b = k b n) →
      out = readReserve j p token queryAt site shares [] k) ∧
    ∀ b n, Answer code p token queryAt site shares [] b n → settle b n replies

/-- The local guard costs are uniform over all callers, gas budgets and peers.
    The owner-slot read in the burn branch is charged separately by Result. -/
structure GuardCosts where
  addGuard : Nat
  overflow : Nat
  removeGuard : Nat
  owner : Nat
  funds : Nat

/-- The successful paths start at the same price result as the checks.
    Each write cap includes all guards, one owner load and both stores,
    up to the first interaction. Do not add the guard costs again. -/
structure Costs extends GuardCosts where
  addWrite : Nat
  removeWrite : Nat

def Receipt (raw : List Nat) (code : Bytes) (seed : ServiceSeed.Site)
    (queryAt bad : Nat) (deposit withdraw : ServiceReserve.Site)
    (added withdrawn refund perform gas removed : Nat) (adds removes : List Bound)
    (costs : GuardCosts) (j : State) (live : LP.Scope) (st : DSL.State) (v : DSL.Exchange.Valid st)
    (b : Branch) (p : Process) (out : Option Outcome) : Prop :=
  let token : Address := ⟨DSL.Exchange.token st,v.metadata.token⟩
  match b with
  | .seed => out = ServiceFirstIssue.result raw imports code seed perform gas j p
      ⟨DSL.Exchange.factory st,v.metadata.factory⟩ token
  | .add => ReadResult code j p token queryAt deposit (supply st) out fun r n replies =>
      ServiceMoreIssue.Result raw code adds bad added seed.collect seed.issued perform gas
        costs.addGuard costs.overflow token live st p r n replies
  | .remove => ReadResult code j p token queryAt withdraw (supply st) out fun r n replies =>
      ServiceRedemption.Result raw code removes bad withdrawn refund perform gas removed
        costs.removeGuard costs.owner costs.funds token live st p r n replies

/-- The entry path accounts for the real warm accesses. On every admitted,
    funded frame the complete run has the receipt at the reached acquire PC.
    Otherwise `outcome` fixes the refusal, rejection or exceptional result. -/
def Completed (code : Bytes) (j : State) (f : World.Frame) (first add remove : Nat)
    (l : Layout) (h : Header) (b : Branch) (z : Cut)
    (finish : Process → Option Outcome → Prop) : Prop :=
  let d := snapshot (start j f)
  let ok := h.accepts d = true ∧ b.admits l d (project j f.owner)
  ∃ g, (∀ p : Process, image p = code → snapshot p = d →
    p.cpu = ⟨5,[],[]⟩ → project p.journal p.env.owner = project j f.owner →
    Gate.Linear p g (applyStorage p g z.cpu z.ledger)) ∧
    ∃ out, run j f = outcome j f first add remove b g ok (fun _ _ => out) ∧
      (¬ Gate.locked j f.owner → ok → f.readOnly = false → 115+g+105 ≤ f.gas →
        let p := arrival j f first add remove b g
        Ready code j f first add remove l h b p ∧ finish p out)

variable {raw : List Nat} {code : Bytes} {q : Bucket.Plan} {ts : Targets}
  {receiver : Nat} {hs : List Header} {rs : List Decoder}
  {first add remove : Nat} {issueName burnName : String} {l : Layout} {h : Header}
  {j : State} {f : World.Frame} {b : Branch} {z : Cut}

theorem Resolved.complete {finish : Process → Option Outcome → Prop}
    {cap : Nat} (step : Resolved code j f first add remove l h b z cap)
    (img : j.ledger.code f.codeAt = code)
    (lock : Gate.Acquire code (b.pc first add remove))
    (close : ∀ p, Ready code j f first add remove l h b p → finish p (eval j p)) :
    Completed code j f first add remove l h b z finish := by
  obtain ⟨g,_,steps,path⟩ := step
  let t := arrival j f first add remove b g
  refine ⟨g,steps,eval j t,path (fun _ p => eval j p) (fun _ _ => rfl),?_⟩
  intro free pass rw paid
  have ready : Ready code j f first add remove l h b t :=
    ⟨img,rfl,by rw [←img] at lock; exact lock,rfl,project_patch _ _ _,rfl,rfl,rw,
      by change 105 ≤ f.gas - 115 - g; omega,free,pass.1,pass.2,rfl,rfl⟩
  exact ⟨ready,close t ready⟩

def Execution (raw : List Nat) (code : Bytes) (q : Bucket.Plan) (ts : Targets)
    (receiver : Nat) (hs : List Header) (rs : List Decoder)
    (seed : ServiceSeed.Site) (queryAt : Nat) (deposit withdraw : ServiceReserve.Site)
    (added withdrawn refund perform gas removed : Nat) (adds removes : List Bound)
    (issueName burnName : String) (floor : Floor := defaultFloor) : Prop :=
  Resolution raw imports code q ts receiver hs rs
    seed.first deposit.acquire withdraw.acquire issueName burnName ∧
  Source raw adds removes issueName burnName floor = true ∧
  ∃ l costs, linked raw imports l issueName burnName = true ∧
    ∀ {prog}, Translation raw imports prog → ∀ m : Method,
      m.endpoint issueName burnName ∈ prog.endpoints ∧
      ∀ (j : State) (f : World.Frame), j.ledger.code f.codeAt = code →
      World.Calls.precompile f.codeAt = false →
      Region.sig (Pure.input f) = ServiceRoute.tag (m.endpoint issueName burnName) →
      ∀ (live : LP.Scope) (st : DSL.State), Exchange.Represents live (project j f.owner) st →
      ∀ v : DSL.Exchange.Valid st,
      j.ledger.balance f.owner < modulus → f.value ≤ j.ledger.balance f.owner →
      ∃ h ∈ hs, h.matchesSource prog ts (m.endpoint issueName burnName) = true ∧
        h.before = m.before l ∧
        let d := snapshot (start j f)
        let s := project j f.owner
        let bad := GatedBucket.rejectPC q
        Completed code j f seed.first deposit.acquire withdraw.acquire l h (m.branch s)
          (if h.accepts d then m.cut l seed.first deposit.acquire withdraw.acquire bad d s
           else here bad [] s)
          (Receipt raw code seed queryAt bad deposit withdraw added withdrawn refund perform gas
            removed adds removes costs j live st v (m.branch s))

theorem Resolution.execute {seed : ServiceSeed.Site} {deposit withdraw : ServiceReserve.Site}
    {queryAt added withdrawn refund perform gas removed done ret : Nat} {adds removes : List Bound}
    (entry : Resolution raw imports code q ts receiver hs rs
      seed.first deposit.acquire withdraw.acquire issueName burnName)
    {floor : Floor} (parsed : Source raw adds removes issueName burnName floor = true)
    (startPool : ServiceSeed.Certificate code (GatedBucket.rejectPC q) seed)
    (charge : ServiceCharge.Certificate code (GatedBucket.rejectPC q) seed.collect perform gas)
    (logs : ServiceLiquidityLogs.Certificate raw imports code seed.issued removed done ret)
    (more : ServiceMoreIssue.Execution raw code adds queryAt (GatedBucket.rejectPC q)
      deposit added seed.collect seed.issued perform gas)
    (redeem : ServiceRedemption.Execution raw code removes queryAt (GatedBucket.rejectPC q)
      withdraw withdrawn refund perform gas removed) :
    Execution raw code q ts receiver hs rs seed queryAt deposit withdraw
      added withdrawn refund perform gas removed adds removes issueName burnName floor := by
  obtain ⟨l,linked,paths,methods⟩ := entry.methods
  obtain ⟨guardAdd,overflow,issue⟩ := more
  obtain ⟨guardRemove,owner,funds,burn⟩ := redeem
  refine ⟨entry,parsed,l,⟨guardAdd,overflow,guardRemove,owner,funds⟩,linked,?_⟩
  intro prog src m
  obtain ⟨member,method⟩ := methods src m
  refine ⟨member,?_⟩
  intro j f img native hit live st rep valid bound paid
  obtain ⟨h,mem,match_,time,step⟩ := method j f img native hit
  refine ⟨h,mem,match_,time,?_⟩
  dsimp only at step ⊢
  refine Resolved.complete step img ?_ ?_
  · cases m.branch (project j f.owner)
    · exact paths.seedLock
    · exact paths.addLock
    · exact paths.removeLock
  intro p r
  have stack := r.stack rep
  have state := r.represented rep
  have width : (snapshot p).balance < modulus := by rw [r.snap]; exact bound
  have cash : (snapshot p).input.value ≤ (snapshot p).balance := by rw [r.snap]; exact paid
  let token : Address := ⟨DSL.Exchange.token st,valid.metadata.token⟩
  cases branch : m.branch (project j f.owner) <;> rw [branch] at stack
  · exact ServiceFirstIssue.eval (asset := token) (target := ⟨DSL.Exchange.factory st,valid.metadata.factory⟩) startPool charge logs r.img stack state.token state.factory j
  · obtain ⟨read,finish⟩ := issue p token live st r.img stack state.token state valid width cash
    dsimp only [Receipt]
    refine ⟨eval,read j,?_⟩
    with_reducible exact finish
  · obtain ⟨read,finish⟩ := burn p token live st r.img stack state.token state valid width
    dsimp only [Receipt]
    refine ⟨eval,read j,?_⟩
    with_reducible exact finish

end FormalEVM.IR.Auto.ServiceLiquidityEntry
