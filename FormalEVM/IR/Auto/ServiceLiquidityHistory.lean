import FormalEVM.IR.Auto.ServiceLPResult
import FormalEVM.IR.Auto.ServiceReserveHistory

/-! Compose a successful external read with the proof of its continuation.
    The read, the amounts used by the continuation and the committed events
    all come from one execution. No premise describes the token's behavior. -/
namespace FormalEVM.IR.Auto
open EVM World.Execution
open World hiding Bytes
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

variable {code : Bytes} {j : State} {p : Process} {o : Outcome} {token : Address}

/-- Specialize a substitutable callback to its own reply table. This works
    for any answer type or child-call semantics with a success inversion.
    The postcondition receives the very same table and process. -/
theorem continueRead {α : Type} {answer : Process → α → Prop}
    {invoke : (Process → α → Option Outcome) → Option Outcome}
    {resume : Process → α → (State → Process → Option Outcome) → Prop}
    (stage : ∃ reply : State → Process → Option Outcome,
      (∀ k : Process → α → Option Outcome, (∀ b n, answer b n → reply j b = k b n) →
        some o = invoke k) ∧ ∀ b n, answer b n → resume b n reply)
    (invert : ∀ {k}, invoke k = some o → o.exit.success = true →
      ∃ b n, answer b n ∧ k b n = some o)
    (ok : o.exit.success = true) :
    ∃ b n reply, answer b n ∧ reply j b = some o ∧ resume b n reply := by
  obtain ⟨reply,replace,post⟩ := stage
  obtain ⟨b,n,h,eq⟩ := invert (replace (fun b _ => reply j b) (fun _ _ _ => rfl)).symm ok
  exact ⟨b,n,reply,h,eq,post b n h⟩

namespace ServiceLiquidityEntry
open ServiceQuoteResult (Answer readReserve readReserve_success)
open ServiceReserveHistory (Locked Read)
open ServiceLPSettlement (Replies)
open ServiceLPResult (Settlements Issued Redeemed Committed)
open ServiceReplay
open DSL.LP (supply)
open DSL.Exchange.Full (imports)
open DSL.Exchange.Full.Liquidity.Term (Floor defaultFloor)
open DSL.Service (Translation)
open Market.Liquidity.Replay (Bound)
open scoped Classical

variable {queryAt bad shares : Nat} {site : ServiceReserve.Site}
  {settle : Process → Nat → Replies → Prop}

theorem ReadResult.success (h : ReadResult code j p token queryAt site shares (some o) settle)
    (img : image p = code) (slot : (project p.journal p.env.owner).current 0 = token.val)
    (ok : o.exit.success = true) :
    ∃ b n replies, Answer code p token queryAt site shares [] b n ∧
      replies j b = some o ∧ settle b n replies :=
  continueRead (answer := Answer code p token queryAt site shares [])
    (invoke := readReserve j p token queryAt site shares []) (resume := settle)
    (j := j) h (readReserve_success img slot) ok

def Followed (code : Bytes) (p : Process) (token : Address) (queryAt : Nat)
    (site : ServiceReserve.Site) (shares : Nat) (post : Process → Nat → Prop) : Prop :=
  ∃ b n, Answer code p token queryAt site shares [] b n ∧
    Read p token b.observations n ∧ Locked p.env.owner token p.observations b.observations n ∧
    EVM.read 32 b.cpu.memory = n ∧ post b n

theorem ReadResult.follow {post : Process → Nat → Prop}
    (h : ReadResult code j p token queryAt site shares (some o) settle)
    (checked : ServiceReserve.Checked code queryAt bad site)
    (img : image p = code) (direct : p.env.codeAt = p.env.owner)
    (slot : (project p.journal p.env.owner).current 0 = token.val) (ok : o.exit.success = true)
    (finish : ∀ {b n replies}, Answer code p token queryAt site shares [] b n →
      replies j b = some o → settle b n replies → post b n) :
    Followed code p token queryAt site shares post := by
  have owner : p.journal.ledger.code p.env.owner = code := by rw [←direct]; exact img
  obtain ⟨b,n,replies,a,eq,r⟩ := h.success img slot ok
  exact ⟨b,n,a,a.history,a.reads checked owner,a.word,finish a eq r⟩

variable {f : World.Frame} {first add remove : Nat} {l : Layout}
  {h : Header} {branch : Branch} {z : Cut}

theorem Completed.success {finish : Process → Option Outcome → Prop}
    (path : Completed code j f first add remove l h branch z finish)
    (ran : run j f = some o) (ok : o.exit.success = true) :
    ∃ p, Ready code j f first add remove l h branch p ∧ finish p (some o) := by
  obtain ⟨g,_,out,eq,proceed⟩ := path
  rw [eq] at ran
  unfold outcome at ran
  prune_failures ran with ok
  rename_i free pass paid
  change out = some o at ran
  rw [← ran]
  exact ⟨_,proceed free pass (Bool.eq_false_iff.mpr (fun h => paid (.inl h)))
    (Nat.le_of_not_lt (fun h => paid (.inr h)))⟩

/-- The first issue uses the registry, so its receipt stays in its exact
    executable form. Both subsequent branches read the token and use that
    very reserve in their quote, guards, payment receipt and storage proof. -/
def Settled (raw : List Nat) (code : Bytes) (seed : ServiceSeed.Site)
    (queryAt : Nat) (deposit withdraw : ServiceReserve.Site)
    (perform gas : Nat) (adds removes : List Bound)
    (j : State) (live : LP.Scope) (st : DSL.State) (v : DSL.Exchange.Valid st)
    (branch : Branch) (p : Process) (o : Outcome) : Prop :=
  let token : Address := ⟨DSL.Exchange.token st,v.metadata.token⟩
  match branch with
  | .seed => some o = ServiceFirstIssue.result raw imports code seed perform gas j p
      ⟨DSL.Exchange.factory st,v.metadata.factory⟩ token
  | .add => Followed code p token queryAt deposit (supply st) fun b n =>
      ∃ x y, ServiceMoreIssue.quote (snapshot p) (supply st) n = some (x,y) ∧
        (adds.all (·.holds (Pure.input p.env) x y) = true ∧ supply st + y < modulus) ∧
        Issued raw imports b o st x y (Committed live (DSL.LP.mint st b.env.sender.val y))
  | .remove => Followed code p token queryAt withdraw (supply st) fun b n =>
      ∃ x y, ServiceRedemption.quote (snapshot p) (supply st) n = some (x,y) ∧
        (removes.all (·.holds (Pure.input p.env) x y) = true ∧
          Token.arg (Pure.input p.env) 4 ≤ DSL.LP.balance st p.env.sender.val) ∧
        Redeemed raw imports b o st x y
          (Committed live (DSL.LP.burn st b.env.sender.val (read 32 (b.env.data.drop 4))))

variable {raw : List Nat} {seed : ServiceSeed.Site} {deposit withdraw : ServiceReserve.Site}
  {added withdrawn refund perform gas removed : Nat} {adds removes : List Bound}
  {costs : GuardCosts} {live : LP.Scope} {st : DSL.State} {v : DSL.Exchange.Valid st}

theorem Receipt.success (s : Settlements raw imports code perform gas seed.issued removed)
    (prices : ServiceProportion.Certificate code queryAt bad deposit withdraw added withdrawn)
    (img : image p = code) (direct : p.env.codeAt = p.env.owner)
    (slot : (project p.journal p.env.owner).current 0 = DSL.Exchange.token st)
    (ok : o.exit.success = true) :
    Receipt raw code seed queryAt bad deposit withdraw added withdrawn refund perform gas
      removed adds removes costs j live st v branch p (some o) →
    Settled raw code seed queryAt deposit withdraw perform gas adds removes j live st v branch p o := by
  cases branch <;> simp only [Receipt,Settled] <;> intro r
  · exact r
  · exact r.follow prices.addQuery img direct slot ok fun a eq => s.add a direct rfl eq ok
  · exact r.follow prices.removeQuery img direct slot ok fun a eq => s.remove a direct rfl eq ok

/-- Keep the exact classification on *all* paths, with an elimination rule
    for successful calls made directly to the installed code. -/
structure History (raw : List Nat) (code : Bytes) (q : Bucket.Plan) (ts : Targets)
    (receiver : Nat) (hs : List Header) (rs : List Decoder)
    (seed : ServiceSeed.Site) (queryAt : Nat) (deposit withdraw : ServiceReserve.Site)
    (added withdrawn refund perform gas removed : Nat) (adds removes : List Bound)
    (issueName burnName : String) (floor : Floor := defaultFloor) : Prop where
  execution : Execution raw code q ts receiver hs rs seed queryAt deposit withdraw
    added withdrawn refund perform gas removed adds removes issueName burnName floor
  success : ∀ {prog}, Translation raw imports prog → ∀ (m : Method) {j : State} {f : World.Frame},
    j.ledger.code f.codeAt = code → f.codeAt = f.owner → World.Calls.precompile f.codeAt = false →
    Region.sig (Pure.input f) = ServiceRoute.tag (m.endpoint issueName burnName) →
    ∀ {live : LP.Scope} {st : DSL.State}, Exchange.Represents live (project j f.owner) st →
    ∀ v : DSL.Exchange.Valid st,
    j.ledger.balance f.owner < modulus → f.value ≤ j.ledger.balance f.owner →
    ∀ {o}, run j f = some o → o.exit.success = true →
    ∃ l, linked raw imports l issueName burnName = true ∧
      ∃ h ∈ hs, h.matchesSource prog ts (m.endpoint issueName burnName) = true ∧
        h.before = m.before l ∧ ∃ p,
          let b := m.branch (project j f.owner)
          Ready code j f seed.first deposit.acquire withdraw.acquire l h b p ∧
          Settled raw code seed queryAt deposit withdraw perform gas adds removes j live st v b p o

theorem Execution.history {q : Bucket.Plan} {ts : Targets} {receiver : Nat}
    {hs : List Header} {rs : List Decoder} {issueName burnName : String}
    {floor : Floor} (path : Execution raw code q ts receiver hs rs seed queryAt deposit withdraw
      added withdrawn refund perform gas removed adds removes issueName burnName floor)
    (s : Settlements raw imports code perform gas seed.issued removed)
    (prices : ServiceProportion.Certificate code queryAt (GatedBucket.rejectPC q)
      deposit withdraw added withdrawn) :
    History raw code q ts receiver hs rs seed queryAt deposit withdraw
      added withdrawn refund perform gas removed adds removes issueName burnName floor where
  execution := path
  success := by
    intro prog src m j f img direct native hit live st rep v width cash o ran ok
    obtain ⟨_,_,l,costs,linked,methods⟩ := path
    obtain ⟨h,mem,match_,time,completed⟩ :=
      (methods src m).2 j f img native hit live st rep v width cash
    dsimp only at completed
    obtain ⟨p,r,receipt⟩ := completed.success ran ok
    have owner : p.env.codeAt = p.env.owner := by rw [r.frame]; exact direct
    exact ⟨l,linked,h,mem,match_,time,p,r,
      receipt.success s prices r.img owner (r.represented rep).token ok⟩

end ServiceLiquidityEntry
end FormalEVM.IR.Auto
