import FormalEVM.IR.Auto.ServiceSettlement
import FormalEVM.IR.Auto.ServiceQuoteGas

/-! Gas from the lock through the checked direct-trade continuations.
    A missing child run stays unsupported. Optional cost contracts apply
    to actual observations, including failures. No child success, token
    behavior, warm access, live recipient or refund is assumed. -/
namespace FormalEVM.IR.Auto.ServiceSwapGas
open EVM World.Execution Market ServicePriceLimits
open World hiding Bytes
open DSL.Exchange (Direction Exact)
open FrameProof.Remote
open ServiceQuotes (ChildBudget)
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

structure Limits where
  query : ChildBudget := none
  transfer : ChildBudget := none

def Limits.bounded (c : Limits) := c.query.isSome ∧ c.transfer.isSome

/-- For each metered role the child may use at most the specified amount
    whenever the minimum grant is met. Nested observations of the same
    kind at the token address are also subject to this condition. -/
def Covers (b : ChildBudget) (x : Observation) : Prop :=
  b.isSome → (b.getD (0,0)).1 ≤ x.frame.gas →
    x.frame.gas - x.gasLeft ≤ (b.getD (0,0)).2

def Limits.tracks (c : Limits) (t : Address) (xs : List Observation) : Prop :=
  ∀ x ∈ xs, x.frame.owner = t →
    (x.kind = .staticCall → Covers c.query x) ∧ (x.kind = .call 0 → Covers c.transfer x)

/-- Sufficient funding for the parent, not a promise of successful
    settlement. With both costs bounded it also bounds gas consumed. -/
def Funded (c : Limits) (t : Address) (p : Process) (cap : Nat) (result : Option Outcome) : Prop :=
  ∀ o, result = some o → ∃ xs, o.observed = p.observations ++ xs ∧
    (c.tracks t xs → p.env.readOnly = false → cap ≤ p.env.gas →
      (o.exit = .reverted [] ∨ ∃ data, o.exit = .returned data) ∧
      (c.bounded → p.env.gas ≤ o.gasLeft + cap))

variable {c : Limits} {j : State} {p q : Process} {t to : Address}
  {cap tail fee : Nat} {result : Option Outcome}

theorem Funded.advance (h : Funded c t q tail result)
    (added : List Observation)
    (seen : q.observations = p.observations ++ added)
    (write : q.env.readOnly = p.env.readOnly)
    (paid : c.tracks t added → cap ≤ p.env.gas →
      tail ≤ q.env.gas ∧ (c.bounded → p.env.gas + tail ≤ q.env.gas + cap)) :
    Funded c t p cap result := by
  intro o ran
  obtain ⟨xs,obs,post⟩ := h o ran
  refine ⟨added ++ xs,by rw [obs,seen,List.append_assoc],fun tracks rw gas => ?_⟩
  have a : c.tracks t added := fun x mem => tracks x (List.mem_append_left _ mem)
  have b : c.tracks t xs := fun x mem => tracks x (List.mem_append_right _ mem)
  obtain ⟨enough,used⟩ := paid a gas
  obtain ⟨done,spent⟩ := post b (write.trans rw) enough
  exact ⟨done,fun known => by have := used known; have := spent known; omega⟩

theorem Funded.localStep (h : Funded c t q tail result)
    (seen : q.observations = p.observations) (write : q.env.readOnly = p.env.readOnly)
    (cost : p.env.gas ≤ q.env.gas + fee) (enough : fee + tail ≤ cap) :
    Funded c t p cap result :=
  h.advance [] (by rw [List.append_nil,seen]) write (by
    intro _ paid; exact ⟨by omega,fun _ => by omega⟩)

theorem stopped (h : p.env.readOnly = true ∨ p.env.gas < cap) :
    Funded c t p cap (some ⟨j,.exception,0,p.observations⟩) := by
  intro o ran
  cases ran
  exact ⟨[],(List.append_nil _).symm,fun _ rw paid => by simp [rw, Nat.not_lt.mpr paid] at h⟩

theorem denied (le : fee ≤ cap) :
    Funded c t p cap (Gate.rejected j p fee) := by
  unfold Gate.rejected
  split
  · exact stopped (.inr (by omega))
  intro o ran
  cases ran
  exact ⟨[],(List.append_nil _).symm,fun _ _ _ =>
    ⟨.inl rfl,fun _ => by dsimp only; omega⟩⟩

theorem returned {s : State} {data : Bytes} (le : fee ≤ cap) :
    Funded c t p cap (Gate.finalResult j p fee s (.returned data)) := by
  unfold Gate.finalResult
  split
  · exact stopped (.inr (by omega))
  intro o ran
  cases ran
  exact ⟨[],(List.append_nil _).symm,fun _ _ _ =>
    ⟨.inr ⟨_,rfl⟩,fun _ => by dsimp only; omega⟩⟩

theorem low (le : fee ≤ cap) (h : Funded c t p cap result) :
    Funded c t p cap (Market.Exact.low j p fee result) := by
  unfold Market.Exact.low
  split
  · exact stopped (.inr (by omega))
  exact h

private theorem branches {r : Option Outcome} {f : Outcome → Option Outcome}
    (h : ∀ a, Funded c t p cap (f a)) : Funded c t p cap (r.bind f) := by
  cases r with
  | none => intro o ran; contradiction
  | some a => exact h a

/-- Cold GAS + CALL or STATICCALL, for pre-allocated buffers and zero
    value. The EIP-150 residual alone suffices in the unpriced case. -/
def launch (b : ChildBudget) (tail : Nat) :=
  match b with
  | none => 2602 + 64 * tail
  | some (need,spend) => Reserve.call 2602 need spend 0 tail

theorem launch_min (b : ChildBudget) (tail : Nat) :
    2602 + tail ≤ launch b tail := by
  cases b <;> simp only [launch,Reserve.call] <;> omega

theorem afterLaunch {b : ChildBudget} {x : Observation}
    (grant : x.frame.gas = Balance.grant p t)
    (left : q.env.gas = p.env.gas - Balance.fee p t - Balance.grant p t + x.gasLeft)
    (known : c.bounded → b.isSome) (meter : Covers b x)
    (paid : launch b tail ≤ p.env.gas) :
    tail ≤ q.env.gas ∧ (c.bounded → p.env.gas + tail ≤ q.env.gas + launch b tail) := by
  have cold : Balance.fee p t ≤ 2602 := Reserve.cold p t
  cases b with
  | none =>
    refine ⟨?_,fun h => by have := known h; contradiction⟩
    have fwd : Balance.grant p t ≤ p.env.gas - Balance.fee p t -
        (p.env.gas - Balance.fee p t) / 64 := Nat.min_le_right _ _
    simp only [launch] at paid
    omega
  | some pair =>
    obtain ⟨need,spend⟩ := pair
    obtain ⟨funds,room⟩ := Reserve.sufficient (p:=p) (target:=t)
      (threshold:=need) (spend:=spend) (guardFee:=0) (tail:=tail) cold paid
    have used : x.frame.gas - x.gasLeft ≤ spend := meter rfl (grant.symm ▸ funds)
    change Balance.fee p t + spend + 0 + tail ≤ p.env.gas at room
    simp only [launch,Reserve.call]
    exact ⟨by omega,fun _ => by omega⟩

theorem Funded.weaken (h : Funded c t p tail result) (le : tail ≤ cap) :
    Funded c t p cap result :=
  h.localStep (fee:=0) rfl rfl (by omega) (by omega)

/-- Native payouts only grant the stipend. No assumption about what the
    recipient does with that stipend is needed, including on failure. -/
def send (tail : Nat) := 36600 + max 21 (16 + tail)

private theorem sendDenied {xs : List Nat} (le : 21 ≤ cap) :
    Funded c t p cap (Send.settle j p xs false) := by
  change Funded c t p cap (Gate.rejected j p 21)
  exact denied le

theorem paidSend {n : Nat} {xs : List Nat} {k : Process → Option Outcome}
    (next : ∀ q, Funded c t q tail (k q)) :
    Funded c t p (send tail) (ServicePayEth.sendThen j p to n xs k) := by
  have cold : Send.fee p to n ≤ 36600 := by
    unfold Send.fee
    repeat' split
    all_goals decide
  unfold ServicePayEth.sendThen send
  split
  next invalid =>
    rcases invalid with low | static
    · exact stopped (.inr (by omega))
    · exact stopped (.inl static.1)
  split
  · have gas : (Send.declined p to n xs).env.gas = p.env.gas - Send.fee p to n + Send.grant n := rfl
    exact (sendDenied (Nat.le_refl _)).localStep (fee:=36600) rfl rfl (by omega) (by omega)
  refine branches ?_
  intro a
  let q := Send.finish p to n xs a
  have gas : q.env.gas = p.env.gas - Send.fee p to n + a.gasLeft := rfl
  refine Funded.advance (q:=q) (tail:=max 21 (16+tail)) ?_
    (⟨.call n,Send.child p to n,a.exit,a.gasLeft⟩::a.observed) rfl rfl
    (by intro _ paid; exact ⟨by omega,fun _ => by omega⟩)
  dsimp only
  split
  · refine low (fee:=16) (by omega) ?_
    exact (next (Send.proceed q xs)).localStep (fee:=16) rfl rfl
      (show q.env.gas ≤ q.env.gas - 16 + 16 by omega) (by omega)
  · exact sendDenied (by omega)

/-- Transfer and transferFrom use the same GAS, guard and failure edges. -/
def performBudget (c : Limits) (tail : Nat) := 2107 + launch c.transfer (49 + tail)

theorem paidTransfer {gas ret : Nat} {r : Transfer.Request} {xs : List Nat}
    {k : Process → Option Outcome} (next : ∀ q, Funded c t q tail (k q)) :
    Funded c t p (performBudget c tail)
      (ServicePayout.invokeThen j p gas t r ret xs k) := by
  let q := ServicePayout.ready p gas t r (ret::xs)
  have prep : ServicePayout.cost p ≤ 2107 := by
    unfold ServicePayout.cost Storage.sloadCost
    split <;> decide
  have first : q.env.gas = p.env.gas - ServicePayout.cost p := rfl
  have cold : Transfer.fee q t ≤ 2602 := Reserve.cold q t
  have min := launch_min c.transfer (49+tail)
  unfold ServicePayout.invokeThen performBudget
  dsimp only
  split
  · exact stopped (.inr (by omega))
  refine Funded.localStep (q:=q) (fee:=2107) (tail:=launch c.transfer (49+tail)) ?_
    rfl rfl (by omega) (Nat.le_refl _)
  split
  · rename_i failed
    change q.env.gas < Transfer.fee q t at failed
    exact stopped (.inr (by omega))
  split
  · have gas : (Transfer.declined q t r (ret::xs)).env.gas =
        q.env.gas - Transfer.fee q t - Transfer.grant q t + Transfer.grant q t := rfl
    exact (denied (Nat.le_refl _)).localStep (q:=Transfer.declined q t r (ret::xs)) (fee:=2602) rfl rfl (by omega) (by omega)
  refine branches ?_
  intro a
  let f := Transfer.finish q t r (ret::xs) a
  let x : Observation := ⟨.call 0,Transfer.child q t r,a.exit,a.gasLeft⟩
  refine Funded.advance (q:=f) (tail:=49+tail) ?_ (x :: a.observed) rfl rfl ?_
  · split
    · refine low (fee:=49) (by omega) ?_
      exact (next (Gate.back f ret xs 49)).localStep (fee:=49) rfl rfl
        (show f.env.gas ≤ f.env.gas-49+49 by omega) (Nat.le_refl _)
    · exact denied (by omega)
  · intro track
    exact afterLaunch (p:=q) (t:=t) (x:=x) rfl rfl (fun h => h.2)
      ((track x (by simp) rfl).2 rfl)

/-- The balance query is independent of the trade stack and of the
    subsequent price and payment policy. -/
def queryCost (c : Limits) (tail : Nat) :=
  ServiceQuotes.queryBudget + launch c.query (38+tail)

theorem underQuery {P : Option Outcome → Prop} {x ret : Nat} {xs : List Nat} {k : Process → Option Outcome}
    (next : ∀ q, P (k q) → Funded c t q tail (k q)) :
    let result := Market.Exact.low j p (Query.fee p) (Market.Exact.query j p t x ret xs k)
    P result → Funded c t p (queryCost c tail) result := by
  intro result good
  unfold result Market.Exact.low at good ⊢
  revert good
  split
  · intro _; exact stopped (.inr (by unfold queryCost; have := ServiceQuotes.queryCold p; omega))
  intro good
  let q := Query.ready p
  have prep := ServiceQuotes.queryCold p
  have first : q.env.gas = p.env.gas - Query.fee p := rfl
  have cold := Reserve.cold q t
  have min := launch_min c.query (38+tail)
  unfold queryCost
  refine Funded.localStep (q:=q) (fee:=ServiceQuotes.queryBudget) (tail:=launch c.query (38+tail))
    ?_ rfl rfl (by omega) (Nat.le_refl _)
  unfold Market.Exact.query at good ⊢
  dsimp only at good ⊢
  revert good
  split
  · rename_i failed
    intro _
    change q.env.gas < StaticRead.fee q t at failed
    exact stopped (.inr (by omega))
  split
  · intro _
    let d := StaticRead.declined q t (x::ret::xs)
    have gas : d.env.gas = q.env.gas - StaticRead.fee q t := rfl
    exact (denied (Nat.le_refl _)).localStep (q:=d) (fee:=2602) rfl rfl (by omega) (by omega)
  cases World.Execution.run (Query.entry p t) (Query.child p t) with
  | none => intro _ o h; contradiction
  | some a =>
    simp only [Option.bind_some]
    intro good
    let f := Query.finish p t x ret xs a
    let reply : Observation := ⟨.staticCall,Query.child p t,a.exit,a.gasLeft⟩
    refine Funded.advance (q:=f) (tail:=38+tail) ?_ (reply :: a.observed) rfl rfl ?_
    · revert good
      split
      · unfold Market.Exact.low
        split
        · intro _; exact stopped (.inr (by unfold f; omega))
        intro good
        exact (next (Query.back p t x ret xs a) good).localStep (fee:=38) rfl rfl
          (show f.env.gas ≤ f.env.gas-38+38 by omega) (Nat.le_refl _)
      · intro _; exact denied (by omega)
    · intro track
      exact afterLaunch (p:=q) (t:=t) (x:=reply) rfl rfl (fun h => h.1)
        ((track reply (by simp) rfl).1 rfl)

theorem paidQuery {x ret : Nat} {xs : List Nat} {k : Process → Option Outcome}
    (next : ∀ q, Funded c t q tail (k q)) :
    Funded c t p (queryCost c tail)
      (Market.Exact.low j p (Query.fee p) (Market.Exact.query j p t x ret xs k)) :=
  underQuery (P:=fun _ => True) (fun q _ => next q) trivial

theorem timed {q : Process} (h : Funded c t q tail result)
    (seen : q.observations = p.observations)
    (write : q.env.readOnly = p.env.readOnly)
    (cost : q.env.gas = p.env.gas - fee) :
    Funded c t p (fee+tail) (Market.Exact.low j p fee result) :=
  low (Nat.le_add_right _ _) (h.localStep (fee:=fee) seen write (by omega) (Nat.le_refl _))

variable {raw : List Nat} {deps : DSL.Service.Imports} {code : Bytes}
  {perform gas sendEth collect ethPaid tokenPaid : Nat} {x y z : Nat}

/-- Event layouts come from the checked code and service source. The
    nonempty token receipt is the more expensive return. -/
def tokenTail (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes) (tokenPaid : Nat) :=
  6 + (ServiceEmit.block code (tokenPaid+3) (ServiceCompletion.event raw deps "TokenPurchase")).fee +
    15 + 127

def ethTail (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes) (ethPaid : Nat) :=
  3 + (ServiceEmit.block code (ethPaid+2) (ServiceCompletion.event raw deps "EthPurchase")).fee +
    11 + 127

def payToken (c : Limits) (tail : Nat) := 70 + performBudget c tail
def refund (c : Limits) (tail : Nat) := send (10 + payToken c tail)
def payEth (c : Limits) (tail : Nat) := 17 + send (17 + (51 + performBudget c tail))

theorem paidToken :
    Funded c t p (payToken c (tokenTail raw deps code tokenPaid))
      (ServiceReceipt.tokenResult raw deps code j p t to perform gas tokenPaid x y z) := by
  unfold payToken ServiceReceipt.tokenResult
  refine timed (q:=ServicePayout.packed p perform tokenPaid x y z to) ?_ rfl rfl rfl
  refine paidTransfer ?_
  intro r
  unfold ServiceCompletion.tokenResult tokenTail
  exact returned (by split <;> omega)

theorem paidRefund {dest : Nat} :
    Funded c t p (refund c (tokenTail raw deps code tokenPaid))
      (ServiceReceipt.refundResult raw deps code j p t to dest perform gas tokenPaid x) := by
  unfold ServiceReceipt.refundResult ServicePayout.refundThen refund
  refine paidSend ?_
  intro q
  refine timed paidToken rfl rfl rfl

theorem paidEth :
    Funded c t p (payEth c (ethTail raw deps code ethPaid))
      (ServiceDirectEth.outcome raw deps code perform gas sendEth collect ethPaid x y z j t to p) := by
  unfold ServiceDirectEth.outcome ServicePayEth.payThen payEth
  refine timed (q:=ServicePayEth.atCall p sendEth x y z to) ?_ rfl rfl rfl
  refine paidSend ?_
  intro q
  unfold ServiceDirectEth.collectThen
  let xs := ServicePayEth.saved x y z to
  let b := next q 17 ⟨collect,x::ethPaid::xs,q.cpu.memory⟩ q.journal
  refine timed (q:=b) ?_ rfl rfl rfl
  unfold ServiceCharge.outcome
  refine timed (q:=ServiceCharge.packed b perform ethPaid x xs) ?_ rfl rfl rfl
  refine paidTransfer ?_
  intro r
  unfold ServiceDirectEth.receipt
  exact returned (Nat.le_refl _)

/-- Tokens are bought at the quoted input price or with a possible
    refund. A sale always transfers ETH before collecting tokens. -/
def continuation (c : Limits) (eth token : Nat) : Decision → Nat
  | .denied => 5
  | .token .. => payToken c token
  | .refund .. => refund c token
  | .eth .. => payEth c eth

def limitCost (c : Limits) (eth token : Nat) : Direction → Exact → Nat
  | .ethToToken, .input => 42 + payToken c token
  | .ethToToken, .output => 63 + refund c token
  | .tokenToEth, .input => 46 + payEth c eth
  | .tokenToEth, .output => 38 + payEth c eth

private theorem limit_le (c : Limits) (eth token : Nat) (i : Input) (x l : Nat)
    (dir : Direction) (e : Exact) (strict : Bool) :
    let r := choose i x l dir e strict
    r.1 + continuation c eth token r.2 ≤ limitCost c eth token dir e := by
  cases dir <;> cases e <;> simp only [choose,limitCost]
  all_goals repeat' split
  all_goals simp only [continuation,refund,send] <;> omega

variable {out : Targets} {reject exit limit : Nat} {dir : Direction} {e : Exact}

def settlement (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (out : Targets) (ethPaid tokenPaid : Nat) (dir : Direction) (e : Exact) (c : Limits) :=
  (out.rules dir e).extra +
    limitCost c (ethTail raw deps code ethPaid) (tokenTail raw deps code tokenPaid) dir e

theorem settled :
    Funded c t p (settlement raw deps code out ethPaid tokenPaid dir e c)
      (ServiceSettlement.outcome raw deps code reject out perform gas sendEth collect ethPaid
        tokenPaid j t to dir e limit p x) := by
  let d := choose (Pure.input p.env) x limit dir e (out.strict (Pure.input p.env) dir e)
  let cost := (out.rules dir e).extra + d.1
  let eth := ethTail raw deps code ethPaid
  let token := tokenTail raw deps code tokenPaid
  have le : cost + continuation c eth token d.2 ≤
      settlement raw deps code out ethPaid tokenPaid dir e c := by
    unfold cost settlement
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (limit_le _ _ _ _ _ _ _ _ _) _
  refine Funded.weaken ?_ le
  change Funded c t p _ (ServiceSettlement.settle raw deps code reject out perform gas sendEth
    collect ethPaid tokenPaid j p t to x cost d.2)
  generalize d.2 = decision
  cases decision with
  | denied => exact denied (Nat.le_refl _)
  | token => exact timed paidToken rfl rfl rfl
  | refund => exact timed paidRefund rfl rfl rfl
  | eth => exact timed paidEth rfl rfl rfl

def postRead (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (reject exit : Nat) (out : Targets) (ethPaid tokenPaid : Nat)
    (dir : Direction) (e : Exact) (c : Limits) :=
  ServicePriceInputs.charge reject exit dir e (.success 0) +
    settlement raw deps code out ethPaid tokenPaid dir e c

/-- Gas threshold at acquire, i.e. following dispatch and ABI checks. -/
def budget (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (reject exit : Nat) (out : Targets) (ethPaid tokenPaid : Nat)
    (dir : Direction) (e : Exact) (c : Limits) :=
  122 + queryCost c (postRead raw deps code reject exit out ethPaid tokenPaid dir e c)

/-- Common acquire threshold, independent of the selector or recipient. -/
def budgetAll (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (reject exit : Nat) (out : Targets) (ethPaid tokenPaid : Nat) (c : Limits) :=
  let cap := fun d k => budget raw deps code reject exit out ethPaid tokenPaid d k c
  max (max (cap .ethToToken .input) (cap .ethToToken .output))
    (max (cap .tokenToEth .input) (cap .tokenToEth .output))

theorem budget_le_all :
    budget raw deps code reject exit out ethPaid tokenPaid dir e c ≤
      budgetAll raw deps code reject exit out ethPaid tokenPaid c := by
  cases dir <;> cases e <;> simp only [budgetAll] <;> omega

variable {queryAt head resume : Nat} {s : ServiceReserve.Site} {xs : List Nat}

theorem priced {d : Snapshot} {n : Nat} :
    Funded c t p (postRead raw deps code reject exit out ethPaid tokenPaid dir e c)
      (ServiceQuoteResult.priced j d dir e reject exit resume head xs
        (ServiceSettlement.outcome raw deps code reject out perform gas sendEth collect ethPaid
          tokenPaid j t to dir e limit) p n) := by
  unfold ServiceQuoteResult.priced postRead
  cases ServiceQuoteResult.quote d dir e n with
  | failure err =>
    refine denied ?_
    simp only [ServicePriceInputs.charge,ServicePriceInputs.withPrice,Exchange.Price.fee]
    omega
  | success a =>
    exact timed (q:=ServiceQuoteResult.advance p resume
      (ServicePriceInputs.charge reject exit dir e (.success a)) a head xs) settled rfl rfl rfl

theorem trade :
    Funded c t p (budget raw deps code reject exit out ethPaid tokenPaid dir e c)
      (ServiceQuoteResult.outcome j p t queryAt reject exit s resume dir e head xs
        (ServiceSettlement.outcome raw deps code reject out perform gas sendEth collect ethPaid
          tokenPaid j t to dir e limit)) := by
  unfold ServiceQuoteResult.outcome ServiceQuoteResult.readReserve budget
  dsimp only
  split
  · exact stopped (.inl (by assumption))
  let q := ServiceReserve.atQuery p queryAt s head xs
  have time : q.env.gas = p.env.gas - 122 := by
    change p.env.gas - 105 - 17 = _
    omega
  refine timed (q:=q) ?_ rfl rfl time
  refine paidQuery ?_
  intro b
  exact priced

theorem unpriced {o : Outcome} (h : Funded {} t p cap result)
    (ran : result = some o) (rw : p.env.readOnly = false) (paid : cap ≤ p.env.gas) :
    o.exit = .reverted [] ∨ ∃ data, o.exit = .returned data := by
  obtain ⟨_,_,post⟩ := h o ran
  exact (post (by simp [Limits.tracks,Covers]) rw paid).1

end FormalEVM.IR.Auto.ServiceSwapGas

namespace FormalEVM.IR.Auto.ServiceSettlement
open EVM World.Execution ServicePriceLimits ServiceSwapGas
open World hiding Bytes
open DSL.Exchange (Direction Exact)
set_option maxRecDepth 16000

variable {raw : List Nat} {deps : DSL.Service.Imports} {code : Bytes}
  {queryAt reject exit : Nat} {locks sites out}
  {perform gas sendEth collect ethPaid tokenPaid done reply : Nat}
  {p : Process} {token to : Address} {x cost : Nat}

variable (h : Certificate raw deps code queryAt reject exit locks sites out
  perform gas sendEth collect ethPaid tokenPaid done reply)
include h

/-- Applied to the same dispatcher-independent inputs as the trade
    certificate. The account and charge policy describe the actual calls. -/
theorem Certificate.funded {head : Nat} {xs : List Nat} (dir : Direction) (e : Exact) (limit : Nat)
    (img : image p = code) (owner : p.env.codeAt = p.env.owner)
    (cpu : p.cpu = ⟨(locks dir e).acquire,head::xs,[]⟩)
    (args : head::xs = saved dir e limit to.val)
    (asset : (project p.journal p.env.owner).current 0 = token.val)
    (bound : (snapshot p).balance < modulus)
    (paid : (snapshot p).input.value ≤ (snapshot p).balance)
    (free : dir = .tokenToEth → (snapshot p).input.value = 0)
    (pos : 0 < ServicePriceInputs.amount (snapshot p) dir e)
    (j : State) (c : Limits) :
    Funded c token p (budget raw deps code reject exit out ethPaid tokenPaid dir e c)
      (eval j p) := by
  rw [h.trade dir e limit img owner cpu args asset bound paid free pos j]
  exact ServiceSwapGas.trade

end FormalEVM.IR.Auto.ServiceSettlement
