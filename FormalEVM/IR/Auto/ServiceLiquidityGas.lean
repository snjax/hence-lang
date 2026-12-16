import FormalEVM.IR.Auto.ServiceLiquidityExecution
import FormalEVM.IR.Auto.ServiceStaticGas
import FormalEVM.Proof.Fees

/-! Backward funding for LP settlement. Reuse both external call rules
    and the log costs recovered from this image and its event declarations.
    The token limits apply to actual observations, including failed calls. -/
namespace FormalEVM.IR.Auto.ServiceLiquidityGas
open EVM World.Execution ServiceSwapGas ServiceLiquidityLogs
open World hiding Bytes
open ServiceQuotes (ChildBudget)
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

variable {raw : List Nat} {deps : DSL.Service.Imports} {code : Bytes} {j : State}
  {reject collect perform gas refund payout issued removed done ret : Nat}
  {p : Process} {token : Address} {eth tokens minted : Nat} {xs : List Nat} {m : Bytes}
  {c : Limits}

/-- From the collector entry through transferFrom and the two logs. -/
def issueBudget (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (issued : Nat) (c : Limits) :=
  51 + performBudget c (issueFee raw deps code issued)

/-- From the native CALL through the token transfer and both logs. -/
def redeemBudget (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (removed : Nat) (c : Limits) :=
  send (68 + performBudget c (removeFee raw deps code removed))

theorem issue :
    Funded c token p (issueBudget raw deps code issued c)
      (ServiceCharge.outcome j p perform gas issued tokens token (tokens::minted::xs)
        (issueResult raw deps code issued tokens minted j)) := by
  unfold issueBudget ServiceCharge.outcome
  refine timed (q:=ServiceCharge.packed p perform issued tokens (tokens::minted::xs)) ?_ rfl rfl rfl
  exact paidTransfer fun _ => returned (Nat.le_refl _)

theorem redeem :
    Funded c token p (redeemBudget raw deps code removed c)
      (ServicePayEth.sendThen j p p.env.sender eth (eth::tokens::xs)
        (ServiceLiquidityPay.payToken raw deps code perform gas removed eth tokens xs j token)) := by
  unfold redeemBudget
  refine paidSend ?_
  intro q
  unfold ServiceLiquidityPay.payToken
  refine timed (q:=ServiceLiquidityPay.atTransfer q perform removed tokens (eth::tokens::xs)) ?_ rfl rfl rfl
  exact paidTransfer fun _ => returned (Nat.le_refl _)

theorem issueEval (h : ServiceCharge.Certificate code reject collect perform gas)
    (logs : ServiceLiquidityLogs.Certificate raw deps code issued removed done ret)
    (img : image p = code) (cpu : p.cpu = ⟨collect,tokens::issued::tokens::minted::xs,m⟩)
    (mem : m.length = 64) (fit : tokens < 2^256)
    (slot : (project p.journal p.env.owner).current 0 = token.val)
    (room : xs.length ≤ 1014) (rw : p.env.readOnly = false) (j : State) (c : Limits) :
    Funded c token p (issueBudget raw deps code issued c) (eval j p) := by
  rw [ServiceReceipt.issue h logs img cpu mem fit slot room rw j]
  exact issue

theorem redeemEval (h : ServiceLiquidityPay.Certificate raw deps code reject
    perform gas refund payout issued removed done ret)
    (img : image p = code)
    (cpu : p.cpu = ⟨refund,0::p.env.sender.val::eth::0::0::0::0::eth::tokens::xs,m⟩)
    (mem : m.length = 64) (room : xs.length ≤ 1014) (fit : tokens < 2^256)
    (slot : (project p.journal p.env.owner).current 0 = token.val)
    (rw : p.env.readOnly = false) (j : State) (c : Limits) :
    Funded c token p (redeemBudget raw deps code removed c) (eval j p) := by
  rw [h.run img cpu mem room fit slot rw j]
  exact redeem

/-- The storage guard and spend may differ at SSTORE. Keep both numbers
    and the path witnessing them until a uniform bound is supplied. -/
def AfterStorage (code : Bytes) (p : Process) (frame : EVM.Frame) (t : Storage.State)
    (c : Limits) (token : Address) (tail : Nat) (out : Option Outcome) : Prop :=
  ∃ spent need, Storage.Path code (Pure.input p.env) (World.Execution.context p.journal p.env)
    p.cpu (project p.journal p.env.owner) spent need frame t ∧
    Funded c token p (max need (spent + tail)) out

theorem provisional {frame : EVM.Frame} {t : Storage.State} {live : LP.Scope}
    {post : DSL.State} {k replies : ServiceLPSettlement.Replies} {tail : Nat}
    (prep : ServiceLPSettlement.Provisional code p frame t live post k replies)
    (next : ∀ q, Funded c token q tail (k j q)) :
    AfterStorage code p frame t c token tail (replies j p) := by
  obtain ⟨_,_,_,spent,need,path,res⟩ := prep
  refine ⟨spent,need,path,?_⟩
  rw [res j]
  refine low (Nat.le_max_left _ _)
    ((next (applyStorage p spent frame t)).localStep (fee:=spent) rfl rfl ?_ (Nat.le_max_right _ _))
  change p.env.gas ≤ p.env.gas - spent + spent
  omega

theorem AfterStorage.funded {frame : EVM.Frame} {t : Storage.State} {out : Option Outcome}
    {tail cap : Nat} (h : AfterStorage code p frame t c token tail out)
    (bounded : ∀ spent need, Storage.Path code (Pure.input p.env) (World.Execution.context p.journal p.env)
      p.cpu (project p.journal p.env.owner) spent need frame t → spent ≤ cap ∧ need ≤ cap) :
    Funded c token p (cap + tail) out := by
  obtain ⟨spent,need,path,paid⟩ := h
  obtain ⟨_,_⟩ := bounded spent need path
  exact paid.weaken (by omega)

/- First issuance also has a numerical path certificate for the writes.
   Both the charge and the SSTORE headroom are covered by the cold cap. -/
open ServiceSeed (Site finding minting collecting bill)
open Market.Liquidity (firstBill seq simple writing)
variable {s : Site} {factory : Address} {b : ChildBudget} {tail : Nat}

def seedWrites := 6 + 22100 + 11 + 22100 + (17+18)

theorem seedBill (q : Process) :
    (bill q).used ≤ seedWrites ∧ (bill q).required ≤ seedWrites := by
  let w := ServiceSeed.book q
  let e := World.Execution.context q.journal q.env
  let x := (snapshot q).balance
  have one : Region.price w e 1 x ≤ 22100 := Storage.writeBound _ _ _ _
  have two : Region.price (Market.Liquidity.issued w e x) e (LP.units e.caller) x ≤ 22100 :=
    Storage.writeBound _ _ _ _
  simp only [bill,firstBill,Market.Liquidity.priced,seq,simple,writing,seedWrites]
  unfold w e x at one two
  omega

theorem registryReply {k : Process → Option Outcome}
    (next : ∀ q, Funded c token q tail (k q)) (x : Nat) :
    Funded c token p (24 + (seedWrites + tail)) (ServiceSeed.reply j p s x k) := by
  unfold ServiceSeed.reply
  dsimp only
  split
  · let q := minting p s
    obtain ⟨used,check⟩ := seedBill q
    refine timed (q:=q) ?_ rfl rfl rfl
    refine low (Nat.le_trans check (Nat.le_add_right _ _))
      ((next (collecting q s)).localStep (fee:=(bill q).used) rfl rfl ?_ (Nat.add_le_add_right used _))
    change q.env.gas ≤ q.env.gas - (bill q).used + (bill q).used
    omega
  exact denied (Nat.le_add_right _ _)

def seedPrefix := 105 + (5 + 2100 + 11)

def seedBudget (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (issued : Nat) (c : Limits) (factory : ChildBudget) :=
  seedPrefix + ServiceStaticGas.searchBudget factory
    (24 + (seedWrites + issueBudget raw deps code issued c))

/-- Normalize the two presentations of the same address check, including
    malformed, failed and missing registry responses. -/
theorem lookupEq {k : Process → Option Outcome} :
    ServiceSeed.low j (finding p s) (Market.Find.fee (finding p s))
      (ServiceSeed.invoke j (ServiceSeed.registryCall p s token) factory token s k) =
    ServiceFind.search j (finding p s) s.gas factory token s.registry []
      (fun q x => ServiceSeed.reply j q s x k) := by
  unfold ServiceFind.search
  refine congrArg (Market.Exact.low j (finding p s) _) ?_
  unfold ServiceSeed.invoke
  refine ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => rfl) fun _ => ?_
  refine Option.bind_congr fun a _ => ?_
  cases StaticRead.answer a.exit <;> rfl

theorem registry {k : Process → Option Outcome}
    (known : c.bounded → b.isSome)
    (next : ∀ q, Funded c token q tail (k q))
    (meter : ServiceStaticGas.Metered b factory (ServiceSeed.outcome j p s factory token k)) :
    Funded c token p (seedPrefix + ServiceStaticGas.searchBudget b (24 + (seedWrites + tail)))
      (ServiceSeed.outcome j p s factory token k) := by
  unfold ServiceSeed.outcome at meter ⊢
  by_cases ro : p.env.readOnly = true
  · rw [ite_eq_left ro]; exact stopped (.inl ro)
  rw [ite_eq_right ro, lookupEq] at meter ⊢
  let fee := 105 + ServiceSeed.fee (ServiceSeed.book (Gate.acquire p))
  let t := finding p s
  let run := ServiceFind.search j t s.gas factory token s.registry []
    (fun q x => ServiceSeed.reply j q s x k)
  have cost : t.env.gas = p.env.gas - fee := by
    change p.env.gas - 105 - ServiceSeed.fee (ServiceSeed.book (Gate.acquire p)) =
      p.env.gas - (105 + ServiceSeed.fee (ServiceSeed.book (Gate.acquire p)))
    exact Nat.sub_sub _ _ _
  have le : fee ≤ seedPrefix := by
    unfold fee ServiceSeed.fee seedPrefix
    have := Storage.readBound ((ServiceSeed.book (Gate.acquire p)).warm 0)
    omega
  have paid : ServiceStaticGas.Metered b factory run →
      Funded c token t (ServiceStaticGas.searchBudget b (24 + (seedWrites + tail))) run :=
    ServiceStaticGas.search known (fun _ x => registryReply next x)
  exact (ServicePeerGas.underTimed (P:=ServiceStaticGas.Metered b factory)
    (j:=j) (p:=p) (q:=t) (fee:=fee) paid rfl rfl cost meter).weaken (Nat.add_le_add_right le _)

theorem seed (known : c.bounded → b.isSome)
    (meter : ServiceStaticGas.Metered b factory
      (ServiceFirstIssue.result raw deps code s perform gas j p factory token)) :
    Funded c token p (seedBudget raw deps code s.issued c b)
      (ServiceFirstIssue.result raw deps code s perform gas j p factory token) :=
  registry known (fun _ => issue) meter

/-- If the registry is unpriced, disable the consumption claim while
    retaining the independent token transfer limit. -/
theorem seedEval (h : ServiceSeed.Certificate code reject s)
    (charge : ServiceCharge.Certificate code reject s.collect perform gas)
    (logs : ServiceLiquidityLogs.Certificate raw deps code s.issued removed done ret)
    (img : image p = code) (cpu : p.cpu = ⟨s.first,[],[]⟩)
    (coin : (ServiceSeed.book p).current 0 = token.val)
    (lookup : (ServiceSeed.book p).current Market.Find.slot = factory.val)
    (j : State) (c : Limits) (meter : ServiceStaticGas.Metered b factory (eval j p)) :
    Funded (ServicePeerGas.policy c b) token p (seedBudget raw deps code s.issued c b) (eval j p) := by
  rw [ServiceFirstIssue.eval h charge logs img cpu coin lookup j] at meter ⊢
  have same : (ServicePeerGas.policy c b).transfer = c.transfer := by
    unfold ServicePeerGas.policy; split <;> rfl
  have bound : seedBudget raw deps code s.issued c b =
      seedBudget raw deps code s.issued (ServicePeerGas.policy c b) b := by
    unfold seedBudget issueBudget performBudget; rw [same]
  rw [bound]
  exact seed (fun ok => ((ServicePeerGas.policy_bounded c b).mp ok).2) meter

end FormalEVM.IR.Auto.ServiceLiquidityGas
