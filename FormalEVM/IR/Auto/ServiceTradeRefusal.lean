import FormalEVM.IR.Auto.ServicePriceDenial
import FormalEVM.IR.Auto.ServiceReserveFailure

/-! Negative continuations share the entry meter, reserve response and source
    order with the success path. An extra answer or a different rollback state
    must invalidate the source postcondition. -/
namespace FormalEVM.IR.Auto
open World World.Execution ServiceTradeEntry DSL.Exchange.Full
set_option maxRecDepth 18000

namespace ServiceReplay

def Resumed (j : State) (f : World.Frame) (k : Nat → Option Outcome) (post : Nat → Prop) : Prop :=
  ∃ g, if f.gas < 115 + g then run j f = some ⟨j,.exception,0,[]⟩
       else run j f = k g ∧ post g

theorem Entered.resume {j : State} {f : World.Frame} {k : Nat → Option Outcome}
    {ok : Prop} {post : Nat → Prop} (path : Entered j f ok k)
    (passed : ok) (free : ¬ Gate.locked j f.owner)
    (step : ∀ g, run j f = k g → post g) : Resumed j f k post := by
  obtain ⟨g,eq⟩ := path
  rw [ite_eq_left passed,ite_eq_right free] at eq
  refine ⟨g,?_⟩
  split
  next low => exact eq.trans (ite_eq_left low)
  next paid =>
    rw [ite_eq_right paid] at eq
    exact ⟨eq,step g eq⟩

end ServiceReplay

namespace ServiceTradeRefusal
open DSL.Service (Answer Program)
open ServiceTradeHistory (model Reduced)

structure Source (limits : ServicePriceLimits.Targets) (prog : Program)
    (call : ServiceTradeEntry.Call) (v : Snapshot) : Prop where
  reduced : Reduced limits prog call v
  verified : prog.valid = true
  shape : prog.base.contract = DSL.Exchange.contract
  args : Arguments prog call v
  valid : (ambient v).Valid
  sender : v.caller < 2^160
  agree : Agrees call v

variable {limits : ServicePriceLimits.Targets} {prog : Program} {call : ServiceTradeEntry.Call}
  {v : Snapshot} {token : Address} {n : Nat}

def Denied (prog : Program) (call : ServiceTradeEntry.Call) (v : Snapshot)
    (token : Address) (ans : Answer) : Prop :=
  ∀ st, DSL.Exchange.token st = token.val → DSL.Ambient.Clean st → DSL.Exchange.Valid st →
    ∀ rs out t, prog.admits (target call) (ambient v) (ServiceTradeHistory.context call v st) (ans :: rs) out t ↔
      rs = [] ∧ out = ⟨.failure .empty,
        [.call (.abi token.val 0 Liquidity.balanceOf [v.owner] .abi .closed) ans]⟩ ∧ t = st

theorem Source.failedReply (src : Source limits prog call v) {ex : Exit}
    (bad : PeerCall.result ex = none) :
    Denied prog call v token (.abi (Wire.decode .uint ex).reply) := by
  intro st coin clean valid rs out t
  rw [src.reduced.admits src.verified src.shape src.args src.valid src.sender clean valid]
  unfold PeerCall.result at bad
  cases h : Wire.decode .uint ex <;> rw [h] at bad <;> first
    | contradiction
    | cases rs <;> simp [model,Liquidity.ask,Liquidity.stop,coin,Wire.Decoded.reply,eq_comm]

theorem Source.failedPrice (src : Source limits prog call v) (fit : n < EVM.modulus)
    {why} (price : ServiceQuoteResult.quote v (trade call v).direction (trade call v).exact n =
      .failure why) : Denied prog call v token (.abi (.returned n)) := by
  intro st coin clean valid rs out t
  rw [src.reduced.admits src.verified src.shape src.args src.valid src.sender clean valid]
  have fits : Liquidity.balanceOf.output.fits n = true := decide_eq_true fit
  unfold ServiceQuoteResult.quote at price
  simp only [model,Liquidity.ask,coin,fits,↓reduceIte,ServiceSettlement.pricedModel,
    src.args.amount,price,Trade.priced]
  cases rs <;> simp [Liquidity.stop,eq_comm]

open Market
open ServiceReserve (atQuery)
open ServicePriceDenial (choice cost)

/-- Select the branch from the actual token exit and the source policy.
    The 38 gas for a successful return from the read is accounted for even
    when there is too little gas to reach the arithmetic instructions. -/
def refusalFee (limits : ServicePriceLimits.Targets) (call : ServiceTradeEntry.Call)
    (v : Snapshot) (reject exit : Nat) (reply : Exit) : Option Nat :=
  let t := trade call v
  match PeerCall.result reply with
  | none => some 32
  | some n =>
    match ServiceQuoteResult.quote v t.direction t.exact n with
    | .failure why => some (38 + (ServicePriceInputs.charge reject exit t.direction t.exact
        (.failure why) + 5))
    | .success x => match (choice limits call v x).2 with
      | .denied => some (38 + cost limits call v reject exit x)
      | _ => none

variable {j : State} {f : World.Frame} {b : Process} {code : EVM.Bytes}
  {pc reject exit resume head fee : Nat} {s : ServiceReserve.Site} {xs : List Nat}
  {raw : List Nat} {deps : DSL.Service.Imports} {to : Address}
  {perform gas sendEth collect ethPaid tokenPaid : Nat}

def Receipt (j : State) (f : World.Frame) (prog : Program) (call : ServiceTradeEntry.Call)
    (b q : Process) (token : Address) (head ret : Nat) (xs : List Nat) (a : Outcome) (fee : Nat) : Prop :=
  ∃ o, run j f = some o ∧ Gate.rejected j (Query.finish q token head ret xs a) fee = some o ∧
      o.pending = j ∧ o.exit.success = false ∧
      ServiceRouteSource.Reads b.env.owner [ServiceReserveHistory.answer a.exit]
        [ServiceReserveHistory.event b.env.owner token a.exit] o.observed ∧
      Denied prog call (snapshot b) token (ServiceReserveHistory.answer a.exit)

def Refusals (j : State) (f : World.Frame) (prog : Program) (limits : ServicePriceLimits.Targets)
    (call : ServiceTradeEntry.Call) (b : Process) (token : Address) (pc reject exit : Nat)
    (s : ServiceReserve.Site) (head : Nat) (xs : List Nat) : Prop :=
  let q := atQuery b pc s head xs
  StaticRead.fee (Query.ready q) token ≤ (Query.ready q).env.gas →
  q.journal.depth + 1 ≤ 1024 →
  ∀ a, run (Query.entry q token) (Query.child q token) = some a →
    ∀ fee, refusalFee limits call (snapshot b) reject exit a.exit = some fee →
    Receipt j f prog call b q token head s.reserve xs a fee

theorem combine (j : State) (p : Process) (ret : Nat) (ys : List Nat) (fee : Nat)
    (cost : Nat := 38) :
    Market.Exact.low j p cost (Gate.rejected j (Gate.back p ret ys cost) fee) =
      Gate.rejected j p (cost + fee) := by
  simp only [Market.Exact.low,Gate.rejected,Gate.back,next,Nat.sub_sub]
  split <;> split <;> first | rfl | omega | split <;> first | rfl | omega

private theorem receipt (checked : ServiceReserve.Checked code pc reject s)
    (owner : b.journal.ledger.code b.env.owner = code) (before : b.observations = [])
    {a : Outcome} (ran : run (Query.entry (atQuery b pc s head xs) token)
        (Query.child (atQuery b pc s head xs) token) = some a)
    (parent : run j f = Gate.rejected j
      (Query.finish (atQuery b pc s head xs) token head s.reserve xs a) fee)
    (source : Denied prog call (snapshot b) token (ServiceReserveHistory.answer a.exit)) :
    Receipt j f prog call b (atQuery b pc s head xs) token head s.reserve xs a fee := by
  let q := atQuery b pc s head xs
  obtain ⟨o,eq,restore,bad⟩ : ∃ o,
      Gate.rejected j (Query.finish q token head s.reserve xs a) fee = some o ∧
      o.pending = j ∧ o.exit.success = false := by
    unfold Gate.rejected
    split <;> exact ⟨_,rfl,rfl,rfl⟩
  refine ⟨o,parent.trans eq,eq,restore,bad,?_,source⟩
  exact ServiceReserveHistory.rejected_reads (j := j) (q := q) (token := token)
    (reject := reject) (cost := fee) (head := head) (ret := s.reserve) (xs := xs)
    (a := a) (o := o) ran
    (by change Gate.Installed (b.journal.ledger.code b.env.owner) _
        rw [owner]; exact checked.gate) (Gate.acquired b) before eq

theorem certify (checked : ServiceReserve.Checked code pc reject s)
    (img : image b = code) (owner : b.journal.ledger.code b.env.owner = code)
    (asset : (project b.journal b.env.owner).current 0 = token.val)
    (before : b.observations = []) (rw : b.env.readOnly = false)
    (src : Source limits prog call (snapshot b))
    (path : let t := trade call (snapshot b)
            run j f = ServiceQuoteResult.outcome j b token pc reject exit s resume
              t.direction t.exact head xs
              (ServiceSettlement.outcome raw deps code reject limits perform gas sendEth collect
                ethPaid tokenPaid j token to t.direction t.exact t.limit)) :
    Refusals j f prog limits call b token pc reject exit s head xs := by
  intro access depth a ran charge hit
  let q := atQuery b pc s head xs
  let v := snapshot b
  let t := trade call v
  let c := ServiceSettlement.outcome raw deps code reject limits perform gas sendEth collect
    ethPaid tokenPaid j token to t.direction t.exact t.limit
  let k := ServiceQuoteResult.priced j v t.direction t.exact reject exit resume head xs c
  change run j f = ServiceQuoteResult.readReserve j b token pc s head xs k at path
  suffices h : run j f = Gate.rejected j (Query.finish q token head s.reserve xs a) charge ∧
      Denied prog call v token (ServiceReserveHistory.answer a.exit) from
    receipt (j := j) (f := f) (fee := charge) (head := head) (xs := xs)
    (token := token) (a := a) checked owner before ran h.1 h.2
  unfold refusalFee at hit
  cases value : PeerCall.result a.exit with
  | none =>
    have fail : ServiceReserveHistory.Failure q token a := ⟨access,depth,ran,value⟩
    simp only [value,Option.some.injEq] at hit
    subst charge
    refine ⟨?_,src.failedReply value⟩
    exact path.trans ((ServiceQuoteResult.readReserve_failure (p := b) (pc := pc)
        (s := s) (head := head) (xs := xs) rw fail j k).trans (fail.rejected j head s.reserve xs).symm)
  | some n =>
    have fuel : 2 ≤ q.env.gas - Query.fee q := Nat.le_trans (Nat.le_add_right 2 _) access
    have prepare : Query.fee q ≤ q.env.gas := by omega
    have acquire : 122 ≤ b.env.gas := by
      change 2 ≤ b.env.gas - 105 - 17 - Query.fee q at fuel
      omega
    obtain ⟨ans,next⟩ := ServicePriceDenial.answered (b := b) (query := pc)
      (s := s) (head := head) (xs := xs) (a := a)
      img asset rw acquire prepare access depth ran value j k
    unfold ServiceReserveHistory.answer
    rw [PeerCall.reply.mp value]
    simp only [value] at hit
    cases price : ServiceQuoteResult.quote (snapshot b) (trade call (snapshot b)).direction
        (trade call (snapshot b)).exact n with
    | failure why =>
      simp only [price,Option.some.injEq] at hit
      subst charge
      refine ⟨?_,src.failedPrice ans.history.fit price⟩
      · rw [path,next]
        unfold k ServiceQuoteResult.priced
        rw [price]
        exact combine j _ _ _ _
    | success x =>
      cases bad : (choice limits call (snapshot b) x).2 <;> simp [price,bad] at hit
      subst charge
      refine ⟨?_,ServicePriceDenial.denied src.reduced src.verified src.shape src.args
        src.valid src.sender src.agree ans.history.fit price bad⟩
      · rw [path,next]
        have guard := ServicePriceDenial.priced_denied (raw := raw) (deps := deps)
          (code := code) (reject := reject) (exit := exit) (resume := resume)
          (head := head) (xs := xs) (j := j) (token := token) (to := to)
          (perform := perform) (gas := gas) (sendEth := sendEth) (collect := collect)
          (ethPaid := ethPaid) (tokenPaid := tokenPaid) ans.snap price bad
        change k _ n = _ at guard
        rw [guard]
        exact combine j _ _ _ _

end ServiceTradeRefusal
end FormalEVM.IR.Auto
