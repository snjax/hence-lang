import Hence.Market.OrderProgress

/-! Determine the economic result of ETH purchases, including
    empty calldata. Compute the amount from the pre-call reserve and order.
    Check the metered path and only the children reached on that path. -/
namespace Hence.Market.Direct.Buy
open World World.Execution IR.Auto Meter Exact.Sufficient
set_option maxRecDepth 35000
set_option maxHeartbeats 550000
attribute [local irreducible] run project TokenPeers.reserve

def supported : Arm → Bool
  | .ether .. | .receive => true
  | _ => false

def exactOutput : Arm → Bool
  | .ether .output _ => true
  | _ => false

abbrev Fill := Order.Fill
abbrev moved := Order.moved

private def fill (d : Snapshot) (k : Arm) (n : Nat) : Option Fill :=
  if exactOutput k then
    if n ≤ d.input.value then some ⟨n,(k.trade d).amount,n⟩ else none
  else if payoutOK (k.trade d).limit n then some ⟨d.input.value,n,n⟩ else none

/-- None predicts an empty REVERT, including invalid orders and slippage.
    No call, gas or journal outcomes are inputs to the prediction. -/
def predict (d : Snapshot) (k : Arm) (reserve : Nat) : Option Fill :=
  Order.predict d k reserve (fill d k)

/-- From the credited frame entry, ETH flows back to the sender in two
    separate amounts. Only gas settlement contributes the second amount. -/
def cash (j b : State) (f : Frame) (refund gas : Nat) :=
  f.owner ≠ f.sender ∧ b.ledger.balance f.owner + refund = j.ledger.balance f.owner ∧
    b.ledger.balance f.sender = j.ledger.balance f.sender + refund + gas

instance (j b : State) (f : Frame) (refund gas : Nat) :
    Decidable (cash j b f refund gas) := by unfold cash; infer_instance

private def deliveredFill (j : State) (f : Frame) (x dst : Address) (a : Fill) (o : Outcome) : Prop :=
  o.exit = .returned (if f.data.length = 0 then [] else EVM.write 32 a.result) ∧
    moved j o.pending f.owner x dst a.bought ∧ cash j o.pending f (f.value - a.sold) 0

def matchesOrder (j : State) (f : Frame) (x dst : Address) :=
  Order.matchesOrder j (deliveredFill j f x dst)

private def deliverable (j : State) (f : Frame) (x dst : Address) (a : Fill) (p : Process) :=
  let tail := [a.bought,a.sold,a.result,dst.val]
  let r := Transfer.Request.transfer dst a.bought
  decide (21 ≤ p.env.gas) &&
    transfer (next p 21 (Token.start r 2368 tail p.cpu.memory) p.journal) x r 2368 tail fun q =>
      decide ((if q.env.data.length = 0 then 2007 else 2030) ≤ q.env.gas ∧
        q.env.data.length = f.data.length ∧ Buy.moved j q.journal f.owner x dst a.bought ∧
        cash j q.journal f (f.value - a.sold) 0)

private def afterRefund (j : State) (f : Frame) (x dst : Address) (sold bought : Nat)
    (p : Process) :=
  let q := next p 10 ⟨2358,[bought,sold,sold,dst.val],p.cpu.memory⟩ p.journal
  decide (10 ≤ p.env.gas) && deliverable j f x dst ⟨sold,bought,sold⟩ q

private def refundReady (j : State) (f : Frame) (x dst : Address) (sold bought : Nat)
    (p : Process) :=
  let diff := p.env.value - sold
  let tail := [sold,dst.val]
  let ok := afterRefund j f x dst sold bought
  if 0 < diff then
    let q := next p 41 ⟨2348,0::p.env.sender.val::diff::0::0::0::0::tail,p.cpu.memory⟩ p.journal
    decide (41 ≤ p.env.gas) && Exact.Sufficient.send q p.env.sender diff tail ok
  else decide (21 ≤ p.env.gas) && ok (next p 21 ⟨2353,tail,p.cpu.memory⟩ p.journal)

private def ready (j : State) (f : Frame) (x : Address) (d : Snapshot) (k : Arm)
    (n : Nat) (q : Process) :=
  let m := q.cpu.memory
  let dst := recipient d k
  if exactOutput k then
    if n ≤ d.input.value then
      let t := next q 22 ⟨2332,[n,dst.val],m⟩ q.journal
      decide (22 ≤ q.env.gas) && refundReady j f x dst n (k.trade d).amount t
    else decide (22+5 ≤ q.env.gas)
  else if payoutOK (k.trade d).limit n then
    let t := next q 42 ⟨2358,[n,d.input.value,n,dst.val],m⟩ q.journal
    decide (42 ≤ q.env.gas) && deliverable j f x dst ⟨d.input.value,n,n⟩ t
  else decide (payoutFailure+5 ≤ q.env.gas)

/-- The only child code run by this check is the installed token.
    A positive refund additionally requires an empty-code recipient. -/
def check (j : State) (f : Frame) (k : Arm) :=
  supported k && Order.check j f k (ready j f (token j f.owner) (snapshot (start j f)) k)

variable {j : State} {f : Frame} {x dst : Address} {d : Snapshot} {k : Arm} {p : Process}
    {sold bought : Nat} {a : Fill}

private theorem delivered (pass : deliverable j f x dst a p = true) :
    Ensures (matchesOrder j f x dst (some a)) (Meter.deliver j x a.sold a.bought a.result dst p) := by
  obtain ⟨fee,ok⟩ := Bool.and_eq_true_iff.mp pass
  simp only [Meter.deliver,Exact.low,Nat.not_lt.mpr (of_decide_eq_true fee),↓reduceIte]
  refine transfer_sound ok ?_
  intro q ready
  obtain ⟨gas,len,storage,balances⟩ := of_decide_eq_true ready
  rw [Gate.finalResult,ite_eq_right (Nat.not_lt.mpr gas)]
  refine ⟨_,rfl,?_,?_,?_⟩
  · dsimp only; rw [len]
  · unfold moved Order.moved TokenPeers.reserve at *
    exact storage
  · unfold cash at *
    exact balances

private theorem settledBuy (pass : afterRefund j f x dst sold bought p = true) :
    Ensures (matchesOrder j f x dst (some ⟨sold,bought,sold⟩)) (settleBuy j x sold bought dst p) := by
  obtain ⟨fee,ok⟩ := Bool.and_eq_true_iff.mp pass
  rw [settleBuy,Exact.low,ite_eq_right (Nat.not_lt.mpr (of_decide_eq_true fee))]
  exact delivered ok

private theorem refunded (pass : refundReady j f x dst sold bought p = true) :
    Ensures (matchesOrder j f x dst (some ⟨sold,bought,sold⟩)) (refund j x sold bought dst p) := by
  simp only [refundReady] at pass
  simp only [refund]
  split <;> rename_i h <;> simp only [h,↓reduceIte,Bool.and_eq_true] at pass <;>
    rw [Exact.low,ite_eq_right (Nat.not_lt.mpr (of_decide_eq_true pass.1))]
  · exact send_sound pass.2 (fun _ => settledBuy)
  · exact settledBuy pass.2

private theorem sale (j : State) (x dst : Address) (d : Snapshot) (k : Arm) (n : Nat)
    (p : Process) (ok : supported k = true) :
    settle j x d k n dst p =
      if exactOutput k then
        limit j p (n ≤ d.input.value) 22 22 ⟨2332,[n,dst.val],p.cpu.memory⟩
          (refund j x n (k.trade d).amount dst)
      else limit j p (payoutOK (k.trade d).limit n) 42 payoutFailure
        ⟨2358,[n,d.input.value,n,dst.val],p.cpu.memory⟩ (Meter.deliver j x d.input.value n n dst) := by
  cases k <;> (try cases ‹DSL.Exchange.Exact›) <;>
    simp only [supported,exactOutput,settle,Bool.false_eq_true,↓reduceIte] at ok ⊢

attribute [local irreducible] Arm.trade Arm.quoteFee Arm.result Arm.accepted EVM.read

private theorem sound (ok : supported k = true) :
    Order.Sound j x d k (ready j f x d k) (fill d k) (deliveredFill j f x (recipient d k)) := by
  intro n p pass
  rw [sale _ _ _ _ _ _ _ ok]
  simp only [ready] at pass
  simp only [fill]
  split <;> rename_i mode <;> simp only [mode,Bool.false_eq_true,↓reduceIte,limit] at pass ⊢ <;>
    split <;> rename_i enough <;> simp only [enough,↓reduceIte,Bool.and_eq_true] at pass ⊢
  · rw [Exact.low,ite_eq_right (Nat.not_lt.mpr (of_decide_eq_true pass.1))]
    exact refunded pass.2
  · exact Exact.Sufficient.reject pass
  · rw [Exact.low,ite_eq_right (Nat.not_lt.mpr (of_decide_eq_true pass.1))]
    exact delivered pass.2
  · exact Exact.Sufficient.reject pass

def expected (j : State) (f : Frame) (k : Arm) :=
  let x := token j f.owner
  let d := snapshot (start j f)
  matchesOrder j f x (recipient d k) (predict d k (TokenPeers.reserve j f.owner x))

theorem checked (pass : check j f k = true) :
    supported k = true ∧ Ensures (expected j f k) (execute k j f) := by
  obtain ⟨ok,cont⟩ := Bool.and_eq_true_iff.mp pass
  exact ⟨ok,Order.checked cont (sound ok)⟩

end Hence.Market.Direct.Buy

namespace Hence.Market.Replay.Next
open World World.Execution IR.Auto IR.Auto.ServiceReplay
open Market.Direct
set_option maxRecDepth 35000
attribute [local irreducible] run project Market.Direct.execute

def checkPurchase := checkOrder Buy.check

def purchaseFill (k : State) (i : Request) (arm : Arm) :=
  let j := i.credit k
  Buy.predict (snapshot (start j i.frame)) arm
    (TokenPeers.reserve j i.frame.owner (Market.Direct.Meter.token j i.frame.owner))

def purchaseAmount (k : State) (i : Request) (arm : Arm) :=
  (purchaseFill k i arm).map (·.result)

def purchaseRecipient := tradeRecipient

/-- Exact token and ETH effects after settlement. Gas returned on settlement
    is accounted separately from the ETH refund for an exact-output order. -/
def Purchased (k : State) (i : Request) (arm : Arm) (o : Outcome) : Prop :=
  match purchaseFill k i arm with
  | none => o.exit = .reverted [] ∧ (i.settle k o).ledger.state.current = k.ledger.state.current
  | some a =>
    o.exit = .returned (if i.frame.data.length = 0 then [] else EVM.write 32 a.result) ∧
    Buy.moved k (i.settle k o) i.frame.owner (Market.Direct.Meter.token (i.credit k) i.frame.owner)
      (purchaseRecipient k i arm) a.bought ∧
    Buy.cash (i.credit k) (i.settle k o) i.frame (i.frame.value - a.sold)
      ((i.limit - i.used o o.pending) * i.fee.getD 0)

private theorem cashSettled {k : State} {i : Request} {o : Outcome} {refund : Nat}
    (keep : i.keep = true) (ok : o.exit.success = true)
    (paid : Buy.cash (i.credit k) o.pending i.frame refund 0) :
    Buy.cash (i.credit k) (i.settle k o) i.frame refund
      ((i.limit - i.used o o.pending) * i.fee.getD 0) := by
  obtain ⟨distinct,pool,sender⟩ := paid
  cases fee : i.fee <;>
    simp [Buy.cash,Request.settle,keep,Attempt.finish,ok,fee,distinct,pool,sender]

def Purchases (who : List Nat) (tokens : List Address) (owner : Address) (k : State) : Prop :=
  ∀ i, checkPurchase who tokens owner k i = true →
    ∃ arm o, swapArm i.frame = some arm ∧ Buy.supported arm = true ∧
      driveJournal k [i] = some ([i.record k o],i.settle k o) ∧ Purchased k i arm o

theorem purchases {who : List Nat} {tokens : List Address} {owner : Address} {k : State}
    (h : Swaps who owner k) : Purchases who tokens owner k := by
  intro i pass
  simp only [checkPurchase,checkOrder,Bool.and_eq_true,Option.any_eq_true] at pass
  obtain ⟨⟨⟨ok,keep⟩,_⟩,arm,sel,pass⟩ := pass
  obtain ⟨active,o,done,result⟩ := Buy.checked pass
  have ran := (swap_selected ok sel).trans (congrArg some done)
  refine ⟨arm,o,sel,active,h i (some o) ran,?_⟩
  change Buy.matchesOrder _ _ _ _ (purchaseFill k i arm) o at result
  unfold Purchased
  cases amt : purchaseFill k i arm with
  | none =>
    rw [amt] at result
    refine ⟨result.1,?_⟩
    simp [i.settled,keep,Attempt.finish,Exit.success,result.1,i.opened]
  | some a =>
    rw [amt] at result
    refine ⟨result.1,?_,cashSettled keep (by rw [result.1]; rfl) result.2.2⟩
    have paid := result.2.1
    simp only [Buy.moved,Order.moved,TokenPeers.reserve,i.slots] at paid
    simp [Buy.moved,Order.moved,TokenPeers.reserve,i.settled,keep,Attempt.finish,Exit.success,result.1]
    exact paid

end Hence.Market.Replay.Next
