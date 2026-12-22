import Hence.Market.Exact.Sufficient
import Hence.Market.QuoteProgress
import Hence.Market.NextSwap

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

/-- Sold ETH, delivered tokens and ABI word. The word is the ETH price for
    exact output and the number of tokens for exact input. -/
structure Fill where
  sold : Nat
  bought : Nat
  result : Nat
  deriving Repr

/-- None predicts an empty REVERT, including invalid orders and slippage.
    No call, gas or journal outcomes are inputs to the prediction. -/
def predict (d : Snapshot) (k : Arm) (reserve : Nat) : Option Fill :=
  if k.accepted d then
    match k.result d reserve with
    | .failure _ => none
    | .success n =>
      if exactOutput k then
        if n ≤ d.input.value then some ⟨n,(k.trade d).amount,n⟩ else none
      else if (k.trade d).limit ≤ n then some ⟨d.input.value,n,n⟩ else none
  else none

def moved (j b : State) (owner x dst : Address) (n : Nat) : Prop :=
  TokenPeers.reserve b owner x + n = TokenPeers.reserve j owner x ∧
    TokenPeers.reserve b dst x = TokenPeers.reserve j dst x + n

instance (j b : State) (owner x dst : Address) (n : Nat) :
    Decidable (moved j b owner x dst n) := by unfold moved; infer_instance

/-- From the credited frame entry, ETH flows back to the sender in two
    separate amounts. Only gas settlement contributes the second amount. -/
def cash (j b : State) (f : Frame) (refund gas : Nat) :=
  f.owner ≠ f.sender ∧ b.ledger.balance f.owner + refund = j.ledger.balance f.owner ∧
    b.ledger.balance f.sender = j.ledger.balance f.sender + refund + gas

instance (j b : State) (f : Frame) (refund gas : Nat) :
    Decidable (cash j b f refund gas) := by unfold cash; infer_instance

def matchesOrder (j : State) (f : Frame) (x dst : Address)
    (want : Option Fill) (o : Outcome) : Prop :=
  match want with
  | none => o.exit = .reverted [] ∧ o.pending = j
  | some a => o.exit = .returned (if f.data.length = 0 then [] else EVM.write 32 a.result) ∧
      moved j o.pending f.owner x dst a.bought ∧ cash j o.pending f (f.value - a.sold) 0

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

private def quoteReady (j : State) (f : Frame) (x : Address) (d : Snapshot) (k : Arm)
    (r : Nat) (p : Process) :=
  let m := p.cpu.memory
  let fee := k.quoteFee d r
  decide (EVM.read 32 m = r) &&
  match k.result d r with
  | .failure _ => decide (fee+5 ≤ p.env.gas)
  | .success n =>
    let q := next p fee ⟨k.price,n::k.stack d,m⟩ p.journal
    let dst := recipient d k
    decide (fee ≤ p.env.gas) &&
      if exactOutput k then
        if n ≤ d.input.value then
          let t := next q 22 ⟨2332,[n,dst.val],m⟩ q.journal
          decide (22 ≤ q.env.gas) && refundReady j f x dst n (k.trade d).amount t
        else decide (22+5 ≤ q.env.gas)
      else if (k.trade d).limit ≤ n then
        let t := next q 42 ⟨2358,[n,d.input.value,n,dst.val],m⟩ q.journal
        decide (42 ≤ q.env.gas) && deliverable j f x dst ⟨d.input.value,n,n⟩ t
      else decide (23+5 ≤ q.env.gas)

private def tradeReady (j : State) (f : Frame) (x : Address) (d : Snapshot) (k : Arm)
    (r : Nat) (p : Process) :=
  if k.accepted d then
    let q := requesting d k p
    decide (p.env.readOnly = false ∧ checkFee k + 122 ≤ p.env.gas ∧ Query.fee q ≤ q.env.gas) &&
      query q x (k.top d) k.reserve (k.rest d) (quoteReady j f x d k r)
  else decide (abortFee d k + 5 ≤ p.env.gas)

/-- The only child code run by this check is the installed token.
    A positive refund additionally requires an empty-code recipient. -/
def check (j : State) (f : Frame) (k : Arm) :=
  let x := token j f.owner
  let d := snapshot (start j f)
  let r := TokenPeers.reserve j f.owner x
  supported k && x != f.owner && !Calls.precompile x && j.ledger.code x == Hence.Token.code &&
    decide (j.ledger.state.transient f.owner 0 = 0 ∧ IR.GatedBucket.fee plan f ≤ f.gas) &&
    tradeReady j f x d k r (entered j f k.pc)

variable {j : State} {f : Frame} {x dst : Address} {d : Snapshot} {k : Arm} {p : Process}
    {r sold bought : Nat} {a : Fill}

private theorem reject {fee : Nat} (pass : decide (fee ≤ p.env.gas) = true) :
    Ensures (matchesOrder j f x dst none) (Gate.rejected j p fee) := by
  rw [Gate.rejected,ite_eq_right (Nat.not_lt.mpr (of_decide_eq_true pass))]
  exact ⟨_,rfl,rfl,rfl⟩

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
  · unfold moved TokenPeers.reserve at *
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
      else limit j p ((k.trade d).limit ≤ n) 42 23
        ⟨2358,[n,d.input.value,n,dst.val],p.cpu.memory⟩ (Meter.deliver j x d.input.value n n dst) := by
  cases k <;> (try cases ‹DSL.Exchange.Exact›) <;>
    simp only [supported,exactOutput,settle,Bool.false_eq_true,↓reduceIte] at ok ⊢

attribute [local irreducible] Arm.trade Arm.quoteFee Arm.result Arm.accepted EVM.read

private theorem pricedOrder (ok : supported k = true) (active : k.accepted d = true)
    (pass : quoteReady j f x d k r p = true) :
    Ensures (matchesOrder j f x (recipient d k) (predict d k r)) (priced j x d k p) := by
  simp only [quoteReady,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨reserve,pass⟩ := pass
  simp only [priced,predict,active,↓reduceIte,reserve]
  cases result : k.result d r with
  | failure => simp only [result] at pass; exact reject pass
  | success n =>
    simp only [result,Bool.and_eq_true] at pass ⊢
    rw [Exact.low,ite_eq_right (Nat.not_lt.mpr (of_decide_eq_true pass.1)),sale _ _ _ _ _ _ _ ok]
    split <;> rename_i mode <;> simp only [mode,Bool.false_eq_true,↓reduceIte,limit] at pass ⊢ <;>
      split <;> rename_i enough <;> simp only [enough,↓reduceIte,Bool.and_eq_true] at pass ⊢
    · rw [Exact.low,ite_eq_right (Nat.not_lt.mpr (of_decide_eq_true pass.2.1))]
      exact refunded pass.2.2
    · exact reject pass.2
    · rw [Exact.low,ite_eq_right (Nat.not_lt.mpr (of_decide_eq_true pass.2.1))]
      exact delivered pass.2.2
    · exact reject pass.2

private theorem traded (ok : supported k = true) (pass : tradeReady j f x d k r p = true) :
    Ensures (matchesOrder j f x (recipient d k) (predict d k r)) (trade j x d k p) := by
  unfold tradeReady at pass
  unfold trade
  split
  next active =>
    rw [ite_eq_left active] at pass
    obtain ⟨cost,cont⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨rw,head,fee⟩ := of_decide_eq_true cost
    simp only [rw,Bool.false_eq_true,↓reduceIte,Nat.not_lt.mpr head,Nat.not_lt.mpr fee,or_self]
    exact query_sound cont (fun _ => pricedOrder ok active)
  next invalid =>
    simp only [invalid,predict] at pass ⊢
    exact reject pass

def expected (j : State) (f : Frame) (k : Arm) :=
  let x := token j f.owner
  let d := snapshot (start j f)
  matchesOrder j f x (recipient d k) (predict d k (TokenPeers.reserve j f.owner x))

theorem checked (pass : check j f k = true) :
    supported k = true ∧ Ensures (expected j f k) (execute k j f) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨⟨ok,_⟩,_⟩,_⟩,free,fee⟩,cont⟩ := pass
  rw [execute,ite_eq_left free,ite_eq_right (Nat.not_lt.mpr fee)]
  exact ⟨ok,traded ok cont⟩

end Hence.Market.Direct.Buy

namespace Hence.Market.Replay.Next
open World World.Execution IR.Auto IR.Auto.ServiceReplay
open Market.Direct
set_option maxRecDepth 35000
attribute [local irreducible] run project Market.Direct.execute

def checkPurchase (who : List Nat) (tokens : List Address) (owner : Address)
    (k : State) (i : Request) : Bool :=
  eligible who owner k i && i.keep && tokens.contains (Market.Direct.Meter.token k owner) &&
    (swapArm i.frame).any fun arm => Buy.check (i.credit k) i.frame arm

def purchaseFill (k : State) (i : Request) (arm : Arm) :=
  let j := i.credit k
  Buy.predict (snapshot (start j i.frame)) arm
    (TokenPeers.reserve j i.frame.owner (Market.Direct.Meter.token j i.frame.owner))

def purchaseAmount (k : State) (i : Request) (arm : Arm) :=
  (purchaseFill k i arm).map (·.result)

def purchaseRecipient (k : State) (i : Request) (arm : Arm) :=
  Market.Direct.Meter.recipient (snapshot (start (i.credit k) i.frame)) arm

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
  simp only [checkPurchase,Bool.and_eq_true,Option.any_eq_true] at pass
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
    simp only [Buy.moved,TokenPeers.reserve,i.slots] at paid
    simp [Buy.moved,TokenPeers.reserve,i.settled,keep,Attempt.finish,Exit.success,result.1]
    exact paid

end Hence.Market.Replay.Next
