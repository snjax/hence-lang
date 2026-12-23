import Hence.Market.Layout
import Hence.Market.OrderProgress
import Hence.Market.Exact.Progress

/-! Token sales first pay ETH, then call transferFrom. The forecast uses
    the order, reserves, recipient code, balance and allowance. Rely on it only
    if the metered check confirms all reached child answers, including actual
    REVERT for a declined payment or an underfunded transfer. -/
namespace Hence.Market.Direct.Sell
open World World.Execution IR.Auto Meter Exact.Sufficient
set_option maxRecDepth 35000
attribute [local irreducible] run project TokenPeers.reserve
abbrev Fill := Order.Fill

def supported : Arm → Bool
  | .token .. => true
  | _ => false

def exactOutput : Arm → Bool
  | .token .output _ => true
  | _ => false

def allowance (j : State) (f : Frame) (x : Address) :=
  j.ledger.state.current x (Hence.Token.allowanceSlot f.sender.val f.owner.val)

def funded (j : State) (f : Frame) (x : Address) (sold : Nat) :=
  decide (sold ≤ allowance j f x ∧ sold ≤ TokenPeers.reserve j f.sender x)

private def collectFill (j : State) (f : Frame) (x : Address) (a : Fill) :=
  if funded j f x a.sold then some a else none

private def payoutFill (j : State) (f : Frame) (x dst : Address) (a : Fill) :=
  if j.ledger.code dst == [] then collectFill j f x a else none

private def fill (j : State) (f : Frame) (x : Address) (d : Snapshot) (k : Arm) (n : Nat) :=
  let settle := payoutFill j f x (recipient d k)
  if exactOutput k then
    if saleOK .output n (k.trade d).limit then settle ⟨n,(k.trade d).amount,n⟩ else none
  else if saleOK .input (k.trade d).limit n then settle ⟨(k.trade d).amount,n,n⟩ else none

def predict (j : State) (f : Frame) (x : Address) (d : Snapshot) (k : Arm) (reserve : Nat) :=
  Order.predict d k reserve (fill j f x d k)

def pulled (j b : State) (f : Frame) (x : Address) (sold : Nat) :=
  Order.moved j b f.sender x f.owner sold ∧
    allowance b f x = (if allowance j f x = EVM.modulus - 1 then allowance j f x else allowance j f x - sold)

instance (j b : State) (f : Frame) (x : Address) (sold : Nat) :
    Decidable (pulled j b f x sold) := by unfold pulled; infer_instance

def paid (j b : State) (f : Frame) (dst : Address) (n gas : Nat) :=
  f.owner ≠ f.sender ∧ f.owner ≠ dst ∧
    b.ledger.balance f.owner + n = j.ledger.balance f.owner ∧
    b.ledger.balance dst = j.ledger.balance dst + n + (if dst = f.sender then gas else 0) ∧
    b.ledger.balance f.sender = j.ledger.balance f.sender + (if f.sender = dst then n else 0) + gas

instance (j b : State) (f : Frame) (dst : Address) (n gas : Nat) :
    Decidable (paid j b f dst n gas) := by unfold paid; infer_instance

private def soldFill (j : State) (f : Frame) (x dst : Address) (a : Fill) (o : Outcome) :=
  o.exit = .returned (EVM.write 32 a.result) ∧
    pulled j o.pending f x a.sold ∧ paid j o.pending f dst a.bought 0

private def collectReady (j : State) (f : Frame) (x dst : Address) (a : Fill) (p : Process) :=
  let tail := [a.sold,a.bought,a.result,dst.val]
  let r := Transfer.Request.transferFrom p.env.sender p.env.owner a.sold
  let q := next p 17 (Token.start r Layout.ethPaid tail p.cpu.memory) p.journal
  decide (17 ≤ p.env.gas) &&
    if funded j f x a.sold then
      transfer q x r Layout.ethPaid tail fun t =>
        decide (2023 ≤ t.env.gas ∧ pulled j t.journal f x a.sold ∧ paid j t.journal f dst a.bought 0)
    else transferReverted q x r Layout.ethPaid tail

private def payoutReady (j : State) (f : Frame) (x dst : Address) (a : Fill) (p : Process) :=
  let tail := [a.sold,a.bought,a.result,dst.val]
  let q := next p 17 ⟨Layout.sendEth,0::dst.val::a.bought::0::0::0::0::tail,p.cpu.memory⟩ p.journal
  decide (17 ≤ p.env.gas) &&
    if j.ledger.code dst == [] then
      Exact.Sufficient.send q dst a.bought tail (collectReady j f x dst a)
    else dst != p.env.owner && Exact.receiver p.journal.ledger.code dst &&
      sendReverted q dst a.bought tail

private def ready (j : State) (f : Frame) (x : Address) (d : Snapshot) (k : Arm)
    (n : Nat) (q : Process) :=
  let dst := recipient d k
  let pay := fun (fee : Nat) (a : Fill) =>
    let t := next q fee ⟨Layout.payEth,[a.sold,a.bought,n,dst.val],q.cpu.memory⟩ q.journal
    decide (fee ≤ q.env.gas) && payoutReady j f x dst a t
  if exactOutput k then
    if saleOK .output n (k.trade d).limit then pay (saleCost .output) ⟨n,(k.trade d).amount,n⟩ else decide (saleFailure .output + 5 ≤ q.env.gas)
  else if saleOK .input (k.trade d).limit n then pay (saleCost .input) ⟨(k.trade d).amount,n,n⟩ else decide (saleFailure .input + 5 ≤ q.env.gas)

/-- No parent run. For a successful payout require a code-free non-precompile.
    For a rejecting contract require coverage of the empty calldata path. -/
def check (j : State) (f : Frame) (k : Arm) :=
  supported k && Order.check j f k (ready j f (token j f.owner) (snapshot (start j f)) k)

variable {j : State} {f : Frame} {x dst : Address} {d : Snapshot} {k : Arm} {p : Process}
    {a : Fill}

private theorem collected (pass : collectReady j f x dst a p = true) :
    Ensures (Order.matchesOrder j (soldFill j f x dst) (collectFill j f x a))
      (collect j x a.sold a.bought a.result dst p) := by
  obtain ⟨fee,ok⟩ := Bool.and_eq_true_iff.mp pass
  rw [collect,Exact.low,ite_eq_right (Nat.not_lt.mpr (of_decide_eq_true fee))]
  unfold collectFill
  split <;> rename_i h <;> simp only [h,↓reduceIte] at ok
  · refine transfer_sound ok ?_
    intro q ready
    obtain ⟨gas,storage,balances⟩ := of_decide_eq_true ready
    rw [Gate.finalResult,ite_eq_right (Nat.not_lt.mpr gas)]
    refine ⟨_,rfl,rfl,?_,?_⟩
    · unfold pulled Order.moved TokenPeers.reserve allowance at *
      exact storage
    · unfold paid at *
      exact balances
  · exact transferReverted_sound ok

private theorem paidOut (pass : payoutReady j f x dst a p = true) :
    Ensures (Order.matchesOrder j (soldFill j f x dst) (payoutFill j f x dst a))
      (payout j x a.sold a.bought a.result dst p) := by
  obtain ⟨fee,ok⟩ := Bool.and_eq_true_iff.mp pass
  rw [payout,Exact.low,ite_eq_right (Nat.not_lt.mpr (of_decide_eq_true fee))]
  unfold payoutFill
  split <;> rename_i h <;> simp only [h,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at ok
  · exact send_sound ok (fun _ => collected)
  · exact sendReverted_sound ok.2

private theorem sale (j : State) (x dst : Address) (d : Snapshot) (k : Arm) (n : Nat)
    (p : Process) (ok : supported k = true) :
    settle j x d k n dst p =
      if exactOutput k then
        limit j p (saleOK .output n (k.trade d).limit) (saleCost .output) (saleFailure .output) ⟨Layout.payEth,[n,(k.trade d).amount,n,dst.val],p.cpu.memory⟩
          (payout j x n (k.trade d).amount n dst)
      else limit j p (saleOK .input (k.trade d).limit n) (saleCost .input) (saleFailure .input)
        ⟨Layout.payEth,[(k.trade d).amount,n,n,dst.val],p.cpu.memory⟩ (payout j x (k.trade d).amount n n dst) := by
  cases k <;> (try cases ‹DSL.Exchange.Exact›) <;>
    simp only [supported,exactOutput,settle,Bool.false_eq_true,↓reduceIte] at ok ⊢

attribute [local irreducible] Arm.trade Arm.quoteFee Arm.result Arm.accepted EVM.read

private theorem sound (ok : supported k = true) :
    Order.Sound j x d k (ready j f x d k) (fill j f x d k) (soldFill j f x (recipient d k)) := by
  intro n p pass
  rw [sale _ _ _ _ _ _ _ ok]
  simp only [ready] at pass
  simp only [fill]
  split <;> rename_i mode <;> simp only [mode,Bool.false_eq_true,↓reduceIte,limit] at pass ⊢ <;>
    split <;> rename_i enough <;> simp only [enough,↓reduceIte,Bool.and_eq_true] at pass ⊢
  all_goals first
    | exact Exact.Sufficient.reject pass
    | rw [Exact.low,ite_eq_right (Nat.not_lt.mpr (of_decide_eq_true pass.1))]
      exact paidOut pass.2

def expected (j : State) (f : Frame) (k : Arm) :=
  let x := token j f.owner
  let d := snapshot (start j f)
  Order.matchesOrder j (soldFill j f x (recipient d k))
    (predict j f x d k (TokenPeers.reserve j f.owner x))

theorem checked (pass : check j f k = true) :
    supported k = true ∧ Ensures (expected j f k) (execute k j f) := by
  obtain ⟨ok,cont⟩ := Bool.and_eq_true_iff.mp pass
  exact ⟨ok,Order.checked cont (sound ok)⟩

end Hence.Market.Direct.Sell

namespace Hence.Market.Replay.Next
open World World.Execution IR.Auto IR.Auto.ServiceReplay
open Market.Direct
set_option maxRecDepth 35000
attribute [local irreducible] run project Market.Direct.execute

def checkSale := checkOrder Sell.check

def saleFill (k : State) (i : Request) (arm : Arm) :=
  let j := i.credit k
  let x := Market.Direct.Meter.token j i.frame.owner
  Sell.predict j i.frame x (snapshot (start j i.frame)) arm (TokenPeers.reserve j i.frame.owner x)

def saleRecipient := tradeRecipient

/-- Failure restores the entire pre-frame storage and all balances apart
    from gas settlement. In particular no earlier stipend payment survives. -/
def RolledBack (k : State) (i : Request) (o : Outcome) : Prop :=
  o.exit = .reverted [] ∧ o.pending = i.credit k ∧
  (i.settle k o).ledger.state.current = k.ledger.state.current ∧
  ∀ a, (i.settle k o).ledger.balance a = (i.before k).ledger.balance a +
    (if a = i.frame.sender then (i.limit - i.used o (i.before k)) * i.fee.getD 0 else 0)

theorem rolledBack {k : State} {i : Request} {o : Outcome}
    (keep : i.keep = true) (result : Exact.Sufficient.Rejected (i.credit k) o) :
    RolledBack k i o := by
  refine ⟨result.1,result.2,?_,?_⟩
  · simp [i.settled,keep,Attempt.finish,Exit.success,result.1,i.opened]
  · intro a
    cases fee : i.fee <;> by_cases same : a = i.frame.sender <;>
      simp [Request.settle,keep,Attempt.finish,Exit.success,result.1,fee,same]

def Sold (k : State) (i : Request) (arm : Arm) (o : Outcome) : Prop :=
  match saleFill k i arm with
  | none => RolledBack k i o
  | some a =>
    o.exit = .returned (EVM.write 32 a.result) ∧
    Sell.pulled k (i.settle k o) i.frame (Market.Direct.Meter.token (i.credit k) i.frame.owner) a.sold ∧
    Sell.paid (i.credit k) (i.settle k o) i.frame (saleRecipient k i arm) a.bought
      ((i.limit - i.used o o.pending) * i.fee.getD 0)

private theorem paidSettled {k : State} {i : Request} {o : Outcome} {dst : Address} {n : Nat}
    (keep : i.keep = true) (ok : o.exit.success = true)
    (paid : Sell.paid (i.credit k) o.pending i.frame dst n 0) :
    Sell.paid (i.credit k) (i.settle k o) i.frame dst n
      ((i.limit - i.used o o.pending) * i.fee.getD 0) := by
  obtain ⟨distinct,other,pool,receiver,sender⟩ := paid
  cases fee : i.fee <;> by_cases same : dst = i.frame.sender <;>
    simp [Sell.paid,Request.settle,keep,Attempt.finish,ok,fee,distinct,other,pool,receiver,sender,same]

def Sales (who : List Nat) (tokens : List Address) (owner : Address) (k : State) : Prop :=
  ∀ i, checkSale who tokens owner k i = true →
    ∃ arm o, swapArm i.frame = some arm ∧ Sell.supported arm = true ∧
      driveJournal k [i] = some ([i.record k o],i.settle k o) ∧ Sold k i arm o

theorem sales {who : List Nat} {tokens : List Address} {owner : Address} {k : State}
    (h : Swaps who owner k) : Sales who tokens owner k := by
  intro i pass
  simp only [checkSale,checkOrder,Bool.and_eq_true,Option.any_eq_true] at pass
  obtain ⟨⟨⟨ok,keep⟩,_⟩,arm,sel,pass⟩ := pass
  obtain ⟨active,o,done,result⟩ := Sell.checked pass
  have ran := (swap_selected ok sel).trans (congrArg some done)
  refine ⟨arm,o,sel,active,h i (some o) ran,?_⟩
  change Order.matchesOrder _ _ (saleFill k i arm) o at result
  unfold Sold
  cases amt : saleFill k i arm with
  | none =>
    rw [amt] at result
    exact rolledBack keep result
  | some a =>
    rw [amt] at result
    refine ⟨result.1,?_,paidSettled keep (by rw [result.1]; rfl) result.2.2⟩
    have paid := result.2.1
    simp only [Sell.pulled,Order.moved,TokenPeers.reserve,Sell.allowance,i.slots] at paid
    simp [Sell.pulled,Order.moved,TokenPeers.reserve,Sell.allowance,i.settled,keep,Attempt.finish,
      Exit.success,result.1]
    exact paid

end Hence.Market.Replay.Next
