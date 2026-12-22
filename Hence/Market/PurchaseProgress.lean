import Hence.Market.Exact.Sufficient
import Hence.Market.QuoteProgress
import Hence.Market.NextSwap

/-! Determine the economic result of exact-input ETH purchases, including
    empty calldata. Compute the amount from the pre-call reserve and order.
    Check the metered path and only the children reached on that path. -/
namespace Hence.Market.Direct.Buy
open World World.Execution IR.Auto Meter Exact.Sufficient
set_option maxRecDepth 35000
set_option maxHeartbeats 550000
attribute [local irreducible] run project TokenPeers.reserve

def supported : Arm → Bool
  | .ether .input _ | .receive => true
  | _ => false

/-- None predicts an empty REVERT, including invalid orders and slippage.
    No call, gas or journal outcomes are inputs to the prediction. -/
def predict (d : Snapshot) (k : Arm) (reserve : Nat) : Option Nat :=
  if k.accepted d then
    match k.result d reserve with
    | .failure _ => none
    | .success n => if (k.trade d).limit ≤ n then some n else none
  else none

def moved (j b : State) (owner x dst : Address) (n : Nat) : Prop :=
  TokenPeers.reserve b owner x + n = TokenPeers.reserve j owner x ∧
    TokenPeers.reserve b dst x = TokenPeers.reserve j dst x + n

instance (j b : State) (owner x dst : Address) (n : Nat) :
    Decidable (moved j b owner x dst n) := by unfold moved; infer_instance

def matchesOrder (j : State) (owner x dst : Address) (d : Snapshot)
    (want : Option Nat) (o : Outcome) : Prop :=
  match want with
  | none => o.exit = .reverted [] ∧ o.pending = j
  | some n => o.exit = .returned (if d.input.data.length = 0 then [] else EVM.write 32 n) ∧
      moved j o.pending owner x dst n

private def deliverable (j : State) (owner x dst : Address) (d : Snapshot) (n : Nat)
    (p : Process) :=
  let tail := [n,d.input.value,n,dst.val]
  let r := Transfer.Request.transfer dst n
  decide (21 ≤ p.env.gas) &&
    transfer (next p 21 (Token.start r 2368 tail p.cpu.memory) p.journal) x r 2368 tail fun q =>
      decide ((if q.env.data.length = 0 then 2007 else 2030) ≤ q.env.gas ∧
        q.env.data.length = d.input.data.length ∧ moved j q.journal owner x dst n)

private def quoteReady (j : State) (owner x : Address) (d : Snapshot) (k : Arm)
    (r : Nat) (p : Process) :=
  let m := p.cpu.memory
  let fee := k.quoteFee d r
  decide (EVM.read 32 m = r) &&
  match k.result d r with
  | .failure _ => decide (fee+5 ≤ p.env.gas)
  | .success n =>
    let q := next p fee ⟨k.price,n::k.stack d,m⟩ p.journal
    let dst := recipient d k
    let t := next q 42 ⟨2358,[n,d.input.value,n,dst.val],m⟩ q.journal
    decide (fee ≤ p.env.gas) &&
      if (k.trade d).limit ≤ n then
        decide (42 ≤ q.env.gas) && deliverable j owner x dst d n t
      else decide (23+5 ≤ q.env.gas)

private def tradeReady (j : State) (owner x : Address) (d : Snapshot) (k : Arm)
    (r : Nat) (p : Process) :=
  if k.accepted d then
    let q := requesting d k p
    decide (p.env.readOnly = false ∧ checkFee k + 122 ≤ p.env.gas ∧ Query.fee q ≤ q.env.gas) &&
      query q x (k.top d) k.reserve (k.rest d) (quoteReady j owner x d k r)
  else decide (abortFee d k + 5 ≤ p.env.gas)

/-- Only the installed token may be executed. Restrict its address before
    the first call, even for rejected orders with no child to run. -/
def check (j : State) (f : Frame) (k : Arm) :=
  let x := token j f.owner
  let d := snapshot (start j f)
  let r := TokenPeers.reserve j f.owner x
  supported k && x != f.owner && !Calls.precompile x && j.ledger.code x == Hence.Token.code &&
    decide (j.ledger.state.transient f.owner 0 = 0 ∧ IR.GatedBucket.fee plan f ≤ f.gas) &&
    tradeReady j f.owner x d k r (entered j f k.pc)

variable {j : State} {owner x dst : Address} {d : Snapshot} {k : Arm} {p : Process} {n r : Nat}

private theorem reject {fee : Nat} (pass : decide (fee ≤ p.env.gas) = true) :
    Ensures (matchesOrder j owner x dst d none) (Gate.rejected j p fee) := by
  rw [Gate.rejected,ite_eq_right (Nat.not_lt.mpr (of_decide_eq_true pass))]
  exact ⟨_,rfl,rfl,rfl⟩

private theorem delivered (pass : deliverable j owner x dst d n p = true) :
    Ensures (matchesOrder j owner x dst d (some n)) (Meter.deliver j x d.input.value n n dst p) := by
  obtain ⟨fee,ok⟩ := Bool.and_eq_true_iff.mp pass
  simp only [Meter.deliver,Exact.low,Nat.not_lt.mpr (of_decide_eq_true fee),↓reduceIte]
  refine transfer_sound ok ?_
  intro q ready
  obtain ⟨gas,len,storage⟩ := of_decide_eq_true ready
  rw [Gate.finalResult,ite_eq_right (Nat.not_lt.mpr gas)]
  refine ⟨_,rfl,?_,?_⟩
  · dsimp only; rw [len]
  · unfold moved TokenPeers.reserve at *
    exact storage

private theorem sale (j : State) (x dst : Address) (d : Snapshot) (k : Arm) (n : Nat)
    (p : Process) (ok : supported k = true) :
    settle j x d k n dst p = limit j p ((k.trade d).limit ≤ n) 42 23
      ⟨2358,[n,d.input.value,n,dst.val],p.cpu.memory⟩ (Meter.deliver j x d.input.value n n dst) := by
  cases k <;> (try cases ‹DSL.Exchange.Exact›) <;> first | contradiction | rfl

attribute [local irreducible] Arm.trade Arm.quoteFee Arm.result Arm.accepted EVM.read

private theorem pricedOrder (ok : supported k = true) (active : k.accepted d = true)
    (pass : quoteReady j owner x d k r p = true) :
    Ensures (matchesOrder j owner x (recipient d k) d (predict d k r)) (priced j x d k p) := by
  simp only [quoteReady,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨reserve,pass⟩ := pass
  simp only [priced,predict,active,↓reduceIte,reserve]
  cases result : k.result d r with
  | failure => simp only [result] at pass; exact reject pass
  | success n =>
    simp only [result,Bool.and_eq_true] at pass ⊢
    rw [Exact.low,ite_eq_right (Nat.not_lt.mpr (of_decide_eq_true pass.1)),sale _ _ _ _ _ _ _ ok]
    unfold limit
    by_cases enough : (k.trade d).limit ≤ n
    · simp only [enough,↓reduceIte,Bool.and_eq_true] at pass ⊢
      rw [Exact.low,ite_eq_right (Nat.not_lt.mpr (of_decide_eq_true pass.2.1))]
      exact delivered pass.2.2
    · simp only [enough,↓reduceIte] at pass ⊢
      exact reject pass.2

private theorem traded (ok : supported k = true) (pass : tradeReady j owner x d k r p = true) :
    Ensures (matchesOrder j owner x (recipient d k) d (predict d k r)) (trade j x d k p) := by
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
  matchesOrder j f.owner x (recipient d k) d (predict d k (TokenPeers.reserve j f.owner x))

theorem checked {f : Frame} (pass : check j f k = true) :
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

def purchaseAmount (k : State) (i : Request) (arm : Arm) :=
  let j := i.credit k
  Buy.predict (snapshot (start j i.frame)) arm
    (TokenPeers.reserve j i.frame.owner (Market.Direct.Meter.token j i.frame.owner))

def purchaseRecipient (k : State) (i : Request) (arm : Arm) :=
  Market.Direct.Meter.recipient (snapshot (start (i.credit k) i.frame)) arm

/-- Exact token storage effects after settlement. A revert restores all
    storage, even though the sender can still be charged for gas. -/
def Purchased (k : State) (i : Request) (arm : Arm) (o : Outcome) : Prop :=
  match purchaseAmount k i arm with
  | none => o.exit = .reverted [] ∧ (i.settle k o).ledger.state.current = k.ledger.state.current
  | some n =>
    o.exit = .returned (if i.frame.data.length = 0 then [] else EVM.write 32 n) ∧
    Buy.moved k (i.settle k o) i.frame.owner (Market.Direct.Meter.token (i.credit k) i.frame.owner)
      (purchaseRecipient k i arm) n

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
  change Buy.matchesOrder _ _ _ _ _ (purchaseAmount k i arm) o at result
  unfold Purchased
  cases amt : purchaseAmount k i arm with
  | none =>
    rw [amt] at result
    refine ⟨result.1,?_⟩
    simp [i.settled,keep,Attempt.finish,Exit.success,result.1,i.opened]
  | some n =>
    rw [amt] at result
    refine ⟨result.1,?_⟩
    have paid := result.2
    simp only [Buy.moved,TokenPeers.reserve,i.slots] at paid
    simp [Buy.moved,TokenPeers.reserve,i.settled,keep,Attempt.finish,Exit.success,result.1]
    exact paid

end Hence.Market.Replay.Next
