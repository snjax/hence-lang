import Hence.Market.Exact.Sufficient
import Hence.Market.QuoteProgress
import Hence.Market.NextSwap

/-! Shared price and gas checks for the direct swap arms. Supply a
    settlement check and its postcondition at the price returned by the
    quote block. The preflight never runs the enclosing frame. -/
namespace Hence.Market.Direct.Order
open World World.Execution IR.Auto Meter Exact.Sufficient
set_option maxRecDepth 35000
set_option maxHeartbeats 550000
attribute [local irreducible] run project TokenPeers.reserve

/-- Amount of the input asset, amount of the output asset and ABI result. -/
structure Fill where
  sold : Nat
  bought : Nat
  result : Nat
  deriving Repr

def predict (d : Snapshot) (k : Arm) (reserve : Nat) (fill : Nat → Option Fill) :=
  if k.accepted d then
    match k.result d reserve with
    | .failure _ => none
    | .success n => fill n
  else none

def matchesOrder (j : State) (post : Fill → Outcome → Prop) (want : Option Fill) : Outcome → Prop :=
  match want with
  | none => Rejected j
  | some a => post a

def moved (j b : State) (owner x dst : Address) (n : Nat) : Prop :=
  TokenPeers.reserve b owner x + n = TokenPeers.reserve j owner x ∧
    TokenPeers.reserve b dst x = TokenPeers.reserve j dst x + n

instance (j b : State) (owner x dst : Address) (n : Nat) :
    Decidable (moved j b owner x dst n) := by unfold moved; infer_instance

private def quoteReady (d : Snapshot) (k : Arm) (r : Nat) (ready : Nat → Process → Bool)
    (p : Process) :=
  let m := p.cpu.memory
  let fee := k.quoteFee d r
  decide (EVM.read 32 m = r) &&
  match k.result d r with
  | .failure _ => decide (fee+5 ≤ p.env.gas)
  | .success n =>
    decide (fee ≤ p.env.gas) && ready n (next p fee ⟨k.price,n::k.stack d,m⟩ p.journal)

private def tradeReady (x : Address) (d : Snapshot) (k : Arm) (r : Nat)
    (ready : Nat → Process → Bool) (p : Process) :=
  if k.accepted d then
    let q := requesting d k p
    decide (p.env.readOnly = false ∧ checkFee k + 122 ≤ p.env.gas ∧ Query.fee q ≤ q.env.gas) &&
      query q x (k.top d) k.reserve (k.rest d) (quoteReady d k r ready)
  else decide (abortFee d k + 5 ≤ p.env.gas)

def check (j : State) (f : Frame) (k : Arm) (ready : Nat → Process → Bool) :=
  let x := token j f.owner
  let d := snapshot (start j f)
  let r := TokenPeers.reserve j f.owner x
  x != f.owner && !Calls.precompile x && j.ledger.code x == Hence.Token.code &&
    decide (j.ledger.state.transient f.owner 0 = 0 ∧ IR.GatedBucket.fee plan f ≤ f.gas) &&
    tradeReady x d k r ready (entered j f k.pc)

def Sound (j : State) (x : Address) (d : Snapshot) (k : Arm) (ready : Nat → Process → Bool)
    (fill : Nat → Option Fill) (post : Fill → Outcome → Prop) : Prop :=
  ∀ n p, ready n p = true →
    Ensures (matchesOrder j post (fill n)) (settle j x d k n (recipient d k) p)

variable {j : State} {f : Frame} {x : Address} {d : Snapshot} {k : Arm} {p : Process}
    {r : Nat} {ready : Nat → Process → Bool} {fill : Nat → Option Fill} {post : Fill → Outcome → Prop}

attribute [local irreducible] Arm.trade Arm.quoteFee Arm.result Arm.accepted EVM.read

private theorem pricedOrder (sound : Sound j x d k ready fill post) (active : k.accepted d = true)
    (pass : quoteReady d k r ready p = true) :
    Ensures (matchesOrder j post (predict d k r fill)) (priced j x d k p) := by
  simp only [quoteReady,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨reserve,pass⟩ := pass
  simp only [priced,predict,active,↓reduceIte,reserve]
  cases result : k.result d r with
  | failure => simp only [result] at pass; exact Exact.Sufficient.reject pass
  | success n =>
    simp only [result,Bool.and_eq_true] at pass ⊢
    rw [Exact.low,ite_eq_right (Nat.not_lt.mpr (of_decide_eq_true pass.1))]
    exact sound _ _ pass.2

private theorem traded (sound : Sound j x d k ready fill post)
    (pass : tradeReady x d k r ready p = true) :
    Ensures (matchesOrder j post (predict d k r fill)) (trade j x d k p) := by
  unfold tradeReady at pass
  unfold trade
  split
  next active =>
    rw [ite_eq_left active] at pass
    obtain ⟨cost,cont⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨rw,head,fee⟩ := of_decide_eq_true cost
    simp only [rw,Bool.false_eq_true,↓reduceIte,Nat.not_lt.mpr head,Nat.not_lt.mpr fee,or_self]
    exact query_sound cont (fun _ => pricedOrder sound active)
  next invalid =>
    simp only [invalid,predict] at pass ⊢
    exact Exact.Sufficient.reject pass

theorem checked (pass : check j f k ready = true)
    (sound : Sound j (token j f.owner) (snapshot (start j f)) k ready fill post) :
    Ensures (matchesOrder j post (predict (snapshot (start j f)) k
      (TokenPeers.reserve j f.owner (token j f.owner)) fill)) (execute k j f) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨_,_⟩,_⟩,free,fee⟩,cont⟩ := pass
  rw [execute,ite_eq_left free,ite_eq_right (Nat.not_lt.mpr fee)]
  exact traded sound cont

end Hence.Market.Direct.Order

namespace Hence.Market.Replay.Next
open World World.Execution IR.Auto IR.Auto.ServiceReplay

def checkOrder (preflight : State → Frame → Market.Direct.Arm → Bool)
    (who : List Nat) (tokens : List Address) (owner : Address) (k : State) (i : Request) :=
  eligible who owner k i && i.keep && tokens.contains (Market.Direct.Meter.token k owner) &&
    (swapArm i.frame).any fun arm => preflight (i.credit k) i.frame arm

def tradeRecipient (k : State) (i : Request) (arm : Market.Direct.Arm) :=
  Market.Direct.Meter.recipient (snapshot (start (i.credit k) i.frame)) arm

end Hence.Market.Replay.Next
