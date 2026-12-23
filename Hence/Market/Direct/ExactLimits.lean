import Hence.Market.Layout
import Hence.Market.Direct.ExactSend
import Hence.Market.Direct.Priced

namespace Hence.Market.Direct.Meter
open World World.Execution
open Liquidity (Origin Live)
open DSL.Exchange.Full.Trade (Order)
set_option maxRecDepth 40000
set_option maxHeartbeats 800000
attribute [local irreducible] arg

variable {o : Origin} {p : Process} {m : Bytes} {d : Snapshot} {k : Arm} {n : Nat}

/-- The amount limit is tested after the quote. Reaching the common
    rejection block and passing the test need not cost the same. -/
def limit (j : State) (p : Process) (ok : Prop) [Decidable ok] (fee fail : Nat)
    (g : EVM.Frame) (k : Process → Option Outcome) :=
  if ok then Exact.low j p fee (k (next p fee g p.journal))
  else Gate.rejected j p (fail+5)

theorem limited {f g : EVM.Frame} {fee fail : Nat} {ok : Prop} [Decidable ok]
    (h : Live o p o.source) (snap : snapshot p = d) (cpu : p.cpu = f)
    (path : Reaches d f g (decide ok) fee fail)
    (cont : Process → Option Outcome)
    (after : ok → let q := next p fee g p.journal; eval o.entry q = cont q) :
    eval o.entry p = limit o.entry p ok fee fail g cont := by
  unfold limit
  split
  next valid =>
    rw [decide_eq_true valid] at path
    exact Exact.adv ((show ReadPath code d f fee g from path) p h.img snap cpu) (after valid)
  next invalid =>
    exact (path.rejectedExact (by simp [invalid]) h.img snap cpu o.entry).2

def settle (j : State) (token : Address) (d : Snapshot) (k : Arm) (n : Nat)
    (to : Address) (p : Process) : Option Outcome :=
  let m := p.cpu.memory
  let t := k.trade d
  match k with
  | .receive | .ether .input _ =>
    limit j p (payoutOK t.limit n) 42 payoutFailure ⟨2358,[n,d.input.value,n,to.val],m⟩
      (deliver j token d.input.value n n to)
  | .ether .output _ =>
    limit j p (n ≤ d.input.value) 22 22 ⟨2332,[n,to.val],m⟩
      (refund j token n t.amount to)
  | .token .input _ =>
    limit j p (saleOK .input t.limit n) (saleCost .input) (saleFailure .input) ⟨Layout.payEth,[t.amount,n,n,to.val],m⟩
      (payout j token t.amount n n to)
  | .token .output _ =>
    limit j p (saleOK .output n t.limit) (saleCost .output) (saleFailure .output) ⟨Layout.payEth,[n,t.amount,n,to.val],m⟩
      (payout j token n t.amount n to)

def recipient (d : Snapshot) (k : Arm) : Address :=
  ⟨(k.trade d).recipient % 2^160, Nat.mod_lt _ (by decide)⟩

theorem settled (h : Live o p o.source) (snap : snapshot p = d)
    (cpu : p.cpu = ⟨k.price,n::k.stack d,m⟩)
    (mem : m.length = 64) (fit : n < 2^256) (ok : (env d).Valid)
    (valid : (k.order d).Valid) :
    eval o.entry p = settle o.entry (asset o.source h.valid) d k n (recipient d k) p := by
  subst d
  have sender : (snapshot p).caller < 2^160 := p.env.sender.isLt
  have bounds := Order.bounds ok sender valid
  have fits := Nat.lt_of_le_of_lt ok.payment ok.balance
  let to : Address := ⟨(k.trade (snapshot p)).recipient,bounds.2.2.1⟩
  have dst : recipient (snapshot p) k = to := Fin.ext (Nat.mod_eq_of_lt bounds.2.2.1)
  rw [dst]
  unfold settle
  rw [show p.cpu.memory = m by rw [cpu]]
  cases k <;> (try cases ‹DSL.Exchange.Exact›)
  case receive =>
    refine limited h rfl cpu (etherInput (snapshot p) m n to.val 1) _ ?_
    intro _
    exact delivered (to:=to) (m:=m) (n:=n) (sold:=p.env.value)
      (h.step 42 ⟨2358,[n,p.env.value,n,to.val],m⟩) rfl mem fit
  case ether.input tx =>
    refine limited h rfl cpu (etherInput (snapshot p) m n to.val (arg (snapshot p) 4)) _ ?_
    intro _
    exact delivered (to:=to) (m:=m) (n:=n) (sold:=p.env.value)
      (h.step 42 ⟨2358,[n,p.env.value,n,to.val],m⟩) rfl mem fit
  case ether.output tx =>
    refine limited h rfl cpu (etherOutput (snapshot p) m n to.val) _ ?_
    intro paid
    exact refunded (to:=to) (m:=m) (h.step _ _) rfl mem bounds.1 rfl paid fits
  case token.input tx =>
    refine limited h rfl cpu (tokensIn (snapshot p) m n to.val) _ ?_
    intro _
    exact paidOut (to:=to) (m:=m) (h.step _ _) rfl mem bounds.1
  case token.output tx =>
    refine limited h rfl cpu (tokensOut (snapshot p) m n to.val) _ ?_
    intro _
    exact paidOut (to:=to) (m:=m) (h.step _ _) rfl mem fit

end Hence.Market.Direct.Meter
