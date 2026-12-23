import Hence.Market.Layout
import Hence.Market.Direct.ExactToken
import Hence.Market.Direct.Send
import Hence.Market.Exact.Send

namespace Hence.Market.Direct.Meter
open World World.Execution
open Liquidity (Origin Live)
set_option maxRecDepth 36000
set_option maxHeartbeats 750000

variable {o : Origin} {p : Process} {m : Bytes} {tail : List Nat}
  {amount pc sold bought n : Nat} {to : Address}

private theorem sentExact (h : Live o p o.source)
    (cpu : p.cpu = ⟨pc,0::to.val::amount::0::0::0::0::tail,m⟩)
    (mem : m.length = 64) (wide : tail.length ≤ 1017)
    (whereAt : pc = 2348 ∨ pc = Layout.sendEth)
    (k : Process → Option Outcome)
    (again : ∀ q : Process, Live o q o.source → q.cpu = ⟨pc+5,tail,m⟩ →
      q.env = {p.env with gas := q.env.gas} → eval o.entry q = k q) :
    eval o.entry p = Exact.send o.entry p to amount tail k := by
  have site : Send.Site p to amount tail := by
    refine ⟨?_,by rw [cpu],?_,wide⟩
    · rw [opcode,h.img,cpu]
      rcases whereAt with rfl|rfl <;> rfl
    · change p.cpu.memory.length % 32 = 0
      rw [cpu]; exact (show m.length % 32 = 0 by rw [mem])
  have guard : Send.Guard (image p) p.cpu.pc 63 := by
    rw [h.img,cpu]
    rcases whereAt with rfl|rfl
    · exact Market.Send.refund
    · exact Market.Send.payment
  refine Exact.payment site guard o.entry k ?_
  intro a ran ok
  obtain ⟨live,pos,same⟩ := sent h cpu ran ok
  exact again _ live pos same

def payout (j : State) (token : Address) (sold bought n : Nat) (to : Address)
    (p : Process) : Option Outcome :=
  let tail := [sold,bought,n,to.val]
  let q := next p 17 ⟨Layout.sendEth,0::to.val::bought::0::0::0::0::tail,p.cpu.memory⟩ p.journal
  Exact.low j p 17 (Exact.send j q to bought tail (collect j token sold bought n to))

theorem paidOut (h : Live o p o.source)
    (cpu : p.cpu = ⟨Layout.payEth,[sold,bought,n,to.val],m⟩)
    (mem : m.length = 64) (fit : sold < 2^256) :
    eval o.entry p = payout o.entry (asset o.source h.valid) sold bought n to p := by
  unfold payout
  rw [show p.cpu.memory = m by rw [cpu]]
  apply Exact.adv (sendEther (snapshot p) m n to.val sold bought p h.img rfl cpu)
  refine sentExact (to:=to) (pc:=Layout.sendEth) (m:=m) (tail:=[sold,bought,n,to.val])
    (h.step _ _) rfl mem (by simp) (.inr rfl) _ ?_
  intro q live pos _
  exact collected (to:=to) live pos mem fit

def settleBuy (j : State) (token : Address) (sold bought : Nat) (to : Address)
    (p : Process) : Option Outcome :=
  let q := next p 10 ⟨2358,[bought,sold,sold,to.val],p.cpu.memory⟩ p.journal
  Exact.low j p 10 (deliver j token sold bought sold to q)

theorem afterRefund (h : Live o p o.source)
    (cpu : p.cpu = ⟨2353,[sold,to.val],m⟩)
    (mem : m.length = 64) (fit : bought < 2^256) (buy : arg (snapshot p) 4 = bought) :
    eval o.entry p = settleBuy o.entry (asset o.source h.valid) sold bought to p := by
  have path := Direct.deliver (snapshot p) m sold to.val
  rw [buy] at path
  unfold settleBuy
  rw [show p.cpu.memory = m by rw [cpu]]
  apply Exact.adv (path p h.img rfl cpu)
  exact delivered (to:=to) (n:=sold) (sold:=sold) (m:=m)
    (h.step 10 ⟨2358,[bought,sold,sold,to.val],m⟩) rfl mem fit

def refund (j : State) (token : Address) (sold bought : Nat) (to : Address)
    (p : Process) : Option Outcome :=
  let diff := p.env.value - sold
  let tail := [sold,to.val]
  let k := settleBuy j token sold bought to
  if 0 < diff then
    let q := next p 41 ⟨2348,0::p.env.sender.val::diff::0::0::0::0::tail,p.cpu.memory⟩ p.journal
    Exact.low j p 41 (Exact.send j q p.env.sender diff tail k)
  else Exact.low j p 21 (k (next p 21 ⟨2353,tail,p.cpu.memory⟩ p.journal))

theorem refunded (h : Live o p o.source)
    (cpu : p.cpu = ⟨2332,[sold,to.val],m⟩)
    (mem : m.length = 64) (fit : bought < 2^256)
    (buy : arg (snapshot p) 4 = bought)
    (paid : sold ≤ p.env.value) (fits : p.env.value < EVM.modulus) :
    eval o.entry p = refund o.entry (asset o.source h.valid) sold bought to p := by
  have start := wantsRefund (snapshot p) m sold to.val paid
  change ReadPath code _ _ _ ⟨if 0 < p.env.value - sold then 2339 else 2353,[sold,to.val],m⟩ at start
  unfold refund
  rw [show p.cpu.memory = m by rw [cpu]]
  by_cases positive : 0 < p.env.value-sold
  · simp only [positive,↓reduceIte] at start ⊢
    have path := start.trans (refundCall (snapshot p) m sold to.val paid fits)
    apply Exact.adv (path p h.img rfl cpu)
    refine sentExact (to:=p.env.sender) (pc:=2348) (m:=m) (tail:=[sold,to.val])
      (h.step _ _) rfl mem (by simp) (.inl rfl) _ ?_
    intro q live pos same
    apply afterRefund (to:=to) live pos mem fit
    have fr : q.env = {p.env with gas := q.env.gas} := same
    have eq : (snapshot q).input.data = (snapshot p).input.data :=
      show q.env.data = p.env.data by rw [fr]
    rw [←buy]
    unfold arg
    rw [eq]
  · simp only [positive,↓reduceIte] at start ⊢
    apply Exact.adv (start p h.img rfl cpu)
    exact afterRefund (to:=to) (m:=m) (h.step _ _) rfl mem fit buy

end Hence.Market.Direct.Meter
