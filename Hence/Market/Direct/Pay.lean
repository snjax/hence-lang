import Hence.Market.Layout
import Hence.Market.Direct.Send
import Hence.DSL.Exchange.Trade.Spec

namespace Hence.Market.Direct
open World World.Execution
open Liquidity (Origin Live)
open DSL.Exchange.Full.Liquidity (Trace Verdict send)
open DSL.Exchange.Full.Trade (pay)
set_option maxRecDepth 48000
set_option maxHeartbeats 800000

variable {o : Origin} {p : Process} {tr : Trace}
  {m : Bytes} {tail : List Nat} {to : Address} {amount pc : Nat}

/-- The success bit of an ETH call is authoritative, with its raw return
    payload included in the observation. No ERC-20 result decoder is used. -/
theorem Checks.pay {k : List DSL.Service.Answer → Trace → Verdict}
    (h : Live o p o.source)
    (cpu : p.cpu = ⟨pc,0::to.val::amount::0::0::0::0::tail,m⟩)
    (mem : m.length = 64) (wide : tail.length ≤ 1017)
    (whereAt : pc = 2348 ∨ pc = Layout.sendEth)
    (again : ∀ q : Process, Live o q o.source → q.cpu = ⟨pc+5,tail,m⟩ →
      q.env = {p.env with gas := q.env.gas} → ∀ t, Checks o q t (fun rs => k rs t)) :
    Checks o p tr (fun rs => pay o.source false rs tr to.val amount k) := by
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
  apply Checks.send h site guard
  · intro ex bad
    simp only [Exchange.Payment.reply,bad]
    rfl
  intro a ran ok
  obtain ⟨live,pos,same⟩ := sent h cpu ran ok
  specialize again _ live pos same
  simp only [Exchange.Payment.reply,ok]
  exact again _

end Hence.Market.Direct
