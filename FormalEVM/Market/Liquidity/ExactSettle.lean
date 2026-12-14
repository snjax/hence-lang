import FormalEVM.Market.Exact.Send
import FormalEVM.Market.Liquidity.Settle

/-! Costed tails of both LP operations. No assumption about the receiver or
    the token is needed: each continuation sees the actual child result. -/
namespace FormalEVM.Market.Liquidity
open World World.Execution
set_option maxRecDepth 48000
set_option maxHeartbeats 650000

variable {o : Origin} {p : Process} {eth tokens minted shares : Nat}
    {m : Bytes} {tail : List Nat} {asset : Address}

def settleAdd (j : State) (p : Process) (asset : Address) (tokens minted : Nat)
    (tail : List Nat) : Option Outcome :=
  Exact.token j p asset (pulling p tokens) 1689 (tokens::minted::tail) fun q =>
    Gate.finalResult j q 3801 (addEnd q tokens minted) (.returned (EVM.write 32 minted))

theorem collectExact (h : Live o p (DSL.LP.mint o.source (holder p) minted))
    (cpu : p.cpu = joining m tokens minted tail) (size : m.length = 64)
    (fit : tokens < EVM.modulus) (arity : tail = [] ∨ ∃ shares, tail = [shares])
    (coin : DSL.Exchange.token o.source = asset.val) :
    eval o.entry p = settleAdd o.entry p asset tokens minted tail := by
  have site := collect (asset:=asset) h.img cpu size fit (h.rep.token.trans coin) arity
  unfold settleAdd
  apply Exact.call site
  intro a ran _
  obtain ⟨image,cpu,mem,_⟩ := site.returned ran
  simp only [pulling,Transfer.Request.size,EVM.words,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMul] at mem
  have room : tail.length ≤ 1 := by rcases arity with rfl|⟨x,rfl⟩ <;> simp
  exact addDone image cpu mem room h.rw o.entry

def settleRemove (j : State) (p : Process) (asset : Address) (eth tokens shares : Nat)
    (m : Bytes) : Option Outcome :=
  Exact.send j p p.env.sender eth [eth,tokens,shares] fun q =>
    Exact.low j q 19 <|
    Exact.token j (pushed q m eth tokens shares) asset (.transfer q.env.sender tokens) 1910
      [eth,tokens,shares] fun b =>
      Gate.finalResult j b 3790 (removeEnd b eth tokens)
        (.returned (EVM.write 32 eth ++ EVM.write 32 tokens))

theorem refundExact (h : Live o p (DSL.LP.burn o.source (holder p) (Exchange.amount p.env)))
    (cpu : p.cpu = paying p m eth tokens shares) (size : m.length = 64)
    (fit : tokens < EVM.modulus) (coin : DSL.Exchange.token o.source = asset.val) :
    eval o.entry p = settleRemove o.entry p asset eth tokens shares m := by
  unfold settleRemove
  apply Exact.payment (paymentSite h.img cpu size) (reject:=63)
    (by rw [h.img,cpu]; exact Market.Send.withdraw)
  intro a ran ok
  have paid := h.paid cpu ran ok
  have endCpu := (sent h.img cpu ran).2.1
  obtain ⟨path,site⟩ := payout (asset:=asset) paid.img endCpu size fit (paid.rep.token.trans coin)
  apply Exact.adv path
  apply Exact.call site
  intro b runB _
  obtain ⟨image,cpu,mem,_⟩ := site.returned runB
  simp only [Transfer.Request.size,EVM.words,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMul] at mem
  exact removeDone image cpu mem h.rw o.entry

end FormalEVM.Market.Liquidity
