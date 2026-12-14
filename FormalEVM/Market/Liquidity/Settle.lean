import FormalEVM.Market.Liquidity.Result
import FormalEVM.Market.Liquidity.AddDone
import FormalEVM.Market.Liquidity.RemoveDone

namespace FormalEVM.Market.Liquidity
open World World.Execution
open DSL.Exchange.Full.Liquidity (ask Trace refund)
set_option maxHeartbeats 900000
set_option maxRecDepth 48000

variable {o : Origin} {p : Process} {eth tokens minted shares : Nat}
    {m : Bytes} {tail : List Nat}

def pull (o : Origin) (p : Process) (tokens minted : Nat) (tr : Trace) : Model :=
  fun rs => DSL.Exchange.Full.Liquidity.collect (Exchange.ambient p.journal p.env) o.source
    (holder p) tokens minted false rs tr

def pay (o : Origin) (p : Process) (eth tokens : Nat) (tr : Trace) : Model :=
  fun rs => refund o.source (holder p) (Exchange.amount p.env) eth tokens false rs tr

theorem collectReceipt (h : Live o p (DSL.LP.mint o.source (holder p) minted))
    (cpu : p.cpu = joining m tokens minted tail) (size : m.length = 64)
    (fit : tokens < EVM.modulus) (arity : tail = [] ∨ ∃ shares, tail = [shares])
    (tr : Trace) : Checks o p tr (pull o p tokens minted tr) := by
  let asset : Address := ⟨DSL.Exchange.token o.source,h.valid.metadata.token⟩
  have site := collect (asset:=asset) h.img cpu size fit h.rep.token arity
  apply site.check h.same h.rw fit
  · intro ex bad
    cases d : Wire.decode .bool ex <;> try rfl
    case value n =>
      have ne : n ≠ 1 := by intro e; exact bad (by rw [d,e])
      simp only [pull,DSL.Exchange.Full.Liquidity.collect,ask,Wire.Decoded.reply,
        Bool.false_eq_true,ne,↓reduceIte]
      split <;> rfl
  · intro a ran _
    have live := h.returned site ran
    obtain ⟨image,cpu,mem,_⟩ := site.returned ran
    simp only [pulling,Transfer.Request.size,EVM.words,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMul] at mem
    have room : tail.length ≤ 1 := by rcases arity with rfl|⟨x,rfl⟩ <;> simp
    unfold Checks
    rw [addDone image cpu mem room h.rw]
    exact .issue live rfl

theorem refundReceipt (h : Live o p (DSL.LP.burn o.source (holder p) (Exchange.amount p.env)))
    (cpu : p.cpu = paying p m eth tokens shares) (size : m.length = 64)
    (fit : tokens < EVM.modulus) (tr : Trace) : Checks o p tr (pay o p eth tokens tr) := by
  let asset : Address := ⟨DSL.Exchange.token o.source,h.valid.metadata.token⟩
  apply checkSend h.img cpu size h.same h.rw
  · intro ex bad
    simp only [pay,refund,DSL.Exchange.Full.Liquidity.send,Exchange.Payment.reply,bad,
      Bool.false_eq_true,↓reduceIte]
    rfl
  intro a ran ok
  have paid := h.paid cpu ran ok
  have endCpu := (sent h.img cpu ran).2.1
  obtain ⟨path,site⟩ := payout (asset:=asset) paid.img endCpu size fit paid.rep.token
  apply Checks.advance path rfl
  have live := paid.step 19 ⟨1369,[tokens,holder p,1910,eth,tokens,shares],m⟩
  apply site.check h.same h.rw fit
  · intro ex bad
    simp only [pay,refund,DSL.Exchange.Full.Liquidity.send,Exchange.Payment.reply,ok,
      Bool.false_eq_true,↓reduceIte]
    cases d : Wire.decode .bool ex <;> try rfl
    case value n =>
      have ne : n ≠ 1 := by intro e; exact bad (by rw [d,e])
      simp only [ask,Wire.Decoded.reply,ne,↓reduceIte]
      split <;> rfl
  · intro b runB _
    have returned := live.returned site runB
    obtain ⟨image,cpu,mem,_⟩ := site.returned runB
    simp only [Transfer.Request.size,EVM.words,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMul] at mem
    unfold Checks
    rw [removeDone image cpu mem h.rw]
    apply Handles.refund returned
    simp only [pay,refund,DSL.Exchange.Full.Liquidity.send,Exchange.Payment.reply,ok,
      Bool.false_eq_true,↓reduceIte]
    rfl

end FormalEVM.Market.Liquidity
