import FormalEVM.DSL.Exchange.Route.Forward
import FormalEVM.DSL.Exchange.Trade.Tail

namespace FormalEVM.DSL.Exchange.Full.Route
open Liquidity
open Service (Answer)
open Trade (Eval)

variable {a : Ambient} {s : State} {rs : List Answer} {tr : Trace}
    {caller peer : Nat} {d : Order} {static : Bool} {vs : List Nat} {target : Expr}

theorem settleBlock {qty px : Expr} {n p : Nat}
    (h : Ready a s caller d static vs target peer) (nf : n < 2^256) (pf : p < 2^256)
    (hn : Eval (ctx a s caller d static) vs qty n)
    (hp : Eval (ctx a s caller d static) vs px p) :
    Matches a s (run (ctx a s caller d static) (live rs tr vs)
      (Build.settle d.exact vs.length target (Build.destination d) qty px)
      [.uint] [Build.returning d.exact vs.length px])
      (settle a s caller peer d static rs tr n p) := by
  have qty₀ : Eval (ctx a s caller d static) vs (.arg 0) d.amount := fun _ => rfl
  have tokens : Eval (ctx a s caller d static) vs (.arg 1) d.limit := fun _ => rfl
  have eth : Eval (ctx a s caller d static) vs (.arg 2) d.etherLimit := fun _ => rfl
  obtain ⟨_,e,_,_,_,_,_,_⟩ := d
  cases e
  · exact Trade.slippage (strict := false) h.pre eth hp
      (fun _ => forwardBlock h nf pf h.valid.limit hn hp tokens)
  · exact Trade.slippage (strict := false) h.pre hp tokens
      (fun _ => Trade.slippage (strict := false) h.pre hn eth
        (fun _ => forwardBlock h pf nf h.valid.amount hp hn qty₀))

theorem readBlock {qty : Expr} {n : Nat}
    (h : Ready a s caller d static vs target peer)
    (nf : n < 2^256) (hn : Eval (ctx a s caller d static) vs qty n) :
    Matches a s (run (ctx a s caller d static) (live rs tr vs)
      (Build.priced d.exact vs.length target (Build.destination d) qty)
      [.uint] [Build.priceOut d.exact vs.length qty])
      (priced a s caller peer d static n rs tr) := by
  unfold Build.priced Term.readReserve priced
  apply Matches.ask h.pre (Trade.tokenAddress h.state)
  · simp [Liquidity.balanceOf,Term.who,wireArgs,Expr.output,Expr.eval,ctx,frame,
      Ambient.inject,Ty.fits,h.ok.address]
  intro r rest fit
  have cash : Eval (ctx a s caller d static) (vs ++ [r]) Term.cash a.balance := by
    intro tail
    simp [Term.cash,Expr.eval,ctx,frame,Ambient.inject]
  apply Trade.priceBlock d.exact h.pre (newest _ vs r) cash (hn.append [r])
  intro p pf hp
  have count : vs.length + 1 = (vs ++ [r]).length := by simp
  unfold Build.priceOut
  rw [count]
  exact settleBlock (h.more r) nf pf (hn.append [r]) hp

theorem resolvedBlock (h : Ready a s caller d static vs target peer)
    (enabled : d.admissible a peer) :
    Matches a s (run (ctx a s caller d static) (live rs tr vs)
      (Build.resolved d.exact vs.length target (Build.destination d))
      [.uint] [Build.value d.exact vs.length])
      (resolved a s caller peer d static rs tr) := by
  unfold resolved
  rw [ite_eq_left enabled]
  obtain ⟨_,e,_,_,_,_,_,_⟩ := d
  cases e
  · exact readBlock h h.valid.amount (qty := .arg 0) (fun _ => rfl)
  · simp only [Build.resolved,Build.value]
    apply Matches.ask h.pre (h.address.output (decide_eq_true h.peerFit) (by decide))
    · have fit := h.valid.amount
      simp [peerPrice,wireArgs,Expr.output,Expr.eval,ctx,frame,Order.args,Ty.fits,fit]
    intro n rest fit
    have nf : n < 2^256 := of_decide_eq_true fit
    have count : vs.length + 1 = (vs ++ [n]).length := by simp
    rw [count]
    exact readBlock (h.more n) nf (newest _ vs n)

end FormalEVM.DSL.Exchange.Full.Route
