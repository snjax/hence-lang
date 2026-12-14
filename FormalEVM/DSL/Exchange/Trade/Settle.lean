import FormalEVM.DSL.Exchange.Trade.Price
import FormalEVM.DSL.Exchange.Trade.Step

namespace FormalEVM.DSL.Exchange.Full.Trade
open Liquidity
open Service (Answer Action)

variable {a : Ambient} {s : State} {rs : List Answer} {tr : Trace}
    {caller : Nat} {args : List Nat} {static : Bool}
    {vs : List Nat} {sold bought price target : Expr} {x y p to reserve : Nat}

theorem tokenAddress (h : Valid s) :
    Term.asset.output .address (frame a s caller args static vs) = some (token s) := by
  have target := h.metadata.token
  unfold token at *
  simp [Term.asset,Expr.output,Expr.eval,frame,Ambient.inject,Ty.fits,target]

theorem buyLog (event : String) (silent : Bool)
    (ok : a.Valid) (pre : Ambient.Clean s) (h : Valid s)
    (sender : caller < 2^160) (xf : x < 2^256) (yf : y < 2^256) (pf : p < 2^256)
    (hx : Eval (frame a s caller args static) vs sold x)
    (hy : Eval (frame a s caller args static) vs bought y)
    (hp : Eval (frame a s caller args static) vs price p) :
    Matches a s (run (frame a s caller args static) (live rs tr vs)
      (Build.purchase event sold bought :: (if silent then [Term.check bought] else []))
      (if silent then [] else [.uint]) (if silent then [] else [price]))
      (accept s static rs tr event caller x y (if silent then [] else [p])) := by
  let c := frame a s caller args static
  have ready : wireArgs {c with responses := vs} [.address,.uint,.uint] [.sender,sold,bought] =
      some [caller,x,y] := by
    have xv := hx.now
    have yv := hy.now
    unfold frame at xv yv
    simp [wireArgs,Expr.output,Expr.eval,c,frame,sender,Ty.fits,xv,yv,xf,yf]
  have values : wireArgs {c with responses := vs} (if silent then [] else [.uint])
      (if silent then [] else [price]) = some (if silent then [] else [p]) := by
    cases silent
    · have pv := hp.now
      unfold frame at pv
      simp [wireArgs,Expr.output,c,frame,Ty.fits,pv,pf]
    · rfl
  have close := acceptThen (event := event) (rs := rs) (tr := tr) ok pre h ready values
  cases silent with
  | false => exact close
  | true =>
    unfold Build.purchase
    by_cases st : c.static = true
    · rw [logStatic st] at close ⊢
      exact close
    · rw [run_log (Bool.eq_false_iff.mpr st) ready] at close ⊢
      simp only [ite_true,run_check,c,hy.now,Option.isSome_some]
      exact close

theorem buyTokens (silent : Bool)
    (ok : a.Valid) (pre : Ambient.Clean s) (h : Valid s)
    (sender : caller < 2^160) (xf : x < 2^256) (yf : y < 2^256) (pf : p < 2^256)
    (dest : to < 2^160)
    (ht : Eval (frame a s caller args static) [reserve] target to)
    (hx : Eval (frame a s caller args static) [reserve] sold x)
    (hy : Eval (frame a s caller args static) [reserve] bought y)
    (hp : Eval (frame a s caller args static) [reserve] price p) :
    Matches a s (run (frame a s caller args static) (live rs tr [reserve])
      (Build.sellETH target sold bought silent)
      (if silent then [] else [.uint]) (if silent then [] else [price]))
      (sellETH s static caller to x y (if silent then [] else [p]) rs tr) := by
  unfold Build.sellETH sellETH
  apply Matches.ask pre (tokenAddress h)
  · simp [transfer,wireArgs,Expr.output,ht.now,hy.now,Ty.fits,dest,yf]
  intro n rest fit
  apply confirm pre
  intro agree
  exact buyLog _ silent ok pre h sender xf yf pf (hx.append [n]) (hy.append [n]) (hp.append [n])

theorem buyEther
    (ok : a.Valid) (pre : Ambient.Clean s) (h : Valid s)
    (sender : caller < 2^160) (xf : x < 2^256) (yf : y < 2^256) (pf : p < 2^256)
    (dest : to < 2^160)
    (ht : Eval (frame a s caller args static) [reserve] target to)
    (hx : Eval (frame a s caller args static) [reserve] sold x)
    (hy : Eval (frame a s caller args static) [reserve] bought y)
    (hp : Eval (frame a s caller args static) [reserve] price p) :
    Matches a s (run (frame a s caller args static) (live rs tr [reserve])
      (Build.sellToken target sold bought) [.uint] [price])
      (sellToken a s static caller to x y p rs tr) := by
  unfold Build.sellToken sellToken
  apply payThen pre (ht.output (decide_eq_true dest) (by decide))
    (hy.output (decide_eq_true yf) (by decide))
  intro data sent
  apply Matches.ask pre (tokenAddress h)
  · have xv := hx.now
    unfold frame at xv
    simp [transferFrom,wireArgs,Expr.output,Expr.eval,Term.who,frame,Ambient.inject,xv,
      Ty.fits,sender,ok.address,xf]
  intro n rest fit
  apply confirm pre
  intro agree
  exact buyLog _ false ok pre h sender xf yf pf (hx.append [n]) (hy.append [n]) (hp.append [n])

end FormalEVM.DSL.Exchange.Full.Trade
