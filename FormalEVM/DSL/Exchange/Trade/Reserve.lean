import FormalEVM.DSL.Exchange.Trade.Tail

namespace FormalEVM.DSL.Exchange.Full.Trade
open Liquidity
open Service (Answer)

variable {a : Ambient} {s : State} {rs : List Answer}
    {caller : Nat} {args : List Nat} {static silent : Bool}
    {qty bound target : Expr} {n m to : Nat}

theorem priced_eq (a : Ambient) (s : State) (caller : Nat) (trade : Trade) (static : Bool)
    (rs : List Answer) (tr : Trace) (r : Result) (strict : Bool := false) :
    priced a s caller trade static rs tr r strict =
      priceThen s rs tr (settleAt a s caller trade static rs tr strict) r := by cases r <;> rfl

theorem reserve (d : Direction) (e : Exact) (ok : a.Valid)
    (pre : Ambient.Clean s) (h : Valid s) (sender : caller < 2^160)
    (nf : n < 2^256) (mf : m < 2^256) (dest : to < 2^160)
    (quiet : silent = true → d = .ethToToken ∧ e = .input)
    (free : d = .tokenToEth → a.value = 0)
    (ht : Eval (frame a s caller args static) [] target to)
    (hn : Eval (frame a s caller args static) [] qty n)
    (hm : Eval (frame a s caller args static) [] bound m) (strict : Bool := false) :
    Matches a s (run (frame a s caller args static) (live rs)
      (Term.readReserve :: Build.execution d e qty bound target silent strict)
      (if silent then [] else [.uint])
      (if silent then [] else [Build.result e (Build.x d) (Build.y d) qty]))
      (ask s rs [] (token s) Liquidity.balanceOf [a.self] fun r rest calls =>
        priced a s caller ⟨d,e,n,m,to,silent⟩ static rest calls
          (ordered d e (a.balance - a.value) r n) strict) := by
  unfold Term.readReserve
  apply Matches.ask pre (tokenAddress h)
  · simp [Liquidity.balanceOf,Term.who,wireArgs,Expr.output,Expr.eval,frame,
      Ambient.inject,Ty.fits,ok.address]
  intro r rest fit
  dsimp only
  rw [priced_eq (strict:=strict)]
  have next := fun p (pf : p < 2^256) (hp : Eval (frame a s caller args static) [r]
      (Build.result e (Build.x d) (Build.y d) qty) p) =>
    settleBlock (rs := rest)
      (tr := [.call (.abi (token s) 0 Liquidity.balanceOf [a.self] .abi .closed)
          (.abi (.returned r))]) d e ok pre h sender nf mf pf dest quiet
      (ht.append [r]) (hn.append [r]) (hm.append [r]) hp strict
  cases d with
  | ethToToken =>
    have hx : Eval (frame a s caller args static) [r] (Build.x .ethToToken)
        (a.balance - a.value) := by
      intro tail
      simp [Build.x,Term.cash,Term.value,Expr.eval,frame,Ambient.inject,ok.payment]
    have hy : Eval (frame a s caller args static) [r] (Build.y .ethToToken) r := by
      intro tail
      rfl
    simp only [Build.execution,run_check,ordered,List.nil_append,hx.now,Option.isSome_some,ite_true]
    exact priceBlock e pre hx hy (hn.append [r]) _ next
  | tokenToEth =>
    have hx : Eval (frame a s caller args static) [r] (Build.x .tokenToEth) r := by
      intro tail
      rfl
    have hy : Eval (frame a s caller args static) [r] (Build.y .tokenToEth)
        (a.balance - a.value) := by
      intro tail
      simp [Build.y,Term.cash,Expr.eval,frame,Ambient.inject,free rfl]
    exact priceBlock e pre hx hy (hn.append [r]) _ next

end FormalEVM.DSL.Exchange.Full.Trade
