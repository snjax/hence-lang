import FormalEVM.DSL.Exchange.Liquidity.Run

namespace FormalEVM.DSL.Exchange.Full.Liquidity
open Service (Answer Action)

def frame (a : Ambient) (s : State) (caller : Nat) (args : List Nat) (static : Bool)
    (responses : List Nat := []) : Context :=
  {read := a.inject s,sender := caller,args,static,responses}

variable {a : Ambient} {s : State} {caller : Nat} {args : List Nat} {static : Bool}
    {rs : List Answer} {tr : Trace} {vs : List Nat} {us : List Update}

theorem finish {c : Context} {ts t₁ t₂ : List Ty} {ys args₁ args₂ : List Expr}
    {ns ns₁ ns₂ : List Nat} {e₁ e₂ : String} {after : State}
    (mutable : c.static = false)
    (ready₁ : wireArgs {c with responses := vs} t₁ args₁ = some ns₁)
    (ready₂ : wireArgs {c with responses := vs} t₂ args₂ = some ns₂)
    (values : wireArgs {c with responses := vs} ts ys = some ns)
    (enough : underfunded c.read us = false)
    (post : ∀ t, (Ambient.Clean t ∧ Equations us (a.inject s) (a.inject t) ∧
      contract.invariant (a.inject t)) ↔ t = after) :
    Matches a s (run c (live rs tr vs us)
      [Term.event e₁ t₁ args₁,Term.event e₂ t₂ args₂] ts ys)
      (if rs.isEmpty then some (⟨.success ns,tr ++ [.log e₁ ns₁,.log e₂ ns₂]⟩,after)
       else none) := by
  rw [run_log mutable ready₁,run_log mutable ready₂,run_nil]
  cases rs with
  | cons => exact Matches.absent
  | nil =>
    simp [Service.Execution.close,live,enough,values]
    exact Matches.success post

theorem confirm {q n : Nat} {c : Context} {xs : List Action} {ts : List Ty}
    {ys : List Expr} {yes : Verdict}
    (pre : Ambient.Clean s)
    (next : n = 1 → Matches a s (run c (live rs tr [q,n] us) xs ts ys) yes) :
    Matches a s
      (run c (live rs tr ([q] ++ [n]) us) (Term.demand (.response 1) :: xs) ts ys)
      (if n = 1 then yes else stop s rs tr) := by
  rw [run_demand]
  change Matches _ _ (if some n = some 1 then _ else _) _
  simp only [Option.some.injEq]
  split
  · exact next ‹_›
  · exact Matches.done pre _ _ _ _

theorem contribute {initial : Bool} {q amount minted : Nat} {tokens shares : Expr}
    (ok : a.Valid) (pre : Ambient.Clean s) (h : Valid s)
    (sender : caller < 2^160) (amountFits : amount < 2^256)
    (fresh : initial → LP.supply s = 0) (fits : LP.supply s + minted < 2^256)
    (cost : ∀ tail, tokens.eval (frame a s caller args false (q::tail)) = some amount)
    (got : ∀ tail, shares.eval (frame a s caller args false (q::tail)) = some minted) :
    Matches a s (run (frame a s caller args false)
      (live rs tr [q] (issuance initial caller minted))
      (Term.contribute tokens shares) [.uint] [shares])
      (collect a s caller amount minted false rs tr) := by
  have value : a.value < 2^256 := Nat.lt_of_le_of_lt ok.payment ok.balance
  have mintedFits : minted < 2^256 := Nat.lt_of_le_of_lt (Nat.le_add_left ..) fits
  unfold Term.contribute collect
  rw [run_check]
  have cost₁ := cost []
  have got₁ := got []
  simp only [Bool.false_eq_true,ite_false]
  change Matches _ _ (if (tokens.eval (frame a s caller args false [q])).isSome then _ else _) _
  simp only [cost₁,Option.isSome_some,ite_true]
  rw [run_check]
  change Matches _ _ (if (shares.eval (frame a s caller args false [q])).isSome then _ else _) _
  simp only [got₁,Option.isSome_some,ite_true]
  apply Matches.ask pre
  · have target := h.metadata.token
    unfold token at *
    simp [Term.asset,Expr.output,Expr.eval,frame,Ambient.inject,Ty.fits,target]
  · unfold frame at cost₁
    simp [transferFrom,wireArgs,Expr.output,cost₁,Expr.eval,Term.who,
      frame,Ambient.inject,Ty.fits,sender,ok.address,amountFits]
  intro n rest fit
  apply confirm pre
  intro agree
  apply finish rfl
  · have fee := cost [n]
    unfold frame at fee
    simp [wireArgs,Expr.output,fee,Expr.eval,Term.value,frame,Ambient.inject,Ty.fits,
      sender,value,amountFits]
  · have units := got [n]
    unfold frame at units
    simp [wireArgs,Expr.output,units,Expr.eval,frame,Ty.fits,sender,mintedFits]
  · have units := got [n]
    unfold frame at units
    simp [wireArgs,Expr.output,units,frame,Ty.fits,mintedFits]
  · cases initial <;> simp [issuance,underfunded,Equation.underfunded,equation,Update.target]
  · exact fun _ => issue_iff h pre ok fresh fits


theorem release {q amount eth tokens : Nat} {cash payment units : Expr}
    (ok : a.Valid) (pre : Ambient.Clean s) (h : Valid s)
    (sender : caller < 2^160) (funded : amount ≤ LP.balance s caller)
    (ethFits : eth < 2^256) (tokensFit : tokens < 2^256)
    (value : ∀ tail, cash.eval (frame a s caller args false (q::tail)) = some eth)
    (cost : ∀ tail, payment.eval (frame a s caller args false (q::tail)) = some tokens)
    (burn : ∀ tail, units.eval (frame a s caller args false (q::tail)) = some amount) :
    Matches a s (run (frame a s caller args false)
      (live rs tr [q] (redemption caller amount))
      [.send .sender cash,Term.request Term.asset transfer [.sender,payment],
       Term.demand (.response 1),
       Term.event "RemoveLiquidity" [.address,.uint,.uint] [.sender,cash,payment],
       Term.event "Transfer" [.address,.address,.uint] [.sender,.addr 0,units]]
        [.uint,.uint] [cash,payment])
      (refund s caller amount eth tokens false rs tr) := by
  have enough := Nat.le_trans funded (h.lp.issued.bound caller)
  have bound := Nat.lt_of_le_of_lt enough h.lp.fits
  simp only [refund,Bool.false_eq_true,ite_false]
  apply Matches.send pre rfl sender
  · have fee := value []
    unfold frame at fee
    simp [Expr.output,frame,fee,Ty.fits,ethFits]
  intro data sent
  apply Matches.ask pre
  · have target := h.metadata.token
    unfold token at *
    simp [Term.asset,Expr.output,Expr.eval,frame,Ambient.inject,Ty.fits,target]
  · have qty := cost []
    unfold frame at qty
    simp [transfer,wireArgs,Expr.output,qty,Expr.eval,frame,Ty.fits,sender,tokensFit]
  intro n rest fit
  apply confirm pre
  intro agree
  have fee := value [n]
  have qty := cost [n]
  have shares := burn [n]
  unfold frame at fee qty shares
  apply finish rfl
  · simp [wireArgs,Expr.output,fee,qty,Expr.eval,frame,Ty.fits,sender,ethFits,tokensFit]
  · simp [wireArgs,Expr.output,shares,Expr.eval,frame,Ty.fits,sender,bound]
  · simp [wireArgs,Expr.output,fee,qty,frame,Ty.fits,ethFits,tokensFit]
  · unfold LP.balance at funded
    change amount ≤ s (.scalar "shares") at enough
    simp [redemption,underfunded,Equation.underfunded,equation,Update.target,
      frame,Ambient.inject,funded,enough]
  · exact fun _ => redeem_iff h pre ok funded

end FormalEVM.DSL.Exchange.Full.Liquidity
