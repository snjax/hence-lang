import FormalEVM.DSL.Exchange.Liquidity.Branch

namespace FormalEVM.DSL.Exchange.Full.Liquidity
open Service (Answer)

set_option maxHeartbeats 2000000

variable {a : Ambient} {s : State} {caller minimum maximum deadline q : Nat}
    {static : Bool} {rs : List Answer} {tr : Trace}

def deposit (a : Ambient) (reserve : Nat) := a.value*reserve/(a.balance-a.value)+1
def minted (a : Ambient) (s : State) := a.value*LP.supply s/(a.balance-a.value)

theorem issueTail (ok : a.Valid) (pre : Ambient.Clean s) (h : Valid s)
    (sender : caller < 2^160) (funds : a.balance - a.value ≠ 0)
    (tokens : deposit a q < 2^256) (fits : LP.supply s + minted a s < 2^256) :
    Matches a s (run (frame a s caller [minimum,maximum,deadline] static)
      (live rs tr [q]) Term.mint [.uint] [Term.minted])
      (collect a s caller (deposit a q) (minted a s) static rs tr) := by
  have qty (tail : List Nat) (st : Bool) :
      Term.minted.eval (frame a s caller [minimum,maximum,deadline] st (q::tail)) =
      some (minted a s) := by
    simp [Term.minted,Term.shares,Term.value,Term.cash,frame,Expr.eval,Ambient.inject,
      ok.payment,funds,minted,LP.supply]
  unfold Term.mint
  rw [run_write (u := .credit (.field "units" caller) (minted a s))]
  · cases static
    · simp only [frame,Bool.false_eq_true,ite_false]
      rw [run_write (u := .credit (.scalar "shares") (minted a s))]
      · apply contribute (args := [minimum,maximum,deadline]) (initial := false)
          ok pre h sender tokens (by simp) fits
        · intro tail
          simp [Term.deposit,Term.value,Term.cash,frame,Expr.eval,Ambient.inject,
            ok.payment,funds,deposit]
        · exact fun tail => qty tail false
      · exact congrArg (Option.map (Update.credit (.scalar "shares"))) (qty [] false)
    · exact Matches.done pre _ _ _ _
  · exact congrArg (Option.map (Update.credit (.field "units" caller))) (qty [] static)

private theorem checked (pos : 0 < a.value) (fit : maximum < 2^256) :
    (match proportion q (LP.supply s) a.value (a.balance - a.value) 1 with
     | none => stop s rs tr
     | some (tokens,minted) =>
       if tokens ≤ maximum ∧ minimum ≤ minted ∧ LP.supply s + minted < 2^256 then
         collect a s caller tokens minted static rs tr
       else stop s rs tr) =
    (if a.value*q < 2^256 ∧ a.value*LP.supply s < 2^256 ∧ a.balance-a.value ≠ 0 ∧
      deposit a q ≤ maximum ∧ minimum ≤ minted a s ∧ LP.supply s + minted a s < 2^256 then
        collect a s caller (deposit a q) (minted a s) static rs tr
     else stop s rs tr) := by
  by_cases cost : deposit a q ≤ maximum
  · have word := Nat.lt_of_le_of_lt cost fit
    unfold deposit at *
    simp [proportion,word,pos,minted,Nat.pos_iff_ne_zero,cost]
    split <;> simp_all <;> grind
  · unfold deposit at *
    simp [proportion,cost]
    split <;> grind

private theorem price (ok : a.Valid) (pre : Ambient.Clean s) (h : Valid s)
    (sender : caller < 2^160) (pos : 0 < a.value) (fit : maximum < 2^256) :
    Matches a s (run (frame a s caller [minimum,maximum,deadline] static)
      (live rs tr [q]) Term.price [.uint] [Term.minted])
      (match proportion q (LP.supply s) a.value (a.balance - a.value) 1 with
       | none => stop s rs tr
       | some (tokens,minted) =>
         if tokens ≤ maximum ∧ minimum ≤ minted ∧ LP.supply s + minted < 2^256 then
           collect a s caller tokens minted static rs tr
         else stop s rs tr) := by
  rw [checked pos fit]
  unfold deposit minted LP.supply
  by_cases zero : a.balance - a.value = 0
  · simp [Term.price,Term.fits,Term.cash,Term.value,Term.deposit,Term.shares,frame,
      Ambient.inject,run_demand,run_check,Expr.eval,ok.payment,zero]
    exact Matches.done pre _ _ _ _
  · simp [Term.price,Term.fits,Term.cash,Term.value,Term.deposit,Term.minted,Term.shares,
      frame,Ambient.inject,run_demand,run_check,Expr.eval,ok.payment,zero,ite_and]
    split
    · split
      · split
        next paid =>
          split
          · split
            next supply => exact issueTail ok pre h sender zero (Nat.lt_of_le_of_lt paid fit) supply
            · exact Matches.done pre _ _ _ _
          · exact Matches.done pre _ _ _ _
        · exact Matches.done pre _ _ _ _
      · exact Matches.done pre _ _ _ _
    · exact Matches.done pre _ _ _ _

theorem funded (ok : a.Valid) (pre : Ambient.Clean s) (h : Valid s)
    (sender : caller < 2^160) (pos : 0 < a.value) (fit : maximum < 2^256) :
    Matches a s
      (Term.funded.run [.uint] (frame a s caller [minimum,maximum,deadline] static) {pending := rs})
      (if 0 < minimum then
        ask s rs [] (token s) balanceOf [a.self] fun reserve rest tr =>
          match proportion reserve (LP.supply s) a.value (a.balance - a.value) 1 with
          | none => stop s rest tr
          | some (tokens,minted) =>
            if tokens ≤ maximum ∧ minimum ≤ minted ∧ LP.supply s + minted < 2^256 then
              collect a s caller tokens minted static rest tr
            else stop s rest tr
       else stop s rs) := by
  simp [Term.funded,Term.cash,Term.value,Term.readReserve,run_start,frame,Ambient.inject,
    run_demand,run_check,Expr.eval,ok.payment,Nat.pos_iff_ne_zero]
  split
  · exact Matches.done pre _ _ _ _
  apply Matches.ask pre
  · have target := h.metadata.token
    unfold token at *
    simp [Term.asset,Expr.output,Expr.eval,Ambient.inject,Ty.fits,target]
  · simp [balanceOf,Term.who,wireArgs,Expr.output,Expr.eval,Ambient.inject,Ty.fits,ok.address]
  intro n rest fit'
  exact price ok pre h sender pos fit

end FormalEVM.DSL.Exchange.Full.Liquidity
