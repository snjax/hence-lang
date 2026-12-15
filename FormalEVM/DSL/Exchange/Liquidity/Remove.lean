import FormalEVM.DSL.Exchange.Liquidity.Branch

namespace FormalEVM.DSL.Exchange.Full.Liquidity

set_option maxHeartbeats 2000000
open Service (Answer)

variable {a : Ambient} {s : State} {caller amount minETH minTokens deadline q : Nat}
    {static : Bool} {rs : List Answer} {tr : Trace}

theorem burnTail (ok : a.Valid) (pre : Ambient.Clean s) (h : Valid s)
    (sender : caller < 2^160) (funded : amount ≤ LP.balance s caller)
    (pos : 0 < LP.supply s) (x : amount * a.balance < 2^256) (y : amount * q < 2^256) :
    Matches a s (run (frame a s caller [amount,minETH,minTokens,deadline] static)
      (live rs tr [q]) Term.burn [.uint,.uint] [Term.eth,Term.tokens])
      (refund s caller amount (amount*a.balance/LP.supply s)
        (amount*q/LP.supply s) static rs tr) := by
  unfold Term.burn
  rw [run_write (u := .debit (.field "units" caller) amount)]
  · cases static
    · simp only [frame,Bool.false_eq_true,ite_false]
      rw [run_write (u := .debit (.scalar "shares") amount)]
      · have eth := Nat.lt_of_le_of_lt (Nat.div_le_self _ (LP.supply s)) x
        have token := Nat.lt_of_le_of_lt (Nat.div_le_self _ (LP.supply s)) y
        apply release (args := [amount,minETH,minTokens,deadline]) ok pre h sender funded eth token
        all_goals
          intro tail
          unfold LP.supply at *
          simp [Term.eth,Term.tokens,Term.cash,Term.shares,frame,Expr.eval,Ambient.inject,
            Nat.ne_of_gt pos]
      · rfl
    · exact Matches.done pre _ _ _ _
  · rfl

private theorem paid (ok : a.Valid) (pre : Ambient.Clean s) (h : Valid s)
    (sender : caller < 2^160) (positive : 0 < amount) (pos : 0 < LP.supply s) :
    Matches a s (run (frame a s caller [amount,minETH,minTokens,deadline] static)
      (live rs tr [q]) Term.withdraw [.uint,.uint] [Term.eth,Term.tokens])
      (match proportion a.balance q amount (LP.supply s) 0 with
       | none => stop s rs tr
       | some (eth,tokens) =>
          if minETH ≤ eth ∧ minTokens ≤ tokens ∧ amount ≤ LP.balance s caller then
            refund s caller amount eth tokens static rs tr
          else stop s rs tr) := by
  have nz : s (.scalar "shares") ≠ 0 := Nat.ne_of_gt pos
  have normal : proportion a.balance q amount (LP.supply s) 0 =
      if amount*a.balance < 2^256 ∧ amount*q < 2^256 then
        some (amount*a.balance/LP.supply s,amount*q/LP.supply s)
      else none := by
    by_cases small : amount*a.balance < 2^256
    · have fit := Nat.lt_of_le_of_lt (Nat.div_le_self _ (LP.supply s)) small
      simp [proportion,positive,pos,small,fit]
    · simp [proportion,small]
  rw [normal]
  unfold LP.supply LP.balance
  simp [Term.withdraw,Term.fits,Term.cash,Term.eth,Term.tokens,Term.shares,Term.units,
    frame,Ambient.inject,run_demand,run_check,Expr.eval,nz]
  split
  next x =>
    split
    next y =>
      simp only [x,y,and_self,ite_true,ite_and]
      split
      · split
        · split
          · exact burnTail ok pre h sender ‹_› pos x y
          · exact Matches.done pre _ _ _ _
        · exact Matches.done pre _ _ _ _
      · exact Matches.done pre _ _ _ _
    next y =>
      simp only [y,and_false,ite_false]
      exact Matches.done pre _ _ _ _
  next x =>
    simp only [x,false_and,ite_false]
    exact Matches.done pre _ _ _ _

theorem remove_iff {o : Service.Outcome} {t : State} (ok : a.Valid) (pre : Ambient.Clean s)
    (h : Valid s) (sender : caller < 2^160) (fit : amount < 2^256)
    (eth : minETH < 2^256) (tokens : minTokens < 2^256) (time : deadline < 2^256) :
    program.admits (.named "removeLiquidity") a
      {sender := caller,args := [amount,minETH,minTokens,deadline],read := s,static} rs o t ↔
    remove a s caller amount minETH minTokens deadline static rs = some (o,t) := by
  apply Matches.admits ok pre h sender _ o t
  rw [Term.remove_entry]
  by_cases z : a.value = 0
  · simp only [Service.Entry.execute,Term.redemption]
    simp [Ty.fits,fit,eth,tokens,time,z,remove,run_start,
      Term.shares,Term.readReserve,run_demand,Expr.eval,LP.supply,Ambient.inject]
    by_cases amt : amount = 0
    · simp [amt]
      exact Matches.done pre _ _ _ _
    by_cases timely : a.timestamp < deadline
    · by_cases e : minETH = 0
      · simp [amt,timely,e]
        exact Matches.done pre _ _ _ _
      by_cases t : minTokens = 0
      · simp [amt,timely,e,t]
        exact Matches.done pre _ _ _ _
      by_cases empty : s (.scalar "shares") = 0
      · simp [amt,timely,e,t,empty]
        exact Matches.done pre _ _ _ _
      · simp [amt,timely,e,t,empty,Nat.pos_of_ne_zero]
        apply Matches.ask pre
        · have target := h.metadata.token
          unfold token at *
          simp [Term.asset,Expr.output,Expr.eval,Ambient.inject,Ty.fits,target]
        · simp [balanceOf,Term.who,wireArgs,Expr.output,Expr.eval,Ambient.inject,Ty.fits,ok.address]
        intro n rest fit
        exact paid ok pre h sender (Nat.pos_of_ne_zero amt) (Nat.pos_of_ne_zero empty)
    · simp [amt,timely]
      exact Matches.done pre _ _ _ _
  · simp [Service.Entry.execute,Term.redemption,z,remove]
    exact Matches.done pre _ _ _ _

end FormalEVM.DSL.Exchange.Full.Liquidity
