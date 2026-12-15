import FormalEVM.DSL.Exchange.Liquidity.Branch

namespace FormalEVM.DSL.Exchange.Full.Liquidity

set_option maxHeartbeats 2000000
open Service (Answer)

variable {a : Ambient} {s : State} {caller minimum maximum deadline q : Nat}
    {static : Bool} {rs : List Answer} {tr : Trace}

private theorem seed (ok : a.Valid) (pre : Ambient.Clean s) (h : Valid s)
    (sender : caller < 2^160) (empty : LP.supply s = 0) (fit : maximum < 2^256) :
    Matches a s (run (frame a s caller [minimum,maximum,deadline] static)
      (live rs tr [q]) Term.seed [.uint] [Term.cash])
      (collect a s caller maximum a.balance static rs tr) := by
  unfold Term.seed
  rw [run_write (u := .assign (.scalar "shares") a.balance)]
  · cases static
    · simp only [frame,Bool.false_eq_true,ite_false]
      rw [run_write (u := .assign (.field "units" caller) a.balance)]
      · have bound := ok.balance
        have minted : LP.supply s + a.balance < 2^256 := by simp [empty,bound]
        apply contribute (args := [minimum,maximum,deadline]) (initial := true)
          ok pre h sender fit (fun _ => empty) minted
        all_goals intro tail; rfl
      · rfl
    · exact Matches.done pre _ _ _ _
  · rfl

theorem Term.Floor.accepts (floor : Term.Floor) (c : Context)
    (paid : 0 < c.read (.scalar "$value")) :
    floor.test.eval c = some 1 ↔ floor.minimum ≤ c.read (.scalar "$value") := by
  rcases floor with ⟨_|_,n⟩ <;>
    simp [Term.Floor.test,Term.Floor.minimum,Term.value,Expr.eval,Nat.max_le,paid,Nat.succ_le_iff]

theorem fresh {floor : Term.Floor} (ok : a.Valid) (pre : Ambient.Clean s) (h : Valid s)
    (sender : caller < 2^160) (empty : LP.supply s = 0) (fit : maximum < 2^256)
    (paid : 0 < a.value) :
    Matches a s
      ((Term.freshWith floor).run [.uint] (frame a s caller [minimum,maximum,deadline] static) {pending := rs})
      (if factory s ≠ 0 ∧ token s ≠ 0 ∧ floor.minimum ≤ a.value then
        ask s rs [] (factory s) registry [token s] fun exchange rest tr =>
          if exchange = a.self then collect a s caller maximum a.balance static rest tr
          else stop s rest tr
       else stop s rs) := by
  unfold factory token
  simp [Term.freshWith,Term.asset,run_start,run_demand,Expr.eval,
    frame,Ambient.inject,ite_and,Term.Floor.accepts,paid]
  split
  · exact Matches.done pre _ _ _ _
  split
  · exact Matches.done pre _ _ _ _
  split
  next permitted =>
    apply Matches.ask pre
    · have target := h.metadata.factory
      unfold factory at target
      simp [Expr.output,Expr.eval,Ambient.inject,Ty.fits,target]
    · have asset := h.metadata.token
      unfold token at asset
      simp [registry,wireArgs,Expr.output,Expr.eval,Ambient.inject,Ty.fits,asset]
    intro address rest fits
    simp [run_demand,Term.who,Expr.eval,Ambient.inject]
    split
    · exact seed ok pre h sender empty fit
    · exact Matches.done pre _ _ _ _
  · exact Matches.done pre _ _ _ _

end FormalEVM.DSL.Exchange.Full.Liquidity
