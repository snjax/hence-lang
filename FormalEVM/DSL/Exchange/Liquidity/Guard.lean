import FormalEVM.DSL.Service.Guard
import FormalEVM.DSL.Exchange.Liquidity.Add
import FormalEVM.DSL.Exchange.Liquidity.Remove

namespace FormalEVM.DSL.Exchange.Full.Liquidity
open Service (Answer)

/-- First attempted transient write, after ABI validation and before the
    registry or reserve call. A fresh pool has no minimum LP condition. -/
def addActive (a : Ambient) (s : State) (minimum maximum deadline : Nat) : Bool :=
  decide (a.timestamp < deadline ∧ 0 < maximum ∧ 0 < a.value ∧
    (if 0 < LP.supply s then 0 < minimum
     else factory s ≠ 0 ∧ token s ≠ 0 ∧ 10^9 ≤ a.value))

def removeActive (a : Ambient) (s : State) (amount minETH minTokens deadline : Nat) : Bool :=
  decide (a.value = 0 ∧ 0 < amount ∧ a.timestamp < deadline ∧ 0 < minETH ∧ 0 < minTokens ∧
    0 < LP.supply s)

/-- A rejected request, including re-entry, cannot consume an external
    reply or append a trace. In static context only an active request faults. -/
def guarded (s : State) (rs : List Answer) (locked active static : Bool) (run : Verdict) : Verdict :=
  if locked then stop s rs
  else if active && static then stop s rs [] .staticViolation
  else run

variable {a : Ambient} {s t : State} {rs : List Answer} {caller : Nat} {static locked : Bool}
    {minimum maximum amount minETH minTokens deadline : Nat} {o : Service.Outcome}

theorem stop_iff (why : Failure) :
    stop s rs [] why = some (o,t) ↔ rs = [] ∧ o = ⟨.failure why,[]⟩ ∧ t = s := by
  cases rs <;> simp [stop,eq_comm]

theorem guarded_iff {target : Service.Target} {args : List Nat} {active : Bool} {run : Verdict}
    (body : program.admits target a {sender := caller,args,read := s,static} rs o t ↔
      run = some (o,t)) :
    program.guardedAdmits locked active target a {sender := caller,args,read := s,static} rs o t ↔
      guarded s rs locked active static run = some (o,t) := by
  cases locked
  · by_cases h : (active && static) = true <;>
      simp [Service.Program.guardedAdmits,guarded,h,stop_iff,body]
  · exact (stop_iff _).symm

theorem add_inactive (off : addActive a s minimum maximum deadline = false) :
    add a s caller minimum maximum deadline static rs = stop s rs := by
  simp only [addActive,decide_eq_false_iff_not] at off
  unfold add
  split
  next h =>
    have bad := fun x => off ⟨h.1,h.2.1,h.2.2,x⟩
    split
    next yes => rw [ite_eq_left yes] at bad; rw [ite_eq_right bad]
    next no => rw [ite_eq_right no] at bad; rw [ite_eq_right bad]
  · rfl

theorem remove_inactive (off : removeActive a s amount minETH minTokens deadline = false) :
    remove a s caller amount minETH minTokens deadline static rs = stop s rs := by
  simp only [removeActive,decide_eq_false_iff_not] at off
  exact ite_eq_right off

theorem add_guarded_iff (ok : a.Valid) (pre : Ambient.Clean s)
    (h : Valid s) (sender : caller < 2^160)
    (lo : minimum < 2^256) (hi : maximum < 2^256) (time : deadline < 2^256) :
    program.guardedAdmits locked (addActive a s minimum maximum deadline) (.named "addLiquidity") a
      {sender := caller,args := [minimum,maximum,deadline],read := s,static} rs o t ↔
    guarded s rs locked (addActive a s minimum maximum deadline) static
      (add a s caller minimum maximum deadline static rs) = some (o,t) :=
  guarded_iff (add_iff ok pre h sender lo hi time)

theorem remove_guarded_iff (ok : a.Valid) (pre : Ambient.Clean s)
    (h : Valid s) (sender : caller < 2^160) (fit : amount < 2^256)
    (eth : minETH < 2^256) (tokens : minTokens < 2^256) (time : deadline < 2^256) :
    program.guardedAdmits locked (removeActive a s amount minETH minTokens deadline)
      (.named "removeLiquidity") a
      {sender := caller,args := [amount,minETH,minTokens,deadline],read := s,static} rs o t ↔
    guarded s rs locked (removeActive a s amount minETH minTokens deadline) static
      (remove a s caller amount minETH minTokens deadline static rs) = some (o,t) :=
  guarded_iff (remove_iff ok pre h sender fit eth tokens time)

end FormalEVM.DSL.Exchange.Full.Liquidity
