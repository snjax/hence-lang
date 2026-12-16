import FormalEVM.IR.Auto.ServicePriceFailure

/-! A checked pricing path fixes all charges for user-defined comparisons.
    Recover the charge at the current snapshot while leaving the success
    continuation open. -/
namespace FormalEVM.IR.Auto.ServiceFirstRead
open World World.Execution
open ServiceRoutes (Hop Settlements)

def rules (r : Hop) (p : Process) : Limits := ⟨r.limits,(snapshot p).input⟩

def budget (fee : ServiceRouteSettlement.Fee) (p : Process) (peer to : Address) : Fee :=
  fun x n m => fee (snapshot p) x n peer to m

theorem resume {r : Hop} {code : EVM.Bytes} {reject collect : Nat} {ends : Settlements}
    {fee : ServiceRouteSettlement.Fee} {b p : Process} {peer to : Address} {x n : Nat}
    (path : ServiceRouteSettlement.Paths code reject collect ends r fee)
    (gate : Gate.Installed code reject)
    (hit : Region.sig (snapshot p).input = ServiceRoute.tag r.endpoint)
    (img : image b = code) (snap : snapshot b = snapshot p)
    (cpu : b.cpu = ⟨(ends r.exact).price,ServiceRouteSettlement.stack r.exact x n peer to,b.cpu.memory⟩)
    (j : State) :
    eval j b = (rules r p).resume (budget fee p peer to) j b x n := by
  have metered := path (snapshot p) x n peer to b.cpu.memory hit
  rw [←snap] at metered
  have checked := metered.eval gate.deny img cpu j (eval j) rfl
  unfold Limits.resume rules budget
  rw [←snap]
  split
  · rfl
  next bad =>
    have no : ¬ ServiceRouteSettlement.accepts r (snapshot b) x n = true := bad
    rw [ServiceReplay.CheckedPath.resume,ite_eq_right no] at checked
    exact checked

end FormalEVM.IR.Auto.ServiceFirstRead
