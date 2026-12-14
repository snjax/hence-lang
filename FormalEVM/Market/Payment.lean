import FormalEVM.DSL.Service.Payment
import FormalEVM.Market.Malformed

namespace FormalEVM.Market
open World World.Execution IR
open DSL.Exchange.Full (program)
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

/-- The permission to attach ETH is read from the compiled DSL declarations. -/
theorem Operation.payment (x : Operation) :
    program.payable x.endpoint.name =
      match x with
      | .liquidity add => add
      | .direct d _ _ => decide (d = .ethToToken)
      | _ => false := by
  cases x with
  | base m => cases m <;> decide +kernel
  | liquidity add => cases add <;> decide +kernel
  | direct d e b => cases d <;> cases e <;> cases b <;> decide +kernel
  | routed k =>
    obtain ⟨m,e,b⟩ := k
    cases m <;> cases e <;> cases b <;> decide +kernel

private theorem tokenOnly {p : Process} {sig : Nat} (e : DSL.Exchange.Exact) (to : Bool)
    (img : image p = code) (cpu : p.cpu = ⟨(Direct.Arm.token e to).pc,[sig],[]⟩)
    (nonzero : p.env.value ≠ 0) (j : State) :
    ∃ g, g ≤ 160 ∧ eval j p = Gate.rejected j p g := by
  have bad : (Direct.Arm.token e to).accepted (snapshot p) = false := by
    have no : (Direct.env (snapshot p)).value ≠ 0 := nonzero
    simp only [Direct.Arm.accepted,Direct.Arm.order,DSL.Exchange.Full.Trade.Order.active,
      no,false_and,decide_false,Bool.and_false]
  obtain ⟨g,lim,stop⟩ := Direct.declined (k:=.token e to) img rfl cpu bad j
  exact ⟨g,Nat.le_trans lim (cheapDirect _),stop⟩

private theorem routeOnly {p : Process} {sig : Nat} (k : Route.Kind)
    (img : image p = code) (cpu : p.cpu = ⟨k.pc,[sig],[]⟩)
    (nonzero : p.env.value ≠ 0) (j : State) :
    ∃ g, g ≤ 160 ∧ eval j p = Gate.rejected j p g := by
  have off : ¬ k.Ready (snapshot p) := by
    intro ok
    exact nonzero (of_decide_eq_true ok.2).1
  obtain ⟨g,lim,stop⟩ := Route.inactive (k:=k) img cpu off j
  exact ⟨g,Nat.le_trans lim (cheapRoute k),stop⟩

variable {j : State} {f : Frame}

private theorem value (pc : Nat) (sent : f.value ≠ 0) : (entered j f pc).env.value ≠ 0 := by
  have h (g : Nat) (cpu : EVM.Frame) : (next (start j f) g cpu j).env.value = f.value := rfl
  unfold entered
  rw [h]
  exact sent

theorem nonpayable (native : Calls.precompile f.codeAt = false)
    (img : j.ledger.code f.codeAt = code) (free : j.ledger.state.transient f.owner 0 = 0)
    (x : Operation) (hit : x.Hit (Pure.input f))
    (closed : program.payable x.endpoint.name = false) (sent : f.value ≠ 0) : Refusal j f := by
  have bound := (dispatch img native).2.2
  have go := hit.execution native img
  rw [x.payment] at closed
  cases x with
  | base m =>
    exact rejected (m:=m) native img free hit.base (fun ok => sent ok.2.1.1)
  | liquidity add =>
    cases add with
    | true => contradiction
    | false =>
      exact refusedAt (pc:=1774) free go bound (g:=34) (by decide)
        (Liquidity.removeShort (sig:=Region.sig (Pure.input f)) (enteredImage img 1774) rfl (.inr (value (j:=j) 1774 sent)) j)
  | routed k =>
    exact rejectedEntry free k.pc go bound
      (routeOnly (sig:=Region.sig (Pure.input f)) k (enteredImage img k.pc) rfl (value (j:=j) k.pc sent) j)
  | direct d e to =>
    cases d with
    | ethToToken => contradiction
    | tokenToEth =>
      let k := Direct.Arm.token e to
      exact rejectedEntry free k.pc go bound
        (tokenOnly (sig:=Region.sig (Pure.input f)) e to (enteredImage img k.pc) rfl (value (j:=j) k.pc sent) j)

end FormalEVM.Market
