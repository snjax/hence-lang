import FormalEVM.IR.Auto.ServiceRouteExecution

/-! A continuation-independent cut. Replaying the checked prefix must return
    its continuation on the same frame and operands for *all* continuations.
    This rules out stopping early, including on short gas or a missing child.
    No condition on the final outcome of the parent is imposed. -/
namespace FormalEVM.IR.Auto
open World World.Execution
open scoped Classical
variable {α β : Type}

def Visits (step : (Process → α → β → Option Outcome) → Option Outcome)
    (p : Process) (x : α) (y : β) : Prop :=
  ∀ k, step k = k p x y

namespace Visits
variable {step : (Process → α → β → Option Outcome) → Option Outcome}
  {p : Process} {x : α} {y : β} {j : State} {result : Option Outcome}

/-- Transfer a checked path to an intermediate frame. The two continuations
    agree on all valid inputs and must disagree outside the certified domain. -/
theorem cut (visit : Visits step p x y) (valid : Process → α → β → Prop)
    (check : ∀ k, (∀ q a b, valid q a b → eval j q = k q a b) → result = step k) :
    valid p x y ∧ result = eval j p := by
  have follow (fallback : Option Outcome) :
      result = if valid p x y then eval j p else fallback :=
    let k := fun q a b => if valid q a b then eval j q else fallback
    (check k (fun _ _ _ h => (ite_eq_left h).symm)).trans (visit k)
  by_cases ok : valid p x y
  · exact ⟨ok,(follow none).trans (ite_eq_left ok)⟩
  have h := (follow none).symm.trans (follow (some ⟨j,.exception,0,[]⟩))
  simp [ok] at h

/-- A marker lets success inversion read the history of a prefix even if
    the real continuation fails. It never replaces a user-visible outcome. -/
noncomputable def marker (p : Process) (x : α) (y : β) (o : Outcome)
    (q : Process) (a : α) (b : β) : Option Outcome :=
  if q = p ∧ a = x ∧ b = y then some o else none

theorem mark (visit : Visits step p x y) (o : Outcome) :
    step (marker p x y o) = some o := (visit _).trans (ite_eq_left ⟨rfl,rfl,rfl⟩)

theorem marked {q : Process} {a : α} {b : β} {o : Outcome}
    (h : marker p x y o q a b = some o) : q = p ∧ a = x ∧ b = y := by
  unfold marker at h
  split at h
  · assumption
  contradiction

end Visits

namespace ServiceRoutePrice
open ServiceRoutes (Hop Sites Settlements)
variable {code : EVM.Bytes} {sites : Sites} {ends : Settlements}
  {query reject exit gas : Nat} {j : State} {f : World.Frame}
  {p b : Process} {hop : Hop} {token peer to : Address} {x n : Nat}
set_option maxRecDepth 16000

theorem History.visit (h : History code sites ends query reject exit gas)
    (ready : ServiceRoutes.Ready code sites j f hop token peer to p)
    (visit : Visits (replay j p query reject exit gas ends token peer to hop.exact) b x n) :
    AtSettlement code token ends hop peer to b x n ∧ World.Execution.eval j p = World.Execution.eval j b ∧
    ∃ r, n < EVM.modulus ∧ r < EVM.modulus ∧
      (hop.exact = .input → n = ServiceReplay.arg (snapshot p) 0) ∧
      DSL.Exchange.price hop.exact r (snapshot p).balance n = .success x ∧ snapshot b = snapshot p ∧
      ∀ s, ServiceRouteSource.sameFactory j f hop s →
        ServiceRouteSource.Reads f.owner (ServiceRouteSource.answers hop peer.val (answers hop.exact n r))
          (ServiceRouteSource.history hop (snapshot p) s peer.val ++ effects p token peer hop.exact n r)
          b.observations := by
  let o : Outcome := ⟨j,.returned [],0,[]⟩
  obtain ⟨q,r,a,z,nw,rw,input,price,same,_,hit,seen⟩ := h.observed ready (visit.mark o) rfl
  obtain ⟨rfl,rfl,rfl⟩ := Visits.marked hit
  suffices step : AtSettlement code token ends hop peer to q z a ∧ World.Execution.eval j p = World.Execution.eval j q from
    ⟨step.1,step.2,r,nw,rw,input,price,same,seen⟩
  refine visit.cut (AtSettlement code token ends hop peer to) ?_
  intro k follow
  have ctx : Site code token p :=
    ⟨ready.img,ready.slot,ready.balance,ready.rw,ready.size,ready.busy,ready.owner⟩
  have cpu := ready.cpu
  cases side : hop.exact <;> rw [side] at cpu
  · refine h.input ctx cpu (ready.positive side) j k ?_
    intro b x arg
    exact follow b x _ ⟨⟨arg.img,arg.direct,arg.busy,arg.rw⟩,arg.fit,
      by rw [side]; exact arg.cpu,arg.sizeEq,arg.slot⟩
  · refine h.output ctx cpu j k ?_
    intro b x n arg
    exact follow b x n ⟨⟨arg.img,arg.direct,arg.busy,arg.rw⟩,arg.fit,
      by rw [side]; exact arg.cpu,arg.sizeEq,arg.slot⟩

end ServiceRoutePrice
end FormalEVM.IR.Auto
