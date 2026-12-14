import Pure

/-! Finite sequences of already checked transitions. A failed step consumes
    the remaining gas and an affordable prefix admits a continuation. -/
namespace FormalEVM.Bridge.Pure.Client
open Ethereum (State)
open FormalEVM.EVM

inductive Span (code : Bytes) (i : Input) : Frame → Nat → Frame → Prop
  | refl (a) : Span code i a 0 a
  | first {a b c fee rest} (edge : Transition code i a fee b) (positive : 0 < fee)
    (tail : Span code i b rest c) : Span code i a (rest+fee) c

variable {code : Bytes} {i : Input} {a b c : Frame} {s t : State} {cost extra fuel : Nat}

theorem Span.trans (p : Span code i a cost b) (q : Span code i b extra c) :
    Span code i a (cost+extra) c := by
  induction p with
  | refl => simpa using q
  | @first a b d fee rest edge pos tail ih =>
    rw [Nat.add_right_comm]
    exact .first edge pos (ih q)

theorem fail (e : refStep s = .error .OutOfGass) :
    reference s (fuel+1) = .error .OutOfGass := by
  unfold refStep at e
  unfold reference
  rw [Ethereum.EVM.X]
  simp only [e,bind,Except.bind]

theorem resume (e : refStep s = .ok (t,.none)) (env : t.executionEnv = s.executionEnv) :
    reference s (fuel+1) = reference t fuel := by
  unfold refStep at e
  unfold reference
  rw [Ethereum.EVM.X]
  simp only [e,bind,Except.bind]
  rw [←env]

theorem Span.run (p : Span code i a cost b) (ready : Ready code i a s)
    (enough : gas s < fuel) :
    if gas s < cost then reference s fuel = .error .OutOfGass else
      ∃ t n, Ready code i b t ∧ Untouched s t ∧ gas t = gas s-cost ∧
        gas t<n ∧ reference s fuel = reference t n := by
  induction p generalizing s fuel with
  | refl =>
    rw [ite_eq_right (Nat.not_lt_zero _)]
    exact ⟨s,fuel,ready,⟨rfl,rfl,rfl⟩,rfl,enough,rfl⟩
  | @first a b c fee rest edge pos tail ih =>
    obtain ⟨t,step,after,spent,same⟩ := edge s ready
    cases fuel with
    | zero => omega
    | succ n =>
      by_cases low : gas s < fee
      · rw [ite_eq_left low] at step
        rw [ite_eq_left (by omega : gas s < rest+fee)]
        exact fail step
      rw [ite_eq_right low] at step
      rw [resume step same.env]
      have sub := ih after (by omega : gas t < n)
      split
      · rwa [ite_eq_left (by omega : gas t < rest)] at sub
      rw [ite_eq_right (by omega : ¬ gas t < rest)] at sub
      obtain ⟨u,m,valid,h,g,depth,eq⟩ := sub
      exact ⟨u,m,valid,⟨h.accounts.trans same.accounts,h.substate.trans same.substate,
        h.env.trans same.env⟩,by omega,depth,eq⟩

end FormalEVM.Bridge.Pure.Client
