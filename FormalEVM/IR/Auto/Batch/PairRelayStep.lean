import FormalEVM.IR.Auto.Batch.PairRelay

/-! Commit or discard a selected implementation's certified transition.
    The route runs on the frame after any host prefix has consumed its gas. -/
namespace FormalEVM.IR.Auto.Batch.PairProxy
open EVM World.Execution Coverage PairHistory Proof.Account.Proxy ServiceReplay ProxyJournal

attribute [local irreducible] World.Execution.run eval World.Execution.drive
set_option maxRecDepth 4500

variable {α β : Type} {left : Model α} {right : Model β} {extend : α → β}
  {d : Config} {j : State} {f : World.Frame} {r : Route} {keep : Bool}
  {live : LP.Scope} {z : Sum α β}

/-- The host can still run out of gas after the child succeeded. In that
    case the restored state is the host's entry, before creating the ticket. -/
theorem ordinaryResult (ordinary : EVM.read 4 f.data ≠ Proof.Account.Proxy.selector)
    (routed : route d j f = some r) :
    ((r.result d j f).exit.success = false ∧ (r.result d j f).pending = j) ∨
      ∃ o, r = .delegated o ∧ (ProxyJournal.relay d j f o).exit.success = true := by
  cases r with
  | admin => exact False.elim (ordinary (adminOnly routed))
  | short => exact .inl ⟨rfl,rfl⟩
  | deep =>
    left
    simp only [Route.result,Proof.Account.Proxy.denied]
    split <;> exact ⟨rfl,rfl⟩
  | delegated o =>
    by_cases ok : (ProxyJournal.relay d j f o).exit.success = true
    · exact .inr ⟨o,rfl,ok⟩
    left
    change (ProxyJournal.relay d j f o).exit.success = false ∧
      (ProxyJournal.relay d j f o).pending = j
    revert ok
    simp only [ProxyJournal.relay,accepted,Proof.Account.Proxy.denied]
    split <;> split <;> intro h <;> first | exact ⟨rfl,rfl⟩ | exact False.elim (h rfl)

theorem Selected.next (selected : Selected left right d j f live z)
    (ordinary : EVM.read 4 f.data ≠ Proof.Account.Proxy.selector)
    (routed : route d j f = some r)
    (pre : Tracks left right live z (project j f.owner)) :
    ∃ u, Change left right extend d ⟨j,f,r.result d j f,keep⟩ z u ∧
      Tracks left right live u (project (r.result d j f).pending f.owner) := by
  rcases ordinaryResult ordinary routed with ⟨failed,back⟩ | ⟨o,rfl,success⟩
  · exact ⟨z,.failed failed,by rw [back]; exact pre⟩
  cases z with
  | inl a =>
    obtain ⟨b,step,post⟩ := forwardedOf (v := false) (m := left) (d := d)
      (q := ⟨j,f,ProxyJournal.relay d j f o,keep⟩) pre.1 routed rfl success
      (selected.checked.2 o (ProxyJournal.entered routed).2.1)
    exact ⟨_,.earlier step,post⟩
  | inr a =>
    obtain ⟨b,step,post⟩ := forwardedOf (v := true) (m := right) (d := d)
      (q := ⟨j,f,ProxyJournal.relay d j f o,keep⟩) pre.1 routed rfl success
      (selected.checked.2 o (ProxyJournal.entered routed).2.1)
    exact ⟨_,.later step,post⟩

/-- The containing journal may discard even a successful host call. -/
theorem Selected.settle (selected : Selected left right d j f live z)
    (ordinary : EVM.read 4 f.data ≠ Proof.Account.Proxy.selector)
    (routed : route d j f = some r)
    (pre : Tracks left right live z (project j f.owner)) :
    let q : RecordedCall := ⟨j,f,r.result d j f,keep⟩
    ∃ u, Change left right extend d q z u ∧ Tracks left right live u q.atExit ∧
      Tracks left right live (if q.keep then u else z) q.after := by
  intro q
  obtain ⟨u,step,post⟩ := selected.next (extend := extend) (keep := keep) ordinary routed pre
  refine ⟨u,step,post,?_⟩
  split
  next keepCall =>
    rw [settledOf _ keepCall]
    · exact post
    intro failed
    rcases ordinaryResult ordinary routed with ⟨_,back⟩ | ⟨o,rfl,success⟩
    · exact back
    exact False.elim (Bool.noConfusion (success.symm.trans failed))
  next discard =>
    rw [RecordedCall.after,ite_eq_right discard]
    exact pre

end FormalEVM.IR.Auto.Batch.PairProxy
