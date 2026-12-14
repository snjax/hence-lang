import FormalEVM.Proof.Account.Proxy.Invariant
import FormalEVM.Proof.Account.Proxy.Execute

namespace FormalEVM.Proof.Account.Proxy
open World World.Execution
set_option maxRecDepth 8000
set_option maxHeartbeats 500000

def Resolved (d : Config) (old fresh : Bytes) (slot : String) (c c' : DSL.Contract)
    (j : State) (z : Snapshot) (f : Frame) (a : Outcome) :=
  ∃ t, Effect d c c' j z f a t ∧ Ready d f.owner old fresh slot a.pending t

variable {d : Config} {old fresh : Bytes} {slot v u : String} {c c' : DSL.Contract}
    {j : State} {z : Snapshot} {f : Frame} {a : Outcome} {target : Address}

theorem Ready.selected (r : Ready d f.owner old fresh slot j z) :
    (message d j f).target = if z.active then d.second else d.first := by
  change Fin.ofNat _ (d.word (j.ledger.state.current f.owner tag)) = _
  rw [r.version,d.link]

theorem Ready.forward (r : Ready d f.owner old fresh slot j z)
    (atCode : f.codeAt = f.owner) (ordinary : EVM.read 4 f.data ≠ selector)
    (bounded : Bounded (executeCode d j f (if z.active then fresh else old)).1) :
    Execution.run j f = some (expectedCode d j f (if z.active then fresh else old)) := by
  refine runCode ordinary (by rw [atCode,r.proxy]) (by rw [atCode,r.native]) ?_ ?_ ?_
  · change j.ledger.code (message d j f).target = _
    rw [r.selected]
    split
    · exact r.second
    · exact r.first
  · change Calls.precompile (message d j f).target = false
    rw [r.selected]
    split
    · exact r.native2
    · exact r.native1
  · generalize (executeCode d j f _).1 = result at bounded ⊢
    cases bounded with
    | exception => exact .exception
    | revert => exact .revert (Nat.zero_le _)
    | success small => exact .success (Nat.le_trans small d.width_ge)

private theorem deniedEffect (r : Ready d f.owner old fresh slot j z) (left : Nat)
    (obs : List Observation) :
    Resolved d old fresh slot c c' j z f (denied j left obs) := by
  unfold denied
  split
  · exact ⟨z,.failure (.inl rfl) rfl rfl,r⟩
  · exact ⟨z,.failure (.inr rfl) rfl rfl,r⟩

theorem Ready.forwarded (r : Ready d f.owner old fresh slot j z)
    (ordinary : EVM.read 4 f.data ≠ selector)
    {rt : Bytes} {bound : Nat}
    (law : Response (if z.active then c' else c) slot bound (localState j f) z.book f
      (grant d j f) (executeCode d j f rt)) :
    Resolved d old fresh slot c c' j z f (expectedCode d j f rt) := by
  unfold expectedCode
  split
  · exact ⟨z,.failure (.inl rfl) rfl rfl,r⟩
  split
  · exact deniedEffect r _ _
  dsimp only
  cases halt : (executeCode d j f rt).1 with
  | exception | unsupported => exact deniedEffect r _ _
  | done rev data left =>
    cases rev
    · obtain ⟨frame,t,rep,ok⟩ := law.success halt
      simp only [settled,accepted]
      split
      · exact ⟨z,.failure (.inl rfl) rfl rfl,r⟩
      · let st := (executeCode d j f rt).2
        let target := (message d j f).target
        let touched := j.touch target
        have ready : Ready d f.owner old fresh slot touched z :=
          ⟨r.proxy,r.first,r.second,r.native,r.native1,r.native2,r.version,r.rep⟩
        have version : st.current tag = z.active.toNat := by
          have far : tag ≠ f.sender.val :=
            Nat.ne_of_gt (Nat.lt_trans f.sender.isLt reserved)
          exact (frame _ far).trans r.version
        refine ⟨⟨z.active,t⟩,.method ordinary rfl ?_ rfl ok,ready.publish (t := ⟨z.active,t⟩) st version rep⟩
        intro addr k hn
        change (if addr = f.owner then st.current else j.ledger.state.current addr) k = _
        by_cases same : addr = f.owner
        · rw [ite_eq_left same,same]
          exact frame _ (hn.resolve_left (not_not_intro same))
        · rw [ite_eq_right same]
    · have bound := law.bounded
      rw [halt] at bound
      cases bound
      simp only [settled,ite_self]
      exact deniedEffect r _ _

end FormalEVM.Proof.Account.Proxy
