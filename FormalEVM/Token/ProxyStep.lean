import FormalEVM.Token.Proxy

namespace FormalEVM.Token.Fixed.Proxy
open World World.Execution Proof.Account.Proxy
set_option maxRecDepth 10000
set_option maxHeartbeats 700000

/-- The logical child result is committed exactly when the outer frame
    accepts it. The non-success case includes a failed final RETURN. -/
inductive Effect (d : Config) (j : State) (z : Snapshot) (f : Frame) (out : Outcome)
    (t : Snapshot) (next : DSL.State) : Prop where
  | failure (bad : out.exit.success = false) (rolled : out.pending = j) (same : t = z)
  | upgrade (authorized : MayUpgrade d f) (done : out.exit = .returned [])
      (only : ∀ addr k, addr ≠ f.owner ∨ k ≠ tag →
        out.pending.ledger.state.current addr k = j.ledger.state.current addr k)
      (result : t = ⟨true,z.book⟩)
  | method (normal : EVM.read 4 f.data ≠ selector) {bs} (done : out.exit = .returned bs)
      (only : ∀ addr k, addr ≠ f.owner ∨ ¬ Writable (Pure.input f) (context j f) k →
        out.pending.ledger.state.current addr k = j.ledger.state.current addr k)
      (result : t = ⟨z.active,next⟩)

variable {d : Config} {target : Address} {a b : Version} {keys : Scope} {j : State}
    {z t : Snapshot} {f : Frame} {out : Outcome} {next : DSL.State}

def Resolved (d : Config) (a b : Version) (keys : Scope) (j : State)
    (z : Snapshot) (f : Frame) (out : Outcome) (next : DSL.State) :=
  ∃ t, Effect d j z f out t next ∧ Ready d f.owner a b keys out.pending t

theorem Ready.activate (r : Ready d f.owner a b keys j z) (h : Migration a b)
    (hit : EVM.read 4 f.data = selector) :
    Resolved d a b keys j z f (adminReceipt d j f) next := by
  unfold adminReceipt
  split
  next auth =>
    split
    · exact ⟨z,.failure rfl rfl rfl,r⟩
    next funded =>
      have rw : f.readOnly = false := Bool.eq_false_iff.mpr (fun h => funded (.inl h))
      have toB : Migration (active a b z) b := by
        unfold active
        split
        · exact ⟨⟨rfl,rfl,h.compatible.target,h.compatible.target⟩,h.target,h.target⟩
        · exact h
      obtain ⟨stored,only⟩ := r.stored.activate (e := context j f) toB
      let st := (project j f.owner).store (context j f) tag 1
      refine ⟨⟨true,z.book⟩,
        .upgrade ⟨hit,full hit,Fin.ext auth.1.symm,auth.2,rw⟩ rfl ?_ rfl,
        r.publish (t := ⟨true,z.book⟩) stored⟩
      intro addr k guard
      change (if addr = f.owner then st.current else j.ledger.state.current addr) k = _
      by_cases same : addr = f.owner
      · rw [ite_eq_left same,same]
        exact only _ (guard.resolve_left (not_not_intro same))
      · rw [ite_eq_right same]
  split <;> exact ⟨z,.failure rfl rfl rfl,r⟩

private theorem rollback (r : Ready d f.owner a b keys j z) (left : Nat)
    (obs : List Observation) (bs : Bytes) :
    Resolved d a b keys j z f (denied j left obs bs) next := by
  unfold denied
  split <;> exact ⟨z,.failure rfl rfl rfl,r⟩

theorem Ready.forwarded (r : Ready d f.owner a b keys j z)
    (normal : EVM.read 4 f.data ≠ selector)
    (stored : Stored (active a b z) keys tag z.active.toNat
        (childRun d j f (active a b z)).2 next)
    (frame : Preserves (Pure.input f) (context j f) (localState j f)
        (childRun d j f (active a b z)).2) :
    Resolved d a b keys j z f (expectedCode d j f (active a b z).runtime) next := by
  unfold expectedCode
  split
  · exact ⟨z,.failure rfl rfl rfl,r⟩
  split
  · exact rollback r _ _ _
  dsimp only
  cases (executeCode d j f (active a b z).runtime).1 with
  | exception | unsupported => exact rollback r _ _ _
  | done rev data left =>
    cases rev
    · simp only [settled,accepted]
      split
      · exact ⟨z,.failure rfl rfl rfl,r⟩
      · let st := (childRun d j f (active a b z)).2
        let touched := j.touch (message d j f).target
        have link : Ready d f.owner a b keys touched z :=
          ⟨r.wide,r.proxy,r.first,r.second,r.native,r.native1,r.native2,r.stored⟩
        refine ⟨⟨z.active,next⟩,.method normal rfl ?_ rfl,
          link.publish (t := ⟨z.active,next⟩) stored⟩
        intro addr k hn
        change (if addr = f.owner then st.current else j.ledger.state.current addr) k = _
        by_cases same : addr = f.owner
        · rw [ite_eq_left same,same]
          exact frame _ (hn.resolve_left (not_not_intro same))
        · rw [ite_eq_right same]
    · exact rollback r _ _ _

def result (d : Config) (a b : Version) (j : State) (z : Snapshot) (f : Frame) :=
  if EVM.read 4 f.data = selector then adminReceipt d j f
  else expectedCode d j f (active a b z).runtime

structure Step (d : Config) (a b : Version) (keys : Scope) (j : State) (z : Snapshot)
    (f : Frame) (out : Outcome) (t : Snapshot) : Prop where
  exactRun : out = result d a b j z f
  selected : (message d j f).target = if z.active then d.second else d.first
  model : ∃ next, Delegated d j f (active a b z) keys z.book next ∧
    Effect d j z f out t next

theorem Ready.step (r : Ready d target a b keys j z) (h : Migration a b)
    (loc : Proof.Account.Direct target f) (layout : Layout keys f) :
    ∃ out t, Execution.run j f = some out ∧ Step d a b keys j z f out t ∧
      Ready d target a b keys out.pending t := by
  obtain ⟨rfl,atCode⟩ := loc
  obtain ⟨x,law,fits,stored,frame⟩ := r.delegate h layout
  by_cases hit : EVM.read 4 f.data = selector
  · obtain ⟨t,effect,post⟩ := r.activate (next := x) h hit
    have actual := adminRun (f := f) (d := d) (j := j) (by rw [atCode,r.native])
      (by rw [atCode,r.proxy]) hit
    exact ⟨_,t,actual,⟨by rw [result,ite_eq_left hit],r.selected,x,law,effect⟩,post⟩
  · obtain ⟨t,effect,post⟩ := r.forwarded hit stored frame
    exact ⟨_,t,r.forward atCode hit fits,
      ⟨by rw [result,ite_eq_right hit],r.selected,x,law,effect⟩,post⟩

theorem Step.activation (r : Step d a b keys j z f out t)
    (hit : EVM.read 4 f.data = selector) :
    out.exit.success = true ↔ MayUpgrade d f ∧ adminNeed j f ≤ f.gas := by
  rw [r.exactRun,result,ite_eq_left hit]
  exact activate_iff d j f hit

end FormalEVM.Token.Fixed.Proxy
