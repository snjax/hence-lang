import FormalEVM.Token.Launch
import FormalEVM.Token.ProxyStep

namespace FormalEVM.Token.Fixed.Proxy
open World World.Execution Proof.Account.Proxy
set_option maxRecDepth 10000
set_option maxHeartbeats 700000

variable {d : Config} {target sender : Address} {a b : Version} {keys : Scope}
    {j final : State} {z t last : Snapshot} {f : Frame} {out : Outcome}
    {calls : List Invocation} {receipts : List Outcome}

theorem Step.next (h : Step d a b keys j z f out t) :
    t.active = (z.active || switched d f out) := by
  obtain ⟨_,_,effect⟩ := h.model
  cases effect with
  | failure bad _ same => simp [switched,bad,same]
  | upgrade ok done resultOnly result =>
    obtain ⟨hit,len,admin,value,ro⟩ := ok
    simp [result,switched,hit,len,admin,value,ro,done,Exit.success]
  | method normal _ _ result => simp [result,switched,normal]

theorem Step.changes (h : Step d a b keys j z f out t) (change : z.active ≠ t.active) :
    MayUpgrade d f ∧ adminNeed j f ≤ f.gas ∧ out.exit = .returned [] ∧
    z.active = false ∧ t.active = true ∧ t.book = z.book ∧
    ∀ addr k, addr ≠ f.owner ∨ k ≠ tag →
        out.pending.ledger.state.current addr k = j.ledger.state.current addr k := by
  obtain ⟨_,_,effect⟩ := h.model
  cases effect with
  | failure _ _ same => exact False.elim (change (congrArg Snapshot.active same.symm))
  | method _ _ _ eq => simp [eq] at change
  | upgrade auth done only result =>
    have funded := ((h.activation auth.1).mp (by rw [done]; rfl)).2
    subst t
    exact ⟨auth,funded,done,Bool.eq_false_iff.mpr change,rfl,rfl,only⟩

theorem Step.outside (h : Step d a b keys j z f out t) (addr : Address) (diff : addr ≠ f.owner) :
    ∀ k, out.pending.ledger.state.current addr k = j.ledger.state.current addr k := by
  intro k
  obtain ⟨_,_,effect⟩ := h.model
  cases effect with
  | failure _ rolled _ => rw [rolled]
  | method _ _ only _ | upgrade _ _ only _ => exact only _ _ (.inl diff)

abbrev Timeline (d : Config) (target : Address) (a b : Version) (keys : Scope) :=
  Execution.Explains (Ready d target a b keys) (Step d a b keys)

theorem Timeline.version (history : Timeline d target a b keys calls j z receipts final last) :
    last.active = (z.active || switches d calls receipts) := by
  induction history with
  | nil => simp [switches]
  | cons _ _ _ step _ ih => rw [ih,step.next,switches,Bool.or_assoc]

def Allowed (target : Address) (keys : Scope) (f : Frame) : Prop :=
  Proof.Account.Direct target f ∧ Layout keys f

theorem Timeline.outside (history : Timeline d target a b keys calls j z receipts final last)
    (ok : ∀ i ∈ calls, Allowed target keys i.frame) (addr : Address) (diff : addr ≠ target) :
    ∀ k, final.ledger.state.current addr k = j.ledger.state.current addr k := by
  intro k
  induction history with
  | nil => rfl
  | @cons i is j z o t receipts final last _ _ _ step _ ih =>
    have loc := (ok i (by simp)).1.1
    have other := step.outside addr (by rwa [loc])
    have enter : (i.enter j).ledger.state.current = j.ledger.state.current := by
      unfold Invocation.enter
      split <;> rfl
    rw [ih (fun b hb => ok b (List.mem_cons_of_mem i hb)),other,enter]

/-- Any prefix has a reachable state in both versions. The new version
    can be selected only by a successful authorized update. -/
structure Audit (d : Config) (target : Address) (a b : Version) (keys : Scope)
    (calls : List Invocation) (j : State) (z : Snapshot) (receipts : List Outcome)
    (final : State) (last : Snapshot) : Prop where
  runs : series calls j = some (receipts,final)
  proof : Timeline d target a b keys calls j z receipts final last
  post : Ready d target a b keys final last
  version : last.active = (z.active || switches d calls receipts)
  source : Reachable a.spec last.book
  destination : Reachable b.spec last.book
  outside : ∀ addr, addr ≠ target → ∀ k,
    final.ledger.state.current addr k = j.ledger.state.current addr k

theorem Ready.audit (r : Ready d target a b keys j z) (h : Migration a b)
    (ok : ∀ i ∈ calls, Allowed target keys i.frame) :
    ∃ receipts final last, Audit d target a b keys calls j z receipts final last := by
  obtain ⟨rs,post,t,ran,history,link⟩ :=
    explainSeries (allowed := Allowed target keys) Ready.enter
      (fun ready loc => ready.step h loc.1 loc.2) r ok
  have reach := link.stored.valid
  unfold active at reach
  have first : Reachable a.spec t.book := by
    split at reach
    · exact h.states.mpr reach
    · exact reach
  exact ⟨rs,post,t,ran,history,link,Timeline.version history,first,h.states.mp first,
    Timeline.outside history ok⟩

end FormalEVM.Token.Fixed.Proxy
