import FormalEVM.World.GateTree
import FormalEVM.World.GateStatic
import FormalEVM.World.TransferCall

/-! Connect the gate to balanceOf, transfer, and transferFrom. These
    theorems assume no token implementation, ABI response or success. -/
namespace FormalEVM.World.Execution.Gate
open Calls

/-- The lock, storage and balance survive a zero-value interaction.
    Only new observations are constrained, so periods before the lock
    and after its release may have other callback policies. -/
structure Interval (p q : Process) : Prop where
  owner : q.env.owner = p.env.owner
  intact : Intact p.env.owner p.journal.ledger q.journal.ledger
  history : ∃ added, q.observations = p.observations ++ added ∧
    ∀ o ∈ added, Blocked p.env.owner o

variable {p q r : Process} {token : Address} {a : Outcome} {d : Nat}
  {request : Transfer.Request} {rest : List Nat} {entry : State}

theorem Interval.trans (x : Interval p q) (y : Interval q r) : Interval p r := by
  refine ⟨y.owner.trans x.owner,x.intact.trans (x.owner ▸ y.intact),?_⟩
  obtain ⟨left,h₁,valid₁⟩ := x.history
  obtain ⟨right,h₂,valid₂⟩ := y.history
  rw [x.owner] at valid₂
  exact ⟨left ++ right,by rw [h₂,h₁,List.append_assoc],
    fun o h => (List.mem_append.mp h).elim (valid₁ o) (valid₂ o)⟩

theorem Interval.held (x : Interval p q) (busy : locked p.journal p.env.owner) :
    locked q.journal q.env.owner := by
  rw [locked,x.owner,x.intact.transient]
  exact busy

theorem Interval.installed (x : Interval p q)
    (gate : Installed (p.journal.ledger.code p.env.owner) d) :
    Installed (q.journal.ledger.code q.env.owner) d := by
  rw [x.owner,x.intact.code]
  exact gate

private theorem driveHistory {fuel : Nat} (h : drive entry fuel q = some a) :
    ∃ tail, a.observed = q.observations ++ tail := by
  induction fuel generalizing q with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at h
    cases act : step q <;> rw [act] at h
    case unsupported => contradiction
    case next v =>
      obtain ⟨tail,last⟩ := ih h
      exact ⟨tail,by rw [last,historyNext act]⟩
    case halt e left =>
      cases h
      exact ⟨[],(List.append_nil _).symm⟩
    case enter t =>
      dsimp only at h
      split at h
      · contradiction
      cases child : drive t.entry n (start t.entry t.child) with
      | none => rw [child] at h; contradiction
      | some b =>
        rw [child] at h
        change drive entry n (resume t b) = some a at h
        obtain ⟨tail,last⟩ := ih h
        rw [last]
        simp only [resume,finishCall,historyEnter act,List.append_assoc]
        exact ⟨_,rfl⟩

/-- The exact period of care survives in the final observation trace, even
    if the caller later rolls back or makes more calls after release. -/
theorem Interval.trace (x : Interval p q) (tail : eval entry q = some a) :
    ∃ added later, a.observed = p.observations ++ added ++ later ∧
      ∀ o ∈ added, Blocked p.env.owner o := by
  obtain ⟨added,eq,valid⟩ := x.history
  obtain ⟨later,full⟩ := driveHistory tail
  exact ⟨added,later,by rw [full,eq],valid⟩

theorem balanceSnapshot (ran : run (Balance.entry p token) (Balance.child p token) = some a) :
    Watched (Snapshot p.journal.ledger) (Balance.entry p token)
      (start (Balance.entry p token) (Balance.child p token)) a ∧
    Snapshot p.journal.ledger (Balance.entry p token) (Balance.child p token) a := by
  exact (staticRun ran rfl).symm

theorem balance (gate : Installed (p.journal.ledger.code p.env.owner) d)
    (busy : locked p.journal p.env.owner)
    (ran : run (Balance.entry p token) (Balance.child p token) = some a) (rest : List Nat) :
    Covered p.env.owner (Balance.entry p token) (Balance.child p token) a ∧
    Interval p (Balance.finish p token rest a) := by
  have tree := covered (pool := p.env.owner) (d := d) (j := Balance.entry p token)
    gate busy (fun h => h) ran
  exact ⟨tree,rfl,by rw [Balance.ledger ran]; exact .refl ..,_,rfl,tree.observations .staticCall⟩

theorem transfer (gate : Installed (p.journal.ledger.code p.env.owner) d)
    (busy : locked p.journal p.env.owner)
    (ran : run (Transfer.entry p token) (Transfer.child p token request) = some a)
    (rest : List Nat) :
    Covered p.env.owner (Transfer.entry p token) (Transfer.child p token request) a ∧
    Interval p (Transfer.finish p token request rest a) := by
  have tree := covered (pool := p.env.owner) (d := d) (j := Transfer.entry p token)
    gate busy (fun h => h) ran
  have intact : Intact p.env.owner p.journal.ledger (a.finish (p.journal.touch token)).ledger :=
    tree.root.finish (Intact.refl ..)
  exact ⟨tree,rfl,intact,_,rfl,tree.observations (.call 0)⟩

/-- Exhaustive cut at GAS for both ERC-20 calls. A pre-entry failure
    contributes no observations. An unsupported subtree does not produce
    an execution receipt, so it cannot instantiate this relation. -/
inductive Boundary (p : Process) (token : Address) (child : Frame)
    (declined : Process) (finish : Outcome → Process) (entry : State)
    (out : Outcome) : Prop
  | low (short : p.env.gas < Balance.fee p token)
      (fail : out = ⟨entry,.exception,0,p.observations⟩)
  | deep (paid : Balance.fee p token ≤ p.env.gas) (depth : 1024 < p.journal.depth + 1)
      (unchanged : Interval p declined) (noneSeen : declined.observations = p.observations)
      (tail : eval entry declined = some out)
  | entered (paid : Balance.fee p token ≤ p.env.gas) (depth : p.journal.depth + 1 ≤ 1024)
      (a : Outcome) (ran : run (Balance.entry p token) child = some a)
      (tree : Covered p.env.owner (Balance.entry p token) child a)
      (protectedCall : Interval p (finish a)) (tail : eval entry (finish a) = some out)

private theorem casesAt {child : Frame} {declined : Process} {finish : Outcome → Process}
    (exec : eval entry p = if p.env.gas < Balance.fee p token then
        some ⟨entry,.exception,0,p.observations⟩
      else if p.journal.depth + 1 > 1024 then eval entry declined
      else (run (Balance.entry p token) child).bind (fun b => eval entry (finish b)))
    (noneSeen : declined.observations = p.observations)
    (owner : declined.env.owner = p.env.owner) (same : declined.journal.ledger = p.journal.ledger)
    (ok : ∀ {b}, run (Balance.entry p token) child = some b →
      Covered p.env.owner (Balance.entry p token) child b ∧ Interval p (finish b))
    (h : eval entry p = some a) :
    Boundary p token child declined finish entry a := by
  rw [exec] at h
  split at h
  · exact .low (by assumption) (Option.some.inj h.symm)
  next paid =>
    have gas := Nat.le_of_not_lt paid
    split at h
    · refine .deep gas (by assumption) ⟨owner,?_,[],?_,by simp⟩ noneSeen h
      · rw [same]; exact .refl ..
      · rw [List.append_nil,noneSeen]
    next depth =>
      cases ran : run (Balance.entry p token) child with
      | none => rw [ran] at h; contradiction
      | some b =>
        rw [ran] at h
        exact .entered gas (Nat.le_of_not_lt depth) b ran (ok ran).1 (ok ran).2 h

theorem balanceBoundary (site : Balance.Site p token rest)
    (gate : Installed (p.journal.ledger.code p.env.owner) d) (busy : locked p.journal p.env.owner)
    (h : eval entry p = some a) :
    Boundary p token (Balance.child p token) (Balance.declined p token rest)
      (Balance.finish p token rest) entry a :=
  casesAt (site.execute entry) rfl rfl rfl (fun ran => balance gate busy ran rest) h

theorem transferBoundary (site : Transfer.Site p token request rest)
    (gate : Installed (p.journal.ledger.code p.env.owner) d) (busy : locked p.journal p.env.owner)
    (h : eval entry p = some a) :
    Boundary p token (Transfer.child p token request) (Transfer.declined p token request rest)
      (Transfer.finish p token request rest) entry a :=
  casesAt (site.execute entry) rfl rfl rfl (fun ran => transfer gate busy ran rest) h

end FormalEVM.World.Execution.Gate
