import FormalEVM.World.CodeDirect
import FormalEVM.World.GateTree
import FormalEVM.World.WriteRoute

/-! Strict ancestry is on the dynamic stack, never on a transaction-wide
    sequence of selectors. A reached prefix includes earlier returned calls.
    The owner of persistent and transient storage determines the domain. -/
namespace FormalEVM.World.Execution.Coverage
open Calls
variable {j k : State} {f g : Frame} {p root : Process} {pool : Address}
  {table : List (Address × Bytes)}

/-- A call into an active storage domain. Includes static and delegated
    execution and callbacks on a path that may later revert. -/
def Reenters (j : State) (f : Frame) (k : State) (g : Frame) : Prop :=
  ∃ p t, Reached (start j f) p ∧ step p = .enter t ∧
    Descendant t.entry t.child k g ∧ g.owner = f.owner

/-- No entry at all into the suspended domain. Stronger than refusing
    attempts or allowing observations of an already published state. -/
def Excludes (pool : Address) (j : State) (f : Frame) : Prop :=
  ∀ ⦃k g⦄, Descendant j f k g → g.owner ≠ pool

theorem Reached.owner (path : Reached root p) : p.env.owner = root.env.owner := by
  induction path with
  | start => rfl
  | next _ move ih => exact (Gate.localStep move).owner.trans ih
  | @returned _ t _ _ move _ ih =>
    exact (entered (entered_step move)).owner.trans ih

/-- Each direct edge must target an image from the checked set. Delegation
    keeps the previous owner, so a disjoint code set suffices by induction. -/
theorem Direct.excludes (cert : closed table = true) (installed : Installed table j)
    (apart : pool ∉ table.map Prod.fst) (member : f.codeAt ∈ table.map Prod.fst)
    (away : f.owner ≠ pool) : Excludes pool j f := by
  have targets := (Bool.and_eq_true_iff.mp cert).2
  have check : ∀ x ∈ table.map Prod.fst, Direct.checks (table.map Prod.fst) (j.ledger.code x) = true := by
    intro x h
    obtain ⟨⟨a,c⟩,m,rfl⟩ := List.mem_map.mp h
    rw [installed _ m]
    exact List.all_eq_true.mp targets _ m
  intro k g node
  suffices g.codeAt ∈ table.map Prod.fst ∧ g.owner ≠ pool from this.2
  induction node with
  | root => exact ⟨member,away⟩
  | @enter k g p t before reached move ih =>
    have mem := Direct.target (keys:=table.map Prod.fst)
      (by rw [before.images]; exact check _ ih.1) reached move
    refine ⟨mem,fun here => apart ?_⟩
    have stay : p.env.owner ≠ pool := reached.owner.symm ▸ ih.2
    exact (Gate.route (entered (entered_step move)).dispatch stay here) ▸ mem

/-- Lift exclusion from one segment to arbitrary gas, exceptions and
    resumed prefixes. The proof does not assume success of the parent. -/
theorem noReentry (closed : ∀ ⦃p t⦄, Reached (start j f) p → step p = .enter t →
    Excludes f.owner t.entry t.child) : ¬Reenters j f k g := by
  rintro ⟨p,t,atCall,move,nested,back⟩
  exact closed atCall move nested back

/-- The caller may interact arbitrarily many times. Delegation by
    the root would hand the caller's storage to foreign code. -/
def Direct.isolated (pool : Address) (client : Bytes) (peers : List (Address × Bytes)) :=
  !peers.any (fun e => e.1 == pool) && closed peers &&
    scan (fun op => op != 0xf4) 0 client && checks (peers.map Prod.fst) client

theorem Direct.isolated.sound {client : Bytes}
    (ok : isolated f.owner client table = true) (imageAt : j.ledger.code f.codeAt = client)
    (installed : Installed table j) : ¬Reenters j f k g := by
  simp only [isolated,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨apart,cert⟩,plain⟩,targets⟩ := ok
  have disjoint : f.owner ∉ table.map Prod.fst := by
    intro h
    obtain ⟨x,mem,eq⟩ := List.mem_map.mp h
    have yes := List.any_eq_true.mpr (show ∃ a ∈ table, (a.fst == f.owner) = true from
      ⟨x,mem,beq_iff_eq.mpr eq⟩)
    simp [apart] at yes
  apply noReentry
  intro p t reached move
  have member := Direct.target (keys := table.map Prod.fst) (by rw [imageAt]; exact targets) reached move
  refine Direct.excludes cert ?_ disjoint member ?_
  · intro x mem
    rw [child_code move,reached.images]
    exact installed _ mem
  · have safe : (image p)[p.cpu.pc]?.getD 0 ≠ (0xf4 : UInt8) := by
      have pc := current (reached.covered plain imageAt) rfl
      rw [reached.same]
      change (j.ledger.code f.codeAt)[p.cpu.pc]?.getD 0 ≠ _
      rw [imageAt]
      intro eq
      rw [eq] at pc
      contradiction
    intro same
    exact disjoint ((WriteSet.route move safe reached.owner same) ▸ member)

end FormalEVM.World.Execution.Coverage

namespace FormalEVM.World.Execution.Coverage
open Calls
variable {pool : Address} {j : State} {f : Frame} {a : Outcome} {p : Process}
  {table : List (Address × Bytes)} {base : Ledger Accounts}

/-- Address-independent certificate attached to a closed publication package. -/
def Direct.graph (client : Bytes) (peers : List (Address × Bytes)) :=
  closed peers && scan (fun op => op != 0xf4) 0 client && checks (peers.map Prod.fst) client

theorem Direct.graph.sound {client : Bytes} (ok : graph client table = true)
    (imageAt : j.ledger.code f.codeAt = client) (installed : Installed table j)
    (apart : f.owner ∉ table.map Prod.fst) : ¬Reenters j f k g := by
  refine isolated.sound (client:=client) ?_ imageAt installed
  have disjoint : table.any (fun e => e.1 == f.owner) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨x,mem,eq⟩ := List.any_eq_true.mp yes
    exact apart (List.mem_map.mpr ⟨x,mem,beq_iff_eq.mp eq⟩)
  simpa [isolated,graph,disjoint] using ok

/-- The closure check also yields a frame rule on the whole foreign
    computation. Every return is resumed in the real, possibly changed
    foreign ledger. Only the suspended account is protected. -/
private theorem foreignTreeIntact (tree : Watched Executed j p a)
    (closed : Direct.closed table = true) (apart : pool ∉ table.map Prod.fst)
    (installed : Direct.Installed table j)
    (saved : Gate.Intact pool base j.ledger) (now : Gate.Intact pool base p.journal.ledger)
    (away : f.owner ≠ pool) (mem : f.codeAt ∈ table.map Prod.fst)
    (atPC : Reached (start j f) p) : Gate.Intact pool base a.pending.ledger := by
  induction tree generalizing f with
  | next move _ ih =>
    have next := Gate.localStep move
    refine ih installed saved (now.trans (next.foreign _ ?_)) away mem (.next atPC move)
    rw [atPC.owner]
    exact Ne.symm away
  | halt stop =>
    simp only [close]
    split <;> assumption
  | @enter j p t a b move ran _ child _ ih ih' =>
    have call := entered (entered_step move)
    have out : p.env.owner ≠ pool := atPC.owner.symm ▸ away
    have childMem : t.child.codeAt ∈ table.map Prod.fst := by
      refine Direct.target ?_ atPC move
      obtain ⟨⟨x,c⟩,h,eq⟩ := List.mem_map.mp mem
      change x = f.codeAt at eq
      subst x
      rw [installed _ h]
      exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp closed).2 _ h
    have childAway : t.child.owner ≠ pool := fun eq =>
      apart ((Gate.route call.dispatch out eq) ▸ childMem)
    have childCode : Direct.Installed table t.entry := by
      intro x member
      rw [child_code move,atPC.images]
      exact installed _ member
    have startOK := Gate.entry_intact call now out childAway
    have last := ih childCode startOK startOK childAway childMem .start
    obtain ⟨_,result⟩ := Direct.total (f:=t.child) closed childCode childMem
    have paused : Gate.Intact pool base t.suspended.journal.ledger := by rw [call.touch]; exact now
    refine ih' installed saved ?_ away mem (.returned atPC move (a:=b) ?_)
    · change Gate.Intact pool base (b.finish t.suspended.journal).ledger
      unfold Attempt.finish
      split <;> assumption
    · rwa [ran.eq_of_run result]

theorem Direct.intact (closed : Direct.closed table = true) (apart : pool ∉ table.map Prod.fst)
    (installed : Direct.Installed table j) (away : f.owner ≠ pool)
    (mem : f.codeAt ∈ table.map Prod.fst) (ran : run j f = some a) :
    Gate.Intact pool j.ledger a.pending.ledger := by
  have tree := (watchRun (protect:=Executed) (fun _ h => h) rfl ran).2.1
  exact foreignTreeIntact tree closed apart installed (.refl ..) (.refl ..) away mem .start

end FormalEVM.World.Execution.Coverage
