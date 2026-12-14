import FormalEVM.Liquidity.Receipt
import FormalEVM.Liquidity.Stage

namespace FormalEVM.Liquidity.Job
open World World.Execution DSL.Examples.Liquidity
set_option maxRecDepth 12000
set_option maxHeartbeats 370000

variable {k : Scopes} {t : Job} {p : Process} {z : System} {f : Frame}
  {j : State} {s : DSL.State}

theorem resolve (h : Linked k p.journal z) (loc : AtPool p.env)
    (scope : Tracked k p.env.sender.val) (ok : t.allowed p.env z.pool)
    (cpu : p.cpu = (t.order p.env z.pool).ready) (entry : State) :
    Abort p ∨ ∃ r, eval entry p = some r ∧ t.success k z p r := by
  obtain ⟨ca,cb⟩ := enabled h loc scope ok
  rcases Order.settlement (valid t _ _) (h.image loc) cpu ca cb with fail | ⟨a,b,yes,path⟩
  · exact .inl fail
  rcases afterCalls h loc ok yes rfl entry with ⟨_,stop⟩ | ⟨r,exec,success⟩
  · exact .inl (stop.prev path)
  · exact .inr ⟨r,path _ _ exec,success⟩

theorem sameOrder (t : Job) (f : Frame) (s : DSL.State) (gas : Nat) :
    t.order {f with gas} s = t.order f s := by cases t <;> rfl

theorem samePlan (t : Job) (f : Frame) (s : DSL.State) (gas : Nat) :
    t.plan {f with gas} s = t.plan f s := by cases t <;> rfl

theorem sameAllowed (t : Job) (f : Frame) (s : DSL.State) (gas : Nat) :
    t.allowed {f with gas} s = t.allowed f s := by cases t <;> rfl

theorem live (h : Linked k p.journal z) (loc : AtPool p.env)
    (scope : Tracked k p.env.sender.val) (ok : t.allowed p.env z.pool)
    (cpu : p.cpu = (t.order p.env z.pool).ready)
    (rw : p.env.readOnly = false) (room : p.journal.depth + 1 ≤ 1024)
    (allowed : Funded z.left z.right (t.plan p.env z.pool).trace) :
    ∀ gas, Order.reserve + Commit.reserve ≤ gas → ∀ entry,
      ∃ r, eval entry (refill p gas) = some r ∧ t.success k z (refill p gas) r := by
  obtain ⟨ca,cb⟩ := enabled h loc scope ok
  obtain ⟨_,_,ha,hb⟩ := available h loc (agrees h.bounds loc.fixed ok) allowed
  obtain ⟨need,cost,fixed,limit,small,budget⟩ := Order.liveBound (valid t _ _) (h.image loc) cpu
    ca cb loc.fixed rw room ha hb
  intro gas funds entry
  obtain ⟨a,b,yes,path,left,_⟩ := budget gas (by omega)
  have yes' : t.paid k z (refill p gas) a b := by
    rw [paid,refill]; dsimp only; rw [sameOrder]; exact yes
  have ok' : t.allowed (refill p gas).env z.pool := (sameAllowed t p.env z.pool gas).symm ▸ ok
  have eq : (t.order p.env z.pool).finish (refill p gas) a b = t.finish z (refill p gas) a b := by
    rw [finish,refill]; dsimp only; rw [sameOrder]; rfl
  rcases afterCalls (p := refill p gas) h ⟨loc.owner,loc.target⟩ ok' yes' eq entry with ⟨low,_⟩|⟨r,exec,done⟩
  · rw [left] at low
    omega
  · exact ⟨r,path _ _ exec,done⟩

theorem stageOrder (t : Job) (j : State) (f : Frame) (s : DSL.State) :
    t.order (t.stage j f s).env s = t.order f s := by rw [stageEnv,sameOrder]

theorem stageLoc (t : Job) (j : State) (s : DSL.State) (loc : AtPool f) :
    AtPool (t.stage j f s).env := by rw [stageEnv]; exact ⟨loc.owner,loc.target⟩

theorem stageAllowed (j : State) (ok : t.allowed f s) :
    t.allowed (t.stage j f s).env s := by rw [stageEnv,sameAllowed]; exact ok

theorem stageScope (t : Job) (j : State) (s : DSL.State) (scope : Tracked k f.sender.val) :
    Tracked k (t.stage j f s).env.sender.val := by rw [stageEnv]; exact scope

theorem stageReady (j : State) (ok : t.allowed f s) :
    (t.stage j f s).cpu = (t.order (t.stage j f s).env s).ready := by
  rw [stageOrder]; exact stageCPU ok

def Success (t : Job) (k : Scopes) (z : System) (j : State) (f : Frame) :=
  ∃ r, run j f = some r ∧ t.success k z (t.stage j f z.pool) r

def Rollback (j : State) (f : Frame) :=
  ∃ e left seen, ((e = Exit.exception ∧ left = 0) ∨ e = .reverted []) ∧
    run j f = some ⟨j,e,left,seen⟩

theorem allGas (h : Linked k j z) (loc : AtPool f) (scope : Tracked k f.sender.val)
    (free : Free j f) (dec : Decodes t.api (Pure.input f)) (ok : t.allowed f z.pool) :
    Rollback j f ∨ t.Success k z j f := by
  have lead := prepare h loc free dec ok
  by_cases low : f.gas < t.cost j f z.pool
  · refine .inl ⟨_,_,[],.inl ⟨rfl,rfl⟩,?_⟩
    rw [run,loc.native]; exact lead.2 low
  have path := lead.1 (Nat.le_of_not_gt low)
  rcases resolve (stageLinked h) (stageLoc t j _ loc) (stageScope t j _ scope)
    (stageAllowed j ok) (stageReady j ok) j with ⟨e,g,seen,why,stop⟩|⟨r,exec,done⟩
  · exact .inl ⟨e,g,seen,why,run_of_path loc.native path (stop j)⟩
  · exact .inr ⟨r,run_of_path loc.native path exec,done⟩

theorem stageRefill (t : Job) (j : State) (f : Frame) (s : DSL.State) (gas : Nat) :
    t.stage j {f with gas} s = refill (t.stage j f s) (gas - t.cost j f s) := by
  have same : t.cost j {f with gas} s = t.cost j f s := by cases t <;> rfl
  have step := stageGas t j {f with gas} s
  rw [same] at step
  change _ = gas - t.cost j f s at step
  rw [←step]
  cases t <;> rfl

/-- Adequate balances and allowances for both incoming payments suffice for
    progress of the entire runtime, including both gas caps and the commit. -/
theorem sufficient (h : Linked k j z) (loc : AtPool f) (scope : Tracked k f.sender.val)
    (free : Free j f) (dec : Decodes t.api (Pure.input f)) (ok : t.allowed f z.pool)
    (rw : f.readOnly = false) (room : j.depth + 1 ≤ 1024)
    (allowed : Funded z.left z.right (t.plan f z.pool).trace) :
    ∀ gas, t.cost j f z.pool + (Order.reserve + Commit.reserve) ≤ gas → t.Success k z j {f with gas} := by
  have funds : Funded z.left z.right (t.plan (t.stage j f z.pool).env z.pool).trace := by
    rw [stageEnv,samePlan]; exact allowed
  have mutable : (t.stage j f z.pool).env.readOnly = false := by rw [stageEnv]; exact rw
  have depth : (t.stage j f z.pool).journal.depth + 1 ≤ 1024 := by cases t <;> exact room
  have proof := live (stageLinked h) (stageLoc t j _ loc) (stageScope t j _ scope)
    (stageAllowed j ok) (stageReady j ok) mutable depth funds
  intro gas enough
  have accept : t.allowed {f with gas} z.pool := by rw [sameAllowed]; exact ok
  have lead := prepare (f := {f with gas}) h ⟨loc.owner,loc.target⟩ free dec accept
  have enough' : t.cost j {f with gas} z.pool ≤ gas := by
    have same : t.cost j {f with gas} z.pool = t.cost j f z.pool := by cases t <;> rfl
    rw [same]; omega
  have exec := proof (gas - t.cost j f z.pool) (by omega) j
  rw [←stageRefill] at exec
  obtain ⟨r,run,done⟩ := exec
  exact ⟨r,run_of_path loc.native (lead.1 enough') run,done⟩

end FormalEVM.Liquidity.Job
