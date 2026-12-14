import FormalEVM.Liquidity.ChangeEntry
import FormalEVM.Liquidity.Agreement

namespace FormalEVM.Liquidity.Job
open World World.Execution DSL.Examples.Liquidity
set_option maxRecDepth 6000
set_option maxHeartbeats 320000

def cost (t : Job) (j : State) (f : Frame) (s : DSL.State) := match t with
  | .seed => Seed.cost j f
  | .provide => Change.cost .provide j f
  | .remove => Change.cost .remove j f
  | .trade d buy => Quote.cost j f d buy (s d.input) (s d.output)

def stage (t : Job) (j : State) (f : Frame) (s : DSL.State) := match t with
  | .seed => Seed.prepared j f
  | .provide => Change.prepared .provide j f s
  | .remove => Change.prepared .remove j f s
  | .trade d buy => Quote.priced j f d buy (s d.input) (s d.output)

variable {t : Job} {k : Scopes} {p q : Process} {j : State} {z : System} {f : Frame}
  {a b : Outcome} {s : DSL.State}

theorem prepare (h : Linked k j z) (loc : AtPool f)
    (free : Free j f) (dec : Decodes t.api (Pure.input f)) (ok : t.allowed f z.pool) :
    (t.cost j f z.pool ≤ f.gas → Path (start j f) (t.stage j f z.pool)) ∧
    (f.gas < t.cost j f z.pool → eval j (start j f) = some ⟨j,.exception,0,[]⟩) := by
  cases t with
  | seed => exact Seed.prepare (h.image loc) free dec (h.rep loc) loc.fixed ok
  | provide =>
    exact Change.prepare .provide (h.image loc) free dec (h.rep loc) loc.fixed h.bounds.valid
      h.bounds.shares h.bounds.a h.bounds.b ok
  | remove =>
    exact Change.prepare .remove (h.image loc) free dec (h.rep loc) loc.fixed h.bounds.valid
      h.bounds.shares h.bounds.a h.bounds.b ok
  | trade d buy =>
    exact Quote.price (d := d) (buy := buy) (h.image loc) free dec
      (h.reserves loc d) (h.bounds.reserves d).1 (h.bounds.reserves d).2

theorem stageLinked (h : Linked k j z) : Linked k (t.stage j f z.pool).journal z := by
  cases t
  · exact h.atSeed f
  · exact h.rebase (Change.prepared_ledger .provide j f z.pool)
  · exact h.rebase (Change.prepared_ledger .remove j f z.pool)
  · exact h.atPrice f _ _ _ _

theorem stageCPU (ok : t.allowed f s) :
    (t.stage j f s).cpu = (t.order f s).ready := by
  cases t with
  | seed | provide | remove => rfl
  | trade d buy => exact Quote.priced_cpu (buy := buy) (x := s d.input) (y := s d.output) j d ok

theorem stageGas (t : Job) (j : State) (f : Frame) (s : DSL.State) :
    (t.stage j f s).env.gas = f.gas - t.cost j f s := by
  cases t
  · exact Seed.prepared_gas j f
  · exact Change.prepared_gas .provide j f s
  · exact Change.prepared_gas .remove j f s
  · exact Quote.priced_gas j f _ _ _ _

theorem stageEnv (t : Job) (j : State) (f : Frame) (s : DSL.State) :
    (t.stage j f s).env = {f with gas := (t.stage j f s).env.gas} := by cases t <;> rfl

end FormalEVM.Liquidity.Job
