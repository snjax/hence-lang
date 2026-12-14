import FormalEVM.Liquidity.Profile

namespace FormalEVM.Liquidity
open World World.Execution DSL.Examples.Liquidity
set_option maxRecDepth 10000
set_option maxHeartbeats 340000

variable {k : Scopes} {z : System} {j : State} {f : Frame} {m : Method} {t : Job}

theorem Job.runDenied (h : Linked k j z) (loc : AtPool f)
    (free : Free j f) (dec : Decodes t.api (Pure.input f)) (bad : ¬ t.allowed f z.pool) :
    Rejects j f := by
  have bound := h.bounds
  cases t with
  | seed => exact ⟨Seed.cost j f,Seed.rejected loc.native (h.image loc) free dec (h.rep loc) loc.fixed bad⟩
  | provide =>
    exact Change.rejected .provide loc.native (h.image loc) free dec (h.rep loc) loc.fixed
      bound.valid bound.shares bound.a bound.b bad
  | remove =>
    exact Change.rejected .remove loc.native (h.image loc) free dec (h.rep loc) loc.fixed
      bound.valid bound.shares bound.a bound.b bad
  | trade d buy =>
    exact ⟨Quote.cost j f d buy (z.pool d.input) (z.pool d.output) + 5,
      Quote.rejected (d := d) (buy := buy) loc.native (h.image loc) free dec (h.reserves loc d)
        (bound.reserves d).1 (bound.reserves d).2 bad⟩

private theorem forbidden {p : Process} {o : Order} (installed : image p = code) (cpu : p.cpu = o.ready)
    (ro : p.env.readOnly = true) (entry : State) :
    eval entry p = some ⟨entry,.exception,0,p.observations⟩ := by
  have tag : opcode p = 0x5d := by rw [opcode,installed,cpu]; cases o <;> rfl
  exact halt (step_tstore_static tag (show p.cpu.stack = 0::1::o.stack by rw [cpu]; rfl) ro) entry

theorem Job.runStatic (h : Linked k j z) (loc : AtPool f)
    (free : Free j f) (dec : Decodes t.api (Pure.input f)) (ok : t.allowed f z.pool)
    (ro : f.readOnly = true) : run j f = some ⟨j,.exception,0,[]⟩ := by
  have lead := prepare h loc free dec ok
  by_cases low : f.gas < t.cost j f z.pool
  · rw [run,loc.native]; exact lead.2 low
  have start := stageLoc t j z.pool loc
  have frozen : (t.stage j f z.pool).env.readOnly = true := by rw [stageEnv]; exact ro
  have stop := forbidden ((stageLinked h).image start) (stageCPU ok) frozen j
  have clean : (t.stage j f z.pool).observations = [] := by cases t <;> rfl
  rw [clean] at stop
  exact run_of_path loc.native (lead.1 (Nat.le_of_not_gt low)) stop

theorem units (h : Linked k j z) (loc : AtPool f) (free : Free j f)
    (dec : Decodes .transfer (Pure.input f)) : UnitsSpec z.pool j f := by
  have b := h.bounds
  exact ⟨LP.correct loc.native (h.image loc) loc.fixed free dec (h.rep loc) b.valid b.shares,
    LP.transfer_run loc.native (h.image loc) loc.fixed free dec (h.rep loc) b.valid b.shares,
    LP.progress loc.native (h.image loc) loc.fixed free dec (h.rep loc) b.valid b.shares⟩

end FormalEVM.Liquidity
