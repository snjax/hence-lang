import FormalEVM.V1.Request
import FormalEVM.V1.Live
import FormalEVM.V1.Children
import FormalEVM.V1.CommitBridge
import FormalEVM.V1.Unchanged

namespace FormalEVM.V1
open World World.Execution DSL.Examples.V1
set_option maxRecDepth 12000
set_option maxHeartbeats 400000

/-- All five state-changing methods have exactly two settlement sites.
    Direction changes their order, never their respective owners. -/
inductive Job
  | seed
  | trade (d : Direction) (buy : Bool)

namespace Job

def front {α : Type} (t : Job) (a b : α) :=
  match t with
  | .trade .bToA _ => b
  | _ => a

def back {α : Type} (t : Job) (a b : α) := t.front b a

def api : Job → Method
  | .seed => .seed
  | .trade d buy => Quote.trade d buy

def allowed (t : Job) (f : Frame) (s : DSL.State) : Prop := match t with
  | .seed => Seed.Allowed f s
  | .trade d buy => Quote.Allowed f buy (s d.input) (s d.output)

def order (t : Job) (f : Frame) (s : DSL.State) : Order := match t with
  | .seed => .seed
  | .trade d buy => orderFor d buy f s

def plan (t : Job) (f : Frame) (s : DSL.State) := match t with
  | .seed => seedPlan f.sender.val (amount f) (limit f)
  | .trade d buy => exchange d buy f s

def post (t : Job) (f : Frame) (s : DSL.State) := match t with
  | .seed => seeded f.sender.val (amount f) (limit f)
  | .trade d buy => d.update s (dx d buy f s) (dy d buy f s)

def answer (t : Job) (f : Frame) (s : DSL.State) : EVM.Bytes := match t with
  | .seed => []
  | .trade d buy => Commit.reply buy (dx d buy f s) (dy d buy f s)

def cost (t : Job) (j : State) (f : Frame) (s : DSL.State) := match t with
  | .seed => Seed.cost j f
  | .trade d buy => Quote.cost j f d buy (s d.input) (s d.output)

def stage (t : Job) (j : State) (f : Frame) (s : DSL.State) := match t with
  | .seed => Seed.prepared j f
  | .trade d buy => Quote.priced j f d buy (s d.input) (s d.output)

variable {t : Job} {k : Scopes} {p q : Process} {j : State} {z : System} {f : Frame}
  {a b : Outcome} {s : DSL.State}

theorem specification (h : Linked k j z) (loc : AtPool f)
    (ok : t.allowed f z.pool) (rw : f.readOnly = false) :
    ∀ out next, Admits t.api f z.pool replies out next ↔
      out = (t.plan f z.pool).toOutcome ∧ next = t.post f z.pool := by
  intro out next
  cases t with
  | seed => exact Seed.success_iff h.valid.pool ok rw
  | trade d buy =>
    rw [api,Admits,message,trade_args]
    exact Quote.success_iff (d := d) (buy := buy) h.valid loc.fixed ok rw

theorem valid (t : Job) (f : Frame) (s : DSL.State) : (t.order f s).valid := by
  cases t with
  | seed => trivial
  | trade d _ => cases d; exact Or.inl rfl; exact Or.inr rfl

theorem prepare (h : Linked k j z) (loc : AtPool f)
    (free : Free j f) (dec : Decodes t.api (Pure.input f)) (ok : t.allowed f z.pool) :
    (t.cost j f z.pool ≤ f.gas → Path (start j f) (t.stage j f z.pool)) ∧
    (f.gas < t.cost j f z.pool → eval j (start j f) = some ⟨j,.exception,0,[]⟩) := by
  cases t with
  | seed => exact Seed.prepare (h.image loc) free dec (h.rep loc) h.valid.pool loc.fixed ok
  | trade d buy =>
    exact Quote.prepareTrade (d := d) (buy := buy) (h.image loc) free dec
      (h.rep loc) h.valid

theorem stageLinked (h : Linked k j z) : Linked k (t.stage j f z.pool).journal z := by
  cases t
  · exact h.atSeed f
  · exact h.atPrice f _ _ _ _

theorem stageCPU (ok : t.allowed f s) :
    (t.stage j f s).cpu = (t.order f s).ready := by
  cases t with
  | seed => rfl
  | trade d buy => exact Quote.priced_cpu (buy := buy) (x := s d.input) (y := s d.output) j d ok

theorem stageGas (t : Job) (j : State) (f : Frame) (s : DSL.State) :
    (t.stage j f s).env.gas = f.gas - t.cost j f s := by
  cases t
  · exact Seed.prepared_gas j f
  · exact Quote.priced_gas j f _ _ _ _

theorem stageEnv (t : Job) (j : State) (f : Frame) (s : DSL.State) :
    (t.stage j f s).env = {f with gas := (t.stage j f s).env.gas} := by cases t <;> rfl

theorem enabled (h : Linked k p.journal z) (loc : AtPool p.env)
    (scope : Tracked k p.env.sender.val) (ok : t.allowed p.env z.pool) :
    let o := t.order p.env z.pool
    (o.first p).Enabled (t.front k.left k.right) (t.front z.left z.right) p ∧
    (o.second p).Enabled (t.back k.left k.right) (t.back z.left z.right) p := by
  cases t with
  | seed =>
    exact ⟨h.first scope loc.owner rfl rfl rfl (amount_lt p.env),
      h.second scope loc.owner rfl rfl rfl (limit_lt p.env)⟩
  | trade d buy =>
    obtain ⟨sx,sy,_⟩ := sizes p.env d buy z.pool (h.bounds d).2 ok
    cases d
    · exact ⟨h.first scope loc.owner rfl rfl rfl sx,h.second scope loc.owner rfl rfl rfl sy⟩
    · exact ⟨h.second scope loc.owner rfl rfl rfl sx,h.first scope loc.owner rfl rfl rfl sy⟩

end Job
end FormalEVM.V1
