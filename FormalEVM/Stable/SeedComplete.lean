import FormalEVM.Stable.SeedResolve
import FormalEVM.V1.Complete

namespace FormalEVM.Stable.Seed
open World World.Execution
set_option maxRecDepth 14000
set_option maxHeartbeats 190000

/-- Every call selects exactly one of three cases from its initial state and
    static flag. In the mutable branch the gas budget can vary independently
    of the specification of the three external token transfers. -/
inductive WriteSpec (k : Scopes) (z : System) (j : State) (f : Frame) : Prop
  | denied (bad : ¬ Allowed f z.pool)
      (spec : DSL.Examples.Stable.admits "seed" (requestFor f z.pool) []
        {result := .failure .empty} z.pool)
      (exec : run j f = if f.gas < cost j f then some ⟨j,.exception,0,[]⟩
        else some ⟨j,.reverted [],f.gas-cost j f,[]⟩)
  | readonly (ok : Allowed f z.pool) (ro : f.readOnly = true)
      (spec : DSL.Examples.Stable.admits "seed" (requestFor f z.pool) []
        {result := .failure .staticViolation} z.pool)
      (exec : run j f = some ⟨j,.exception,0,[]⟩)
  | execute (ok : Allowed f z.pool) (rw : f.readOnly = false)
      (exec : ∀ gas, (V1.Job.Rollback j {f with gas} ∧
        ¬ (j.depth+1 ≤ 1024 ∧ cost j f + reserve ≤ gas ∧
          ∃ u v w, Children z (prepared j f) u v w)) ∨
        ∃ out, run j {f with gas} = some out ∧ Receipt k z (prepared j {f with gas}) out)

variable {k : Scopes} {z : System} {j : State} {f : Frame}

theorem allGas (h : Linked k j z) (loc : AtPool f) (scope : Tracked k f.sender.val)
    (free : Free j f) (dec : Decodes .seed (Pure.input f))
    (ok : Allowed f z.pool) (rw : f.readOnly = false) :
    (V1.Job.Rollback j f ∧ ¬ (j.depth+1 ≤ 1024 ∧ cost j f + reserve ≤ f.gas ∧
      ∃ u v w, Children z (prepared j f) u v w)) ∨
    ∃ out, run j f = some out ∧ Receipt k z (prepared j f) out := by
  have lead := prepare (h.image loc) free dec (h.rep loc) h.valid.valid loc.fixed ok
  by_cases low : f.gas < cost j f
  · refine .inl ⟨⟨_,_,[],.inl ⟨rfl,rfl⟩,?_⟩,?_⟩
    · rw [run,loc.native]; exact lead.2 low
    · rintro ⟨_,budget,_⟩; omega
  have path := lead.1 (Nat.le_of_not_gt low)
  rcases resolve (p := prepared j f) (h.atSeed f) ⟨loc.owner,loc.target⟩ scope ok rw (prepared_cpu j f) j with
      ⟨⟨e,g,seen,why,stop⟩,short⟩|⟨out,exec,proof⟩
  · refine .inl ⟨⟨e,g,seen,why,run_of_path loc.native path (stop j)⟩,?_⟩
    rintro ⟨depth,budget,children⟩
    apply short
    refine ⟨depth,?_,children⟩
    rw [prepared_gas]; omega
  · exact .inr ⟨out,run_of_path loc.native path exec,proof⟩

private theorem sameChildren (j : State) (f : Frame) (z : System) (gas : Nat) :
    Children z (prepared j {f with gas}) = Children z (prepared j f) := by
  funext u v w
  unfold Children Batch.n
  rw [show (prepared j {f with gas}).env.sender = f.sender from rfl,
      show Pure.input (prepared j {f with gas}).env = Pure.input f from rfl]
  rfl

private theorem sameCost (j : State) (f : Frame) (gas : Nat) :
    cost j {f with gas} = cost j f := by
  unfold cost checkCost
  rw [show (beginBody j {f with gas} .seed).journal = j from rfl,
      show (beginBody j {f with gas} .seed).env.owner = f.owner from rfl]
  rfl

theorem certified (h : Linked k j z) (loc : AtPool f) (scope : Tracked k f.sender.val)
    (free : Free j f) (dec : Decodes .seed (Pure.input f)) : WriteSpec k z j f := by
  by_cases ok : Allowed f z.pool
  · cases rw : f.readOnly with
    | false =>
      refine .execute ok rw (fun gas => ?_)
      have result := allGas (f := {f with gas}) h ⟨loc.owner,loc.target⟩ scope free dec ok rw
      rw [sameChildren,sameCost] at result
      exact result
    | true =>
      have step := readonly loc.native (h.image loc) free dec (h.rep loc) h.valid.valid loc.fixed ok rw
      exact .readonly ok rw step.1 step.2
  · have step := denied loc.native (h.image loc) free dec (h.rep loc) h.valid.valid loc.fixed ok
    exact .denied ok step.1 step.2

end FormalEVM.Stable.Seed
