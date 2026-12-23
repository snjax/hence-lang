import Hence.World.Fuel
import Hence.World.ExecutionOps

/-! Equality of continuations across a paid prefix. Unlike a proof with a
    successful continuation premise, this also transports interpreter absence
    through the prefix, even when the frame ends in an unsupported subcall. -/
namespace Hence.World.Execution

variable [H : EVM.Hash]

variable {p : Process} {cost need guard : Nat} {b : EVM.Frame} {s : EVM.Storage.State}

theorem eval_advance {state : State} (h : step p = advance p cost guard b state)
    (_pos : 0 < cost) (paid : cost ≤ p.env.gas) (safe : guard ≤ p.env.gas)
    (width : b.stack.length ≤ 1024) (j : State) :
    eval j p = eval j (next p cost b state) := by
  apply eval_next
  rw [h,advance,ite_eq_right (by omega)]
  rfl

private theorem storageAux {code i e cpu state}
    (path : EVM.Storage.Path code i e cpu state cost need b s) (p : Process)
    (initCode : image p = code) (input : Pure.input p.env = i)
    (ctx : context p.journal p.env = e) (fr : p.cpu = cpu)
    (st : project p.journal p.env.owner = state) (enough : need ≤ p.env.gas) (j : State) :
    eval j p = eval j (applyStorage p cost b s) := by
  induction path generalizing p with
  | refl =>
    rw [←fr,←st]
    simp [applyStorage]
  | @cons a b c st₀ t u g guard paid required h bounds _ ih =>
    have act : step p = advance p g guard b (patch p.journal p.env.owner t) := by
      rw [step,initCode,input,ctx,fr,st,h]
    let q := applyStorage p g b t
    have first : step p = .next q := by
      rw [act,advance,ite_eq_right (by omega)]
      rfl
    have tail := ih q initCode input ctx rfl (project_patch _ _ _)
      (by change required ≤ p.env.gas - g; omega)
    simpa only [q,applyStorage_join] using (eval_next first j).trans tail

theorem eval_storage (path : EVM.Storage.Path (image p) (Pure.input p.env)
    (context p.journal p.env) p.cpu (project p.journal p.env.owner) cost need b s)
    (enough : need ≤ p.env.gas) (j : State) :
    eval j p = eval j (applyStorage p cost b s) :=
  storageAux path p rfl rfl rfl rfl rfl enough j

theorem eval_pure (path : EVM.Path (image p) (Pure.input p.env) p.cpu cost b)
    (paid : cost ≤ p.env.gas) (j : State) :
    eval j p = eval j (next p cost b p.journal) := by
  simpa only [applyStorage,patch_project,next] using
    eval_storage (p := p) (EVM.Storage.Path.ofPure path) paid j

end Hence.World.Execution
