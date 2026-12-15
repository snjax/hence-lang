import FormalEVM.IR.Auto.ServiceRefusal
import FormalEVM.DSL.Service.Include

/-! A successful receipt can be compared with the whole translated program
    without a caller-supplied method, arguments, or poststate witness for its
    ABI selector. The service consumes replies at this exact call frame. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open DSL.Service World.Execution

def Returned (p : Program) (j : State) (f : World.Frame) (s : DSL.State)
    (o : World.Execution.Outcome) (t : DSL.State) : Prop :=
  let d := snapshot (start j f)
  let key := ServiceRoute.route p (World.Pure.input f)
  ∃ answers words trace,
    p.admits key.1 (frameEnv d) (frameArgs d f.readOnly s key.2) answers
      ⟨.success words,trace⟩ t ∧
    o.exit = .returned (words.flatMap (EVM.write 32))

variable {p : Program} {j : State} {f : World.Frame} {s t : DSL.State}
  {o : World.Execution.Outcome} {m : DSL.Method} {args : List Nat}
  {replies : List DSL.Reply} {n : Nat} {trace : List DSL.Effect}

theorem Returned.inherited (valid : p.valid = true) (base : p.base.contract.valid = true)
    (key : ServiceRoute.route p (World.Pure.input f) = (.named m.name,args))
    (found : p.base.contract.method m.name = some m) (zero : f.value = 0)
    (model : (frameEnv (snapshot (start j f))).admits p.base.contract m.name
      (frameArgs (snapshot (start j f)) f.readOnly s args) replies ⟨.success n,trace⟩ t)
    (bytes : o.exit = .returned (if m.output = .unit then [] else EVM.write 32 n)) :
    Returned p j f s o t := by
  unfold Returned
  rw [key]
  refine ⟨replies.map Answer.abi,if m.output == .unit then [] else [n],trace.map liftEffect,
    (Program.base_iff valid base found zero).mpr ⟨_,model,rfl⟩,?_⟩
  rw [bytes]
  cases m.output <;> simp

end FormalEVM.IR.Auto.ServiceReplay
