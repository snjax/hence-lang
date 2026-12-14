import FormalEVM.IR.ServiceCall
import FormalEVM.World.Send
import FormalEVM.World.Pure

/-! Service-level replay for the checked CALL fragment. A denied request is
    answered with .refused without entering the recipient. A forbidden static
    payment fails before the DSL consumes an answer. -/
namespace FormalEVM.Exchange.Payment
open World World.Execution DSL.Service

def request (to : Address) (n : Nat) : Invocation := .send to.val n

theorem child (p : Process) (to : Address) (n : Nat) :
    let child := Send.child p to n
    IR.ServiceRoute.message (request to n) = some (Pure.input child) ∧
    (request to n).target = child.codeAt.val ∧
    (request to n).static p.env.readOnly = child.readOnly ∧
    child.owner = child.codeAt ∧ child.sender = p.env.owner ∧ child.gas = Send.grant n :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def reply (ex : Exit) : Answer := .send ex.success (Calls.data ex)

def resume (before : DSL.Service.Execution) (to : Address) (n : Nat) (ex : Exit) :=
  let seen := {before with trace := before.trace ++ [Effect.call (request to n) (reply ex)]}
  if ex.success then seen else seen.fail

variable {p : Process} {to : Address} {n dst : Nat} {rest : List Nat} {a : World.Execution.Outcome}

theorem replay (before : DSL.Service.Execution) (to : Address) (n : Nat) (ex : Exit) (ro : Bool)
    (ok : ¬ (ro = true ∧ n ≠ 0)) :
    ({before with pending := reply ex :: before.pending} : DSL.Service.Execution).invoke ro
      (request to n) = some (resume before to n ex) := by
  cases ro
  · rfl
  · have z : n = 0 := by simpa using ok
    subst n; rfl

/-- Match both machines for any actual recipient execution. OOG in the
    caller's suffix is kept explicit by Send.settle. -/
theorem entered (site : Send.Site p to n rest) (guard : Send.Guard (image p) p.cpu.pc dst)
    (valid : ¬ Send.invalid p to n) (yes : ¬ Send.denied p n)
    (ran : run (Send.entry p to n) (Send.child p to n) = some a)
    (j : State) (before : DSL.Service.Execution) :
    eval j p = Send.settle j (Send.finish p to n rest a) rest a.exit.success ∧
    ({before with pending := reply a.exit :: before.pending} : DSL.Service.Execution).invoke
      p.env.readOnly (request to n) = some (resume before to n a.exit) := by
  refine ⟨?_,replay _ _ _ _ _ fun bad => valid (.inr bad)⟩
  rw [site.checked guard,ite_eq_right valid,ite_eq_right yes,ran]
  rfl

theorem declined (site : Send.Site p to n rest) (guard : Send.Guard (image p) p.cpu.pc dst)
    (valid : ¬ Send.invalid p to n) (no : Send.denied p n)
    (j : State) (before : DSL.Service.Execution) :
    eval j p = Send.settle j (Send.declined p to n rest) rest false ∧
    ({before with pending := reply .refused :: before.pending} : DSL.Service.Execution).invoke
      p.env.readOnly (request to n) = some (resume before to n .refused) := by
  refine ⟨?_,replay _ _ _ _ _ fun bad => valid (.inr bad)⟩
  rw [site.checked guard,ite_eq_right valid,ite_eq_left no]

theorem forbidden (site : Send.Site p to n rest) (static : p.env.readOnly = true) (amount : n ≠ 0)
    (j : State) (before : DSL.Service.Execution) :
    eval j p = some ⟨j,.exception,0,p.observations⟩ ∧
    before.invoke p.env.readOnly (request to n) = some (before.fail .staticViolation) := by
  constructor
  · rw [site.execute,ite_eq_left (Or.inr ⟨static,amount⟩)]
  · simp [DSL.Service.Execution.invoke,request,Invocation.amount,static,amount]

end FormalEVM.Exchange.Payment
