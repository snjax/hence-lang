import FormalEVM.DSL.BinarySource
import FormalEVM.DSL.Pure

namespace FormalEVM.DSL.Forward

/-- One ABI declaration serves as both the public method and the imported view.
    An optional mathematical assumption is separate from the executable body. -/
structure Spec where
  name : String
  method : String
  target : String
  promise : Option Expr
  deriving Repr, DecidableEq

def parse (raw : List Nat) : Except String Spec := do
  let (name,ts) ← BinarySource.header raw
  let "external" :: "view" :: method :: "(" :: x :: ":" :: "Nat" :: "," ::
      y :: ":" :: "Nat" :: ")" :: "via" :: target :: rest := ts
    | throw "expected external view method(x: Nat, y: Nat) via Target"
  unless [method,x,y,target].all BinarySource.identifier && x != y do
    throw "expected identifiers and distinct parameters"
  match rest with
  | ["}"] => return ⟨name,method,target,none⟩
  | "assume" :: "result" :: "=" :: tokens =>
    let (expr,["}"]) ← BinarySource.formula x y tokens | throw "expected one return expression"
    return ⟨name,method,target,some expr⟩
  | _ => throw "expected assume result = expression or final }"

def Spec.dependency (spec : Spec) : Dependency :=
  if spec.promise.isSome then .assumed spec.target else .abi

def Spec.signature (spec : Spec) : Signature :=
  ⟨spec.method,[.uint,.uint],.uint,.view⟩

def Spec.imported (spec : Spec) (a : Nat) : Interaction :=
  ⟨.addr a,spec.signature,[.arg 0,.arg 1],spec.dependency,.closed⟩

def Spec.forward (spec : Spec) (a : Nat) : Method :=
  ⟨spec.signature,[⟨[],.call (spec.imported a)⟩],.response 0⟩

def Spec.contract (spec : Spec) (a : Nat) : Contract :=
  {name := spec.name,methods := [spec.forward a]}

def Spec.behavior (spec : Spec) (x y : Nat) (reply : Reply) : Prop :=
  match spec.promise,reply with
  | some e,.returned n => e.eval {args := [x,y]} = some n
  | _,_ => True

def Spec.outcome (spec : Spec) (a x y : Nat) (reply : Reply) : Outcome :=
  let event := Effect.call a spec.signature [x,y] spec.dependency .closed reply
  match reply with
  | .returned n => ⟨.success n,[event]⟩
  | _ => ⟨.failure .empty,[event]⟩

def WellFormed : Reply → Prop
  | .returned n => Ty.uint.fits n = true
  | _ => True

variable {s : Spec} {a x y : Nat} {c : Context} {reply : Reply}

set_option maxHeartbeats 800000 in
theorem action (addr : Ty.address.fits a = true) (args : c.args = [x,y])
    (hx : Ty.uint.fits x = true) (hy : Ty.uint.fits y = true) (hr : WellFormed reply) :
    (s.forward a).execute c [reply] = some ⟨s.outcome a x y reply,[]⟩ := by
  cases reply <;>
    simp [WellFormed] at hr <;>
    simp [Spec.forward,Spec.signature,Spec.imported,Spec.outcome,Method.execute,
      Signature.accepts,Frame.step,enabled,Frame.apply,Frame.interact,Frame.fail,wireArgs,
      Method.outputValue,Frame.close,Expr.output,Expr.eval,args,addr,hx,hy,hr,underfunded]

theorem admits (valid : (s.contract a).valid = true) (addr : Ty.address.fits a = true)
    (caller : Ty.address.fits c.sender = true) (args : c.args = [x,y])
    (hx : Ty.uint.fits x = true) (hy : Ty.uint.fits y = true) (hr : WellFormed reply)
    (out : Outcome) (state : State) :
    (s.contract a).admits s.method c [reply] out state ↔
      out = s.outcome a x y reply ∧ state = c.read := by
  have found : (s.contract a).method s.method = some (s.forward a) := by
    simp [Contract.method,Spec.contract,Spec.forward,Spec.signature]
  have inv (st) := Contract.stateless_invariant (contract := s.contract a) rfl rfl st
  simp [Contract.admits,valid,caller,found,action addr args hx hy hr,inv]
  cases reply <;> simp [Plan.realizes,Spec.outcome,Equations.nil_iff,inv,eq_comm]

end FormalEVM.DSL.Forward
