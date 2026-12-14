import FormalEVM.DSL.Source.Blocks
import FormalEVM.DSL.Forward

/-! One signature declares both the client entry and the external view.
The wire link supplies the address separately. Claims about successful
returns are kept separate from the checks performed on chain. -/
namespace FormalEVM.DSL.StaticForward

inductive Mode where
  | abi
  | assumed (value : Expr)
  | certified
  deriving DecidableEq, Repr

structure Spec where
  name : String
  method : String
  arity : Nat
  target : String
  mode : Mode
  deriving DecidableEq, Repr

def parse (raw : List Nat) : Except String Spec := do
  let (name,ts) ← BinarySource.header raw
  let "external" :: "view" :: method :: ts := ts | throw "expected external view method(...)"
  let (ps,"via" :: target :: ts) ← Source.arguments (Source.parameter {}) ts
    | throw "expected via ContractName"
  unless [method,target].all BinarySource.identifier do throw "expected method and contract names"
  unless ps.length ≤ 7 && ps.all (·.kind == .nat) do throw "expected up to seven Nat parameters"
  let env ← Source.parameters {} [] ps false
  let mode ← match ts with
    | ["}"] => pure Mode.abi
    | ["certified","}"] => pure Mode.certified
    | "assume" :: "result" :: "=" :: ts => do
      let (v,["}"]) ← Source.value {} env ts | throw "expected one expression"
      pure (Mode.assumed (← v.nat))
    | _ => throw "expected }, certified, or assume result = expression"
  return ⟨name,method,ps.length,target,mode⟩

def Spec.dep (s : Spec) : Dependency :=
  match s.mode with
  | .abi => .abi
  | .assumed _ => .assumed s.target
  | .certified => .certified s.target

def Spec.signature (s : Spec) : Signature :=
  ⟨s.method,List.replicate s.arity .uint,.uint,.view⟩

def refs : Nat → Nat → List Expr
  | 0, _ => []
  | n+1, off => .arg off :: refs n (off+1)

def Spec.imported (s : Spec) (a : Nat) : Interaction :=
  ⟨.addr a,s.signature,refs s.arity 0,s.dep,.closed⟩

def Spec.forward (s : Spec) (a : Nat) : Method :=
  ⟨s.signature,[⟨[],.call (s.imported a)⟩],.response 0⟩

def Spec.contract (s : Spec) (a : Nat) : Contract :=
  {name := s.name, methods := [s.forward a]}

def replyResult : Reply → Result
  | .returned n => .success n
  | _ => .failure .empty

def Spec.outcome (s : Spec) (a : Nat) (xs : List Nat) (r : Reply) : Outcome :=
  ⟨replyResult r,[.call a s.signature xs s.dep .closed r]⟩

def Args (xs : List Nat) (n : Nat) : Prop :=
  xs.length = n ∧ ∀ x ∈ xs, Ty.uint.fits x = true

variable {s : Spec} {a : Nat} {c : Context} {r : Reply} {xs : List Nat}

private theorem argsWire (n atIndex : Nat) (len : (c.args.drop atIndex).length = n)
    (fits : ∀ x ∈ c.args, Ty.uint.fits x = true) :
    wireArgs c (List.replicate n .uint) (refs n atIndex) = some (c.args.drop atIndex) := by
  induction n generalizing atIndex with
  | zero =>
    simp only [List.length_eq_zero_iff] at len
    rw [len]
    rfl
  | succ n ih =>
    have live : atIndex < c.args.length := by rw [List.length_drop] at len; omega
    have tail := ih (atIndex+1) (by rw [List.length_drop] at *; omega)
    have ok := fits _ (List.getElem_mem live)
    conv => rhs; rw [List.drop_eq_getElem_cons live]
    simp [List.replicate_succ,refs,wireArgs,Expr.output,Expr.eval,List.getElem?_eq_getElem live,ok,tail]

theorem wire (args : Args c.args s.arity) :
    wireArgs c s.signature.inputs (refs s.arity 0) = some c.args := by
  simpa only [Spec.signature,List.drop_zero] using argsWire (c := c) s.arity 0 (by simpa using args.1) args.2

theorem accepts (args : Args xs s.arity) : s.signature.accepts xs = true := by
  have zip (ys : List Nat) (fits : ∀ x ∈ ys, Ty.uint.fits x = true) :
      ((List.replicate ys.length Ty.uint).zip ys).all (fun (t,n) => t.fits n) = true := by
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      have next := ih (fun y h => fits y (List.mem_cons_of_mem _ h))
      simp only [List.length_cons,List.replicate_succ,List.zip_cons_cons,List.all_cons,
        fits x List.mem_cons_self,next,Bool.true_and]
  simp only [Signature.accepts,Spec.signature,← args.1,List.length_replicate,beq_self_eq_true,
    Bool.true_and]
  exact zip xs args.2

theorem action (addr : Ty.address.fits a = true) (args : Args c.args s.arity)
    (hr : Forward.WellFormed r) :
    (s.forward a).execute c [r] = some ⟨s.outcome a c.args r,[]⟩ := by
  have ok := accepts (s := s) args
  have packed := wire (c := {c with responses := []}) (s := s) args
  cases r <;> simp [Forward.WellFormed] at hr <;>
    simp [Spec.forward,Spec.imported,Spec.outcome,replyResult,Method.execute,
      Frame.step,enabled,Frame.apply,Frame.interact,Frame.fail,ok,packed,
      Method.outputValue,Frame.close,Expr.output,Expr.eval,addr,underfunded] <;>
    simp [Spec.signature,hr]

theorem admits (valid : (s.contract a).valid = true) (addr : Ty.address.fits a = true)
    (caller : Ty.address.fits c.sender = true) (args : Args c.args s.arity)
    (hr : Forward.WellFormed r) (out : Outcome) (state : State) :
    (s.contract a).admits s.method c [r] out state ↔
      out = s.outcome a c.args r ∧ state = c.read := by
  have found : (s.contract a).method s.method = some (s.forward a) := by
    simp [Contract.method,Spec.contract,Spec.forward,Spec.signature]
  have inv (st) := Contract.stateless_invariant (contract := s.contract a) rfl rfl st
  simp [Contract.admits,valid,caller,found,action addr args hr,inv]
  cases r <;> simp [Plan.realizes,Spec.outcome,replyResult,Equations.nil_iff,inv,eq_comm]

end FormalEVM.DSL.StaticForward
