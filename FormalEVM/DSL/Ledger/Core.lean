import FormalEVM.DSL.Ledger.Term
import FormalEVM.DSL.Ledger.Portion
import FormalEVM.DSL.Source
import FormalEVM.DSL.Ledger.Policy

/- Recognize ordinary typed method bodies independently of their names, order,
   and external selectors. Each exposed action may be omitted or aliased. -/
namespace FormalEVM.DSL.Ledger

inductive Op
  | split (portion : Portion)
  | formula (pair : Bool) (term : Term)
  | total | balance | allowance | send | approve | spend | word (n : Nat)
  deriving Repr, DecidableEq

structure Entry where
  name : String
  op : Op
  conditions : List Condition := []
  deriving Repr, DecidableEq

def Op.prototype : Op → Method
  | .split f => f.method
  | .formula pair term => LP.read "" (inputs pair) term.expr
  | .total => LP.read "totalSupply" [] (.scalar "shares")
  | .balance => LP.read "balanceOf" [.address] (.field "units" (.arg 0))
  | .allowance => LP.read "allowance" [.address,.address] (.relation "limit" (.arg 0) (.arg 1))
  | .send => LP.transferMethod
  | .approve => LP.approveMethod
  | .spend => LP.transferFromMethod
  | .word n => LP.read "" [] (.lit n)

def Entry.base (m : Entry) := {m.op.prototype with name := m.name}

def Entry.method (m : Entry) := Condition.attach m.conditions m.base
def Entry.valid (m : Entry) := m.conditions.all (Condition.fits m.base.inputs.length)

def Op.fits (grant : Nat) : Op → Bool
  | .split f => f.safe grant
  | .formula pair term => term.safe grant pair
  | .word n => decide (n < 2^256)
  | _ => true

structure Scheme where
  name : String
  grant : Option Nat
  rows : List Entry
  bytes32Outputs : List String := []
  deriving Repr, DecidableEq

def Scheme.initRules (d : Scheme) : List Rule :=
  match d.grant with
  | none => []
  | some n => [⟨[],.check .sender⟩,
      ⟨[],.write (.field "units" .sender) (.assign (.lit n))⟩,
      ⟨[],.write (.scalar "shares") (.assign (.lit n))⟩]

def Scheme.contract (d : Scheme) : Contract :=
  {LP.contract with name := d.name, methods := d.rows.map Entry.method, creation := d.initRules}

def Scheme.program (d : Scheme) : Source.Program := ⟨d.contract,d.bytes32Outputs⟩

def Scheme.check (d : Scheme) : Bool :=
  d.contract.valid && decide (d.grant.getD 0 < 2^256) &&
  d.rows.all (fun m => m.op.fits (d.grant.getD 0) && d.contract.method m.name == some m.method) &&
  d.rows.all Entry.valid

theorem Scheme.checked {d : Scheme} (ok : d.check = true) :
    d.contract.valid = true ∧ d.grant.getD 0 < 2^256 ∧
      ∀ m ∈ d.rows, m.op.fits (d.grant.getD 0) = true ∧ d.contract.method m.name = some m.method := by
  unfold check at ok
  simpa only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,and_assoc,beq_iff_eq]
    using (Bool.and_eq_true_iff.mp ok).1

theorem Scheme.validEntry {d : Scheme} (ok : d.check = true) (m : Entry) (mem : m ∈ d.rows) :
    m.valid = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 m mem

def identify (m : Method) : Except String Entry := do
  let candidates : List Op := [.total,.balance,.allowance,.send,.approve,.spend]
  let choices := match m.result with | .lit n => Op.word n :: candidates | _ => candidates
  let choices := match Term.read m.result, m.inputs with
    | some e, [.address] => choices ++ [Op.formula false e]
    | some e, [.address,.address] => choices ++ [Op.formula true e]
    | _, _ => choices
  let (conditions,body) := Condition.take m.body
  let choices := match body[2]? with
    | some ⟨_,.check e⟩ => match Portion.read e with
      | some f => choices ++ [Op.split f]
      | _ => choices
    | _ => choices
  let some op := choices.find? (fun x => (Entry.mk m.name x conditions).method == m)
    | throw ("unsupported ledger equations or ABI in " ++ m.name)
  return ⟨m.name,op,conditions⟩

def recognize (p : Source.Program) : Except String Scheme := do
  let c := p.contract
  let rows ← c.methods.mapM identify
  let grant ← match c.creation with
    | [] => pure none
    | [_,⟨_,.write _ (.assign (.lit n))⟩,_] => pure (some n)
    | _ => throw "expected a fixed grant to the deployer"
  let d : Scheme := ⟨c.name,grant,rows,p.bytes32Outputs⟩
  unless p == d.program do
    throw "expected the units, limit and shares ledger with its conservation invariant, events and matching grant"
  for m in d.rows do
    unless m.op.fits (d.grant.getD 0) do
      throw ("cannot prove total uint256 arithmetic for " ++ m.name)
  unless d.check do throw "invalid ledger or out-of-range constant"
  return d

def parse (raw : List Nat) : Except String Scheme := do
  recognize (← Source.parse raw)

/-- Only computations that rely on the issuance interval require it.
    Historical LP methods remain valid at any represented total. -/
def Op.indexed : Op → Bool
  | .split _ | .formula .. => true
  | _ => false

def Scheme.Fixed (d : Scheme) (s : State) : Prop :=
  ∀ m ∈ d.rows, m.op.indexed = true → LP.supply s = d.grant.getD 0

/-- Packages certify the full parser result, independently of recognition. -/
structure Translation (raw : List Nat) (d : Scheme) : Prop where
  source : Source.Translation raw d.program
  checked : d.check = true

end FormalEVM.DSL.Ledger
