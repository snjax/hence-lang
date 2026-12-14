import FormalEVM.Proof.Inventory.Surface
import FormalEVM.Proof.Inventory.Preserve
import FormalEVM.DSL.Inventory.Move

namespace FormalEVM.Proof.Inventory
open EVM IR.Region DSL.Inventory

def context (i : Input) (e : Storage.Env) (st : DSL.State) (m : Entry) : DSL.Context :=
  {sender := e.caller, read := st, static := e.static,
   args := match m.op with | .read _ => [] | .move .. => [amount i]}

def encode (m : Entry) (v : Nat) : Bytes :=
  match m.op with
  | .read _ => write 32 v
  | .move .. => []

def settle (s u : Storage.State) (m : Entry) (out : DSL.Outcome) (b : Budget)
    (gas : Nat) : Storage.Outcome :=
  if gas < b.need then (.exception,s) else
  match out.result with
  | .success v => (.done false (encode m v) (gas-b.spent),u)
  | .failure .empty => (.done true [] (gas-b.spent),s)
  | .failure .staticViolation => (.exception,s)
  | .failure _ => (.unsupported,s)

structure Representation where
  models : Storage.State → DSL.State → Prop
  keeps : Storage.State → Storage.State → Prop

def direct (d : Scheme) (slot : String → Nat) : Representation :=
  ⟨Models d slot, Keeps d slot⟩

/-- A single set of witnesses must work for all gas budgets including zero.
    The DSL relation has exactly the specified output and target. -/
structure Effect (d : Scheme) (r : Representation) (c : Bytes) (i : Input)
    (e : Storage.Env) (s : Storage.State) (st : DSL.State) (m : Entry)
    (out : DSL.Outcome) (t : DSL.State) (u : Storage.State) (b : Budget) : Prop where
  unique : ∀ o t', d.contract.admits m.name (context i e st m) [] o t' ↔ o = out ∧ t' = t
  valid : r.models u t
  frame : r.keeps s u
  clean : out.trace = []
  reachable : b.spent ≤ b.need
  kind : (∃ v, out.result = .success v) ∨
    ((out.result = .failure .empty ∨ (e.static = true ∧ out.result = .failure .staticViolation)) ∧
      t = st ∧ u = s)
  exactRun : ∀ gas, Storage.run c i e gas s = settle s u m out b gas

def Handles (d : Scheme) (r : Representation) (c : Bytes) (i : Input) (m : Entry) :=
  ∀ (e : Storage.Env) (s : Storage.State) (st : DSL.State), e.Valid → r.models s st →
    ∃ out t u b, Effect d r c i e s st m out t u b

def Refines (d : Scheme) (r : Representation) (c : Bytes) :=
  ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (st : DSL.State), e.Valid →
    r.models s st →
      ((∀ m, ¬Accepts d i m) ∧ ∃ fee, ∀ gas, Storage.run c i e gas s = denied s fee gas) ∨
      ∃ m, Accepts d i m ∧ (∀ j, Accepts d i j → j = m) ∧
        ∃ out t u b, Effect d r c i e s st m out t u b

end FormalEVM.Proof.Inventory
