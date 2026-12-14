import FormalEVM.DSL.Semantics
import FormalEVM.DSL.Source
import FormalEVM.EVM.Storage

namespace FormalEVM.IR.Auto
open EVM

/-- An occurrence keeps ABI order. The memory and topic ordering follows
    solely from the declarations, independently of the stack scheduler. -/
structure Occurrence where
  event : DSL.Event
  args : List Nat

def eventTag (event : DSL.Event) : Nat :=
  keccak (DSL.Signature.mk event.name event.inputs .unit .pure).canonical.toUTF8.toList

def fields (indexed : Bool) (item : Occurrence) :=
  (item.event.indexed.zip item.args).filterMap fun (isTopic, v) =>
    if isTopic == indexed then some v else none

def encodeLog (self : Nat) (item : Occurrence) : Storage.Log :=
  ⟨self, eventTag item.event :: fields true item, (fields false item).flatMap (write 32)⟩

def commitLogs (self : Nat) (prior : List Storage.Log) (entries : List Occurrence) :=
  entries.foldl (fun acc item => acc ++ [encodeLog self item]) prior

/-- Reverting an implicit debit can discard events the DSL already recorded.
    Attempted calls would still be observable and are excluded in all cases. -/
@[simp] def Visible (d : DSL.Contract) (r : DSL.Result) (trace : List DSL.Effect)
    (entries : List Occurrence) : Prop :=
  match r with
  | .failure _ => entries = [] ∧ trace.all (fun x => x matches .log ..) = true
  | .success _ =>
    trace = entries.map (fun x => .log x.event.name x.args) ∧
    ∀ x ∈ entries, x.event ∈ d.events ∧ x.event.inputs.length = x.args.length

end FormalEVM.IR.Auto
