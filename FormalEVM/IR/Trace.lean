import FormalEVM.EVM.Storage

namespace FormalEVM.IR.Trace
open EVM

/-- Calls can share transaction metadata, start a new transaction, or have
    all effects discarded at their frame boundary by their parent. -/
structure Request where
  input : Input
  env : Storage.Env
  gas : Nat
  fresh : Option (Nat → Bool) := none
  commit : Bool := true

def Request.enter (q : Request) (s : Storage.State) : Storage.State :=
  match q.fresh with
  | none => s
  | some w => {current := s.current, warm := w}

def applyCall (c : Bytes) (s : Storage.State) (q : Request) :=
  let entry := q.enter s
  if q.commit then (Storage.run c q.input q.env q.gas entry).2 else entry

def Request.response (q : Request) (s : Storage.State) (c : Bytes) :=
  (Storage.run c q.input q.env q.gas (q.enter s)).1

def kept (commit : Bool) : Result → Bool
  | .done false .. => commit
  | _ => false

theorem Request.current (q : Request) (s : Storage.State) : (q.enter s).current = s.current := by
  unfold enter
  cases q.fresh <;> rfl

end FormalEVM.IR.Trace
