import FormalEVM.DSL.Check

namespace FormalEVM.DSL.Callback

/-- A callback is an ABI entry reserved for the dynamic extent of one
    outbound interaction. Views are always closed, including normal CALLs
    to their selectors. -/
structure Window where
  allowed : String
  phase : String
  deriving Repr, DecidableEq

/-- The active party is the actual callee of the outbound interaction.
    It is never another argument supplied by the caller. -/
inductive Scope where
  | idle
  | sealed
  | active (phase : String) (peer : Nat)
  deriving Repr, DecidableEq

def Permits (windows : List Window) (sig : Signature) (sender : Nat)
    (readOnly : Bool) : Scope → Prop
  | .idle => sig.name ∉ windows.map Window.allowed ∧
      (sig.mutability ≠ .nonpayable ∨ readOnly = false)
  | .sealed => False
  | .active phase peer => ⟨sig.name,phase⟩ ∈ windows ∧ sig.mutability = .nonpayable ∧
      readOnly = false ∧ sender = peer

/-- The language grants only a payment acknowledgement during a window.
    A test, error payload, target address, event or argument derived from
    local storage could reveal even a single bit of a pending value. -/
private def paymentArg : Expr → Bool
  | .arg _ | .sender | .addr _ | .lit _ => true
  | _ => false

private def acknowledgement (m : Method) : Bool :=
  match m.body with
  | [⟨[],.call i⟩,⟨[],.require (.response 0) none⟩] =>
    m.mutability == .nonpayable && m.output == .bool && m.result == .boolean true &&
    i.policy == .closed && i.method.mutability == .nonpayable && i.method.output == .bool &&
    i.args.all paymentArg &&
    (match i.target,i.dependency with
     | .addr _, .certified _ => true
     | _,_ => false)
  | _ => false

private def opening (r : Rule) : Option Policy :=
  match r.clause with
  | .call i => if i.policy == .closed then none else some i.policy
  | _ => none

/-- Reject dangling declarations, repeated windows and callbacks that can
    observe the protected state, even after transition expansion. A backend
    still has to certify the gate, callee and settlement against runtime. -/
def valid (windows : List Window) (c : Contract) : Bool :=
  let sites := c.methods.flatMap fun m => m.body.filterMap opening
  c.valid && (c.creation.filterMap opening).isEmpty &&
  (windows.map Window.allowed).eraseDups.length == windows.length &&
  (windows.map Window.phase).eraseDups.length == windows.length &&
  sites.length == windows.length && windows.all fun w =>
    sites.contains (.callback [w.allowed] w.phase) &&
    ((c.method w.allowed).map acknowledgement).getD false

end FormalEVM.DSL.Callback
