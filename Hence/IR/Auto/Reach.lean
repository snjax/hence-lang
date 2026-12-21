import Hence.EVM.Deployment
import Hence.IR.StaticABI

/-! A separate positive witness for each Auto entry. All paths start at
the same creation. Each step gets a fresh transaction journal. -/
namespace Hence.IR.Auto.Reach
open DSL EVM

/-- Method index in the parsed source, caller, ABI input words. -/
abbrev Call := Nat × Nat × List Nat

def address (n : Nat) : Bool := 10 < n && n < 2^160 && n != 131072

def deploy (entry : Method) (init rt : Bytes) (creator : Nat) (xs : List Nat) :
    Option Storage.State := do
  guard (address creator && entry.toSignature.accepts xs)
  let .created body s _ :=
    Deployment.run (init ++ xs.flatMap (write 32)) creator 131072 0 15000000 [] | none
  guard (body == rt)
  return s

def step (rt : Bytes) (s : Storage.State) (m : Method) (who : Nat) (xs : List Nat) :
    Option Storage.State := do
  guard (address who && m.toSignature.accepts xs)
  let tag := methodID m.toSignature.canonical
  let i : Input := ⟨write 4 tag ++ xs.flatMap (write 32), 0⟩
  guard (Region.sig i == tag && StaticABI.size m ≤ i.data.length && StaticABI.args m i == xs)
  let e : Storage.Env := {caller := who, self := 131072, original := s.current}
  let (.done false _ _,t) := Storage.run rt i e 1000000 {current := s.current} | none
  return t

def trace (ms : List Method) (rt : Bytes) (s : Storage.State) (target : Nat) : List Call → Bool
  | [] => false
  | (j,who,xs)::tail => Id.run do
    let some m := ms[j]? | return false
    let some t := step rt s m who xs | return false
    if tail.isEmpty then return j == target
    return trace ms rt t target tail

def sample (d : Contract) (entry : Method) (init rt : Bytes) (creator : Nat)
    (args : List Nat) (j : Nat) (path : List Call) : Bool :=
  match deploy entry init rt creator args with
  | none => false
  | some s => trace d.methods rt s j path

/-- Split the obligations so kernel reduction can release each path separately. -/
def Every (check : Nat → List Call → Bool) : List Nat → List (List Call) → Prop
  | [], [] => True
  | j::js, path::rest => check j path = true ∧ Every check js rest
  | _, _ => False

def Covers (d : Contract) (entry : Method) (init rt : Bytes) (creator : Nat)
    (args : List Nat) (paths : List (List Call)) : Prop :=
  d.methods ≠ [] ∧
  Every (sample d entry init rt creator args) (List.range d.methods.length) paths

end Hence.IR.Auto.Reach
