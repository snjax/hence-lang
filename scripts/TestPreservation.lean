import FormalEVM.ThreePool.Preservation

namespace TestPreservation
open FormalEVM DSL.Fixed
open scoped FormalEVM.DSL.Fixed

section Existing
open ThreePool DSL.ThreePool

example : methods.length = 38 := by decide
example (token : Nat) : Invariant (Maintained token) methods := preserved token

example {start last : Pool} {ctx : Context} {words : List Nat} {calls : Transcript}
    (ok : (init.init ctx words).replay calls = some (.success start))
    (h : History methods start last) : Bounds last ∧ last.token = start.token :=
  reachable ok h

example {a : Pool} {s : EVM.Storage.State} {d : Endpoint Pool} (h : Ready a s)
    (mem : d ∈ methods) (c : Context) (xs : List Nat) :
    Flow.All (fun r => Bounds r.state ∧ r.state.token = a.token) (d.admit a c xs) :=
  h.safe mem c xs
end Existing

/- A different state and method table. Values obtained from peers are
arbitrary, unlike canonical ABI address arguments. -/
structure Book where
  owner : Nat
  pending : Nat

def valid (s : Book) := s.owner < 2^160 ∧ s.pending < 2^160

def initBook : Constructor Book :=
  creation (_ctx) (owners: address[2]) => pure ⟨owners[0],owners[1]⟩

def req : Request := ⟨500,⟨"peek",[],[.scalar .uint],true⟩,[]⟩
def peer : Flow Nat := .call req fun reply =>
  match reply with
  | .returned [n] => .done n
  | _ => .fail

def good : List (Endpoint Book) := api (s,_ctx) {
  view peek() : address => pure s.owner
  external queue(p: address) => pure {state := {s with pending := p}}
  external applyIt() => pure {state := {s with owner := s.pending}}
  external reset(ps: address[4]) => pure {state := ⟨ps[1],ps[3]⟩}
  external guarded(p: uint256) => do
    require (p < 2^160)
    pure {state := {s with pending := p}}
  external fromPeer() => do
    let n ← peer
    insist (n < 2^160) "address out of range"
    pure {state := {s with owner := n}}
}

example : Initially valid initBook := by verify_initial initBook with [valid]
example : Invariant valid good := by verify_preservation good with [valid]

def badConstructor : Constructor Book :=
  creation (_ctx) (owners: uint256[2]) => pure ⟨owners[0],owners[1]⟩
def badInput : List (Endpoint Book) := api (s,_ctx) {
  view peek() : address => pure s.owner
  external queue(p: uint256) => pure {state := {s with pending := p}}
}
def badPeer : List (Endpoint Book) := api (s,_ctx) {
  external fromPeer() => do
    let n ← peer
    pure {state := {s with owner := n}}
}

example : True := by
  fail_if_success
    have wrong : Initially valid badConstructor := by verify_initial badConstructor with [valid]
  fail_if_success
    have wrong : Invariant valid badInput := by verify_preservation badInput with [valid]
  fail_if_success
    have wrong : Invariant valid badPeer := by verify_preservation badPeer with [valid]
  trivial

-- A real transcript witnesses the last failure, using a legal uint256.
example : badPeer[0].run ⟨1,2⟩ ⟨1,2,0⟩ [] false false [(req,.returned [2^160])] =
    some (.success {state := ⟨2^160,2⟩}) := by rfl

end TestPreservation
