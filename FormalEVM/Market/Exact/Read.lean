import FormalEVM.Market.QueryReturn
import FormalEVM.Market.Exact.Common

namespace FormalEVM.Market.Exact
open World World.Execution
set_option maxRecDepth 16000
set_option maxHeartbeats 450000

/-- A checked STATICCALL. The caller supplies only a continuation for a
    successful word; the machine determines denial, malformed reply, or
    exhaustion at the call and return boundaries. -/
def query (j : State) (p : Process) (token : Address) (x ret : Nat) (xs : List Nat)
    (k : Process → Option Outcome) : Option Outcome :=
  let q := Query.ready p
  if q.env.gas < StaticRead.fee q token then some ⟨j,.exception,0,q.observations⟩
  else if q.journal.depth+1 > 1024 then
    Gate.rejected j (StaticRead.declined q token (x::ret::xs)) 32
  else (run (Query.entry p token) (Query.child p token)).bind fun a =>
    let r := Query.finish p token x ret xs a
    if (PeerCall.result a.exit).isSome then
      low j r 38 (k (Query.back p token x ret xs a))
    else Gate.rejected j r 32

theorem read (j : State) (p : Process) (asset : Address) (x ret : Nat) (xs : List Nat)
    (k : Process → Option Outcome)
    (cont : ∀ a n, run (Query.entry p asset) (Query.child p asset) = some a →
      PeerCall.result a.exit = some n →
      let q := Query.back p asset x ret xs a
      eval j q = k q) :
    Query.invoke j p asset x ret xs = query j p asset x ret xs k := by
  unfold Query.invoke query
  dsimp only
  split
  · rfl
  split
  · rfl
  apply bind
  intro a ran
  cases got : PeerCall.result a.exit with
  | none => rfl
  | some n => exact congrArg (low j _ 38) (cont a n ran got)

end FormalEVM.Market.Exact
