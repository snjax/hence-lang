import Hence.DSL.Fixed.Syntax
import Hence.DSL.Fixed.Read
import Hence.IR.Auto.InferReads
import Hence.IR.Auto.ActionTable

namespace TestInferReadRows
open Hence DSL.Fixed IR.Auto
open scoped DSL.Fixed

structure State where
  total : Nat
  owner : Nat
  values : Nat → Nat

def slots (s : State) := [s.owner, s.values 0, s.values 1, s.total]
def moved (s : State) := [s.total, s.owner, s.values 0, s.values 1]
def ambiguous (s : State) := [s.total, s.total]
def narrow (s : State) := [s.total]
def split (s : State) := [s.values 0, s.total, s.values 1]

def methods : List (Endpoint State) := api (s, msg) {
  view total() : uint256 => s.total + 1
  view holder() : address => pure s.owner
  external change(n : uint256) => update s { total = n }
  view part(i : uint256) : uint256 => do
    require (i < 2)
    return s.values i
  view next(i : uint256) : uint256 => do
    require (i < 2)
    return s.values i + 1
  view me() : address => msg.sender
  view supply() : uint256 => s.total
  view remote() : uint256 => readWord s.owner "totalSupply" []
}

def rows := infer_read_rows methods using slots
#guard rows == [1,3,6]
def fields := infer_reads (FrameProof.pick methods rows) using slots
#guard fields.map (fun r => (r.name, r.slot, r.count)) ==
  [("holder",0,none), ("part",1,some 2), ("supply",3,none)]

def reordered := infer_read_rows methods.reverse using moved
#guard reordered == [1,4,6]
#guard (infer_reads (FrameProof.pick methods.reverse reordered) using moved).map (·.slot) == [0,2,1]
#guard (infer_read_rows methods using ambiguous).isEmpty
#guard (infer_read_rows methods using narrow) == [6]
#guard (infer_read_rows methods using split) == [6]
#guard (infer_read_rows (methods.take 0) using slots).isEmpty

-- Imported collection lengths are structure projections, not numeral literals.
structure Collection where
  length : Nat

def pair : Collection := ⟨2⟩
def projected : List (Endpoint State) := api (s, _msg) {
  view item(i : uint256) : uint256 => do
    require (i < pair.length)
    return s.values i
}

#guard (infer_read_rows projected using slots) == [0]
#guard (infer_reads projected using slots).map (fun r => (r.slot, r.count)) == [(1, some 2)]
#guard (infer_read_rows projected using split).isEmpty

-- Discovery skips non-projections. Explicitly requested rows still fail.
#guard_msgs (drop info) in
#check_failure (infer_reads (FrameProof.pick methods [0]) using slots)
#guard_msgs (drop info) in
#check_failure (infer_reads (FrameProof.pick methods [2]) using slots)
#guard_msgs (drop info) in
#check_failure (infer_reads (FrameProof.pick methods [3]) using narrow)
#guard_msgs (drop info) in
#check_failure (infer_reads (FrameProof.pick methods [3]) using split)
#guard_msgs (drop info) in
#check_failure (infer_reads (FrameProof.pick methods [6]) using ambiguous)

end TestInferReadRows
