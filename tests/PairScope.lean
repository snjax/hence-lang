import Hence.IR.Auto.Batch.PairReplay
import Hence.DSL.Fixed.Balances

open Hence EVM DSL.Fixed DSL.Fixed.Concise IR IR.Auto Batch FrameProof World.Execution
set_option linter.unusedVariables false

contract Tickets (s, msg) {
  state credit : Nat[address]
  state grants : Nat[address,address]
  view granted(a : address, b : address) : uint256 => s.grants a b
  external allow(b : address, n : uint256) =>
    update s { grants[msg.sender,b] = n }
  external spend(a : address, b : address, n : uint256) =>
    update s { grants[a,msg.sender] -= n, credit[a] -= n, credit[b] += n }
}

namespace Tickets
def call (sender : World.Address) (id : Nat) (args : List Nat)
    (extra : Bytes := []) (value : Nat := 0) : Invocation :=
  let sig := (methods[id]?.map fun d => FixedEntry.tag d.header).getD 0
  ⟨⟨60,60,sender,value,write 4 sig ++ payload args ++ extra,100000,false⟩,none⟩

def trace := [
  call 41 1 [42,100], call 42 2 [41,57,10], call 90 0 [41,42] [1,2],
  call 90 0 [42,41], call 90 0 [2^160,44], call 5 1 [2^160,6],
  call 90 0 [43], call 45 1 [44,10] [] 1, call 10 42 [34,35],
  call 42 2 [41,2^160,7], call 41 1 [41,20]]

def addresses := PairScope.collect methods [0] [1,2] trace
#guard addresses == [(41,42),(41,42),(41,42),(42,41),(41,41)]
#guard !PairScope.check (fun _ => 0) addresses
#guard PairScope.check (fun _ => 0) [(41,42),(41,42)]
example : LP.Separate (PairScope.scope addresses) ∧
    ∀ i ∈ trace, PairHistory.Covers methods [0] [1,2] (PairScope.scope addresses) i.frame := by
  verify_pair_scope
example : LP.Separate (PairScope.scope addresses) := by verify_pair_scope
example : ∀ i ∈ trace, PairHistory.Covers methods [0] [1,2] (PairScope.scope addresses) i.frame := by
  verify_pair_scope
example : PairScope.Covered methods [0] [1,2] (trace.map fun i => PairScope.project i.frame) := by
  verify_pair_scope

-- Key deduplication must never drop, reorder or normalize a call. Includes
-- unmatched selectors, short calldata, invalid addresses, value and a repeat.
def requested := (trace ++ trace.take 1).map fun i => PairScope.project i.frame
def settings (i : Nat) : PairReplay.Settings := ⟨i * 100, i % 2 == 0, none⟩
def replay := PairReplay.calls 70 requested settings
#guard (PairReplay.calls 70 [] settings).isEmpty
#guard replay.length == 12
#guard replay.map (fun i => (i.frame.sender, i.frame.value, i.frame.data)) ==
  requested.map (fun q => (q.sender, q.value, q.data))
#guard replay.all (fun i => i.frame.codeAt == 70 && i.frame.owner == 70)
#guard replay.map (fun i => (i.frame.gas, i.frame.readOnly)) ==
  (List.range 12).map (fun i => (i * 100, i % 2 == 0))
#guard PairScope.collect methods [0] [1,2] replay == addresses ++ [(41,42)]

-- One approval is enough for any operation using the same ordered pair.
def sample := [PairScope.project (call 41 1 [42,100]).frame]
def inside (i : Invocation) := PairScope.Within methods [0] [1,2] sample i.frame
example : inside (call 41 1 [42,2^256-1]) := by unfold inside PairScope.Within; native_decide
example : inside (call 42 2 [41,99,0] [255]) := by unfold inside PairScope.Within; native_decide
example : inside (call 10 0 [41,42]) := by unfold inside PairScope.Within; native_decide
example : ¬inside (call 10 0 [42,41]) := by unfold inside PairScope.Within; native_decide
example : ¬inside (call 43 2 [41,99,0]) := by unfold inside PairScope.Within; native_decide
example : ¬inside (call 41 1 [43,100]) := by unfold inside PairScope.Within; native_decide
end Tickets
