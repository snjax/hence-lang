import Hence.Automation.Solver
import Hence.IR.Auto.Batch.Local
import Hence.IR.Auto.Batch.Invariant
import Hence.IR.Auto.InferUpdates
import Hence.IR.Auto.Batch.Layout
import Hence.DSL.Fixed.Json
import Hence.DSL.Fixed.Contract
import Hence.IR.Auto.Batch.Infer
import Hence.IR.Auto.Batch.FixedNetwork
import Hence.IR.Interaction
import Hence.IR.Auto.Batch.StorageFrame
import Hence.DSL.Fixed.Contract
open Hence DSL.Fixed DSL.Fixed.Concise

contract Count (s, _msg) {
  state total : UInt
  view count() : uint256 => s.total
  external increase(n : uint256) => update s { total += n }
}


namespace Hence.FixedRequest
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.FrameProof
set_option maxHeartbeats 16000000
set_option maxRecDepth 64000

def slots := flat_slots _root_.Count.State
def condition : _root_.Count.State → Prop := declared_invariant Count
def events : List Event := declared_events Count
def abi : Interface := ⟨_root_.Count.init.inputs, _root_.Count.methods.map Endpoint.header, events⟩
end Hence.FixedRequest

namespace Hence.Request
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch FixedRequest
set_option maxRecDepth 64000
def pinnedInit : Bytes := [97, 0, 107, 56, 24, 52, 23, 21, 96, 15, 87, 91, 95, 95, 253, 91, 97, 0, 78, 97, 0, 29, 95, 57, 97, 0, 78, 95, 243, 95, 92, 96, 30, 87, 95, 53, 96, 224, 28, 128, 99, 6, 102, 26, 189, 20, 96, 34, 87, 128, 99, 48, 243, 240, 219, 20, 96, 47, 87, 91, 95, 95, 253, 91, 80, 52, 96, 30, 87, 95, 84, 95, 82, 89, 95, 243, 91, 80, 52, 96, 36, 54, 16, 23, 96, 30, 87, 95, 95, 93, 96, 4, 53, 95, 84, 129, 1, 144, 129, 16, 96, 30, 87, 128, 95, 85, 0]
def pinnedRuntime : Bytes := [95, 92, 96, 30, 87, 95, 53, 96, 224, 28, 128, 99, 6, 102, 26, 189, 20, 96, 34, 87, 128, 99, 48, 243, 240, 219, 20, 96, 47, 87, 91, 95, 95, 253, 91, 80, 52, 96, 30, 87, 95, 84, 95, 82, 89, 95, 243, 91, 80, 52, 96, 36, 54, 16, 23, 96, 30, 87, 95, 95, 93, 96, 4, 53, 95, 84, 129, 1, 144, 129, 16, 96, 30, 87, 128, 95, 85, 0]
def Delivery : Prop :=
  ∃ p inv router gs ready,
    Timed.Certified pinnedInit pinnedRuntime p _root_.Count.init slots inv router events
      _root_.Count.methods gs ready ∧
    Timed.Total pinnedInit pinnedRuntime p _root_.Count.init slots inv router
      _root_.Count.methods gs ready ∧
    Timed.FixedNetwork.Deployments pinnedInit pinnedRuntime p _root_.Count.init slots inv router
      _root_.Count.methods gs ready ∧
    FixedEntry.Interactions pinnedRuntime (_root_.Count.methods.map Endpoint.header) ∧
    FixedEntry.TailIndependent pinnedRuntime (_root_.Count.methods.map Endpoint.header) ∧
    Timed.Framed pinnedRuntime slots ready _root_.Count.methods ∧
    (∀ s, inv s → condition s) ∧
    (∀ a s, ready a s → condition a)
#eval IO.println ("ABI " ++ abi.json.compress)
end Hence.Request
