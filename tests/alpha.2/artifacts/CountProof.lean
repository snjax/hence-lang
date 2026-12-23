import Hence.DSL.Fixed.Contract
import Hence.DSL.Fixed.Declarations
import Hence.DSL.Fixed.Post
import Hence.DSL.Fixed.PostExpr
import Hence.DSL.Fixed.Json
import Hence.IR.Auto.Batch.Post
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
open FixedRequest
set_option maxRecDepth 64000

def relation := fixed_call_post _root_.Count.State using _root_.Count.methods "increase" from "result.total == total + args.n"
def Transition : Prop := DSL.Fixed.Post.Claim condition _root_.Count.methods "increase" relation
def Delivery : Prop := Transition ∧
  ∃ plan inv router groups ready,
    IR.Auto.Batch.Timed.Certified [97, 0, 107, 56, 24, 52, 23, 21, 96, 15, 87, 91, 95, 95, 253, 91, 97, 0, 78, 97, 0, 29, 95, 57, 97, 0, 78, 95, 243, 95, 92, 96, 30, 87, 95, 53, 96, 224, 28, 128, 99, 6, 102, 26, 189, 20, 96, 34, 87, 128, 99, 48, 243, 240, 219, 20, 96, 47, 87, 91, 95, 95, 253, 91, 80, 52, 96, 30, 87, 95, 84, 95, 82, 89, 95, 243, 91, 80, 52, 96, 36, 54, 16, 23, 96, 30, 87, 95, 95, 93, 96, 4, 53, 95, 84, 129, 1, 144, 129, 16, 96, 30, 87, 128, 95, 85, 0] [95, 92, 96, 30, 87, 95, 53, 96, 224, 28, 128, 99, 6, 102, 26, 189, 20, 96, 34, 87, 128, 99, 48, 243, 240, 219, 20, 96, 47, 87, 91, 95, 95, 253, 91, 80, 52, 96, 30, 87, 95, 84, 95, 82, 89, 95, 243, 91, 80, 52, 96, 36, 54, 16, 23, 96, 30, 87, 95, 95, 93, 96, 4, 53, 95, 84, 129, 1, 144, 129, 16, 96, 30, 87, 128, 95, 85, 0] plan _root_.Count.init slots inv router events
      _root_.Count.methods groups ready ∧
    IR.Auto.Batch.Timed.Total [97, 0, 107, 56, 24, 52, 23, 21, 96, 15, 87, 91, 95, 95, 253, 91, 97, 0, 78, 97, 0, 29, 95, 57, 97, 0, 78, 95, 243, 95, 92, 96, 30, 87, 95, 53, 96, 224, 28, 128, 99, 6, 102, 26, 189, 20, 96, 34, 87, 128, 99, 48, 243, 240, 219, 20, 96, 47, 87, 91, 95, 95, 253, 91, 80, 52, 96, 30, 87, 95, 84, 95, 82, 89, 95, 243, 91, 80, 52, 96, 36, 54, 16, 23, 96, 30, 87, 95, 95, 93, 96, 4, 53, 95, 84, 129, 1, 144, 129, 16, 96, 30, 87, 128, 95, 85, 0] [95, 92, 96, 30, 87, 95, 53, 96, 224, 28, 128, 99, 6, 102, 26, 189, 20, 96, 34, 87, 128, 99, 48, 243, 240, 219, 20, 96, 47, 87, 91, 95, 95, 253, 91, 80, 52, 96, 30, 87, 95, 84, 95, 82, 89, 95, 243, 91, 80, 52, 96, 36, 54, 16, 23, 96, 30, 87, 95, 95, 93, 96, 4, 53, 95, 84, 129, 1, 144, 129, 16, 96, 30, 87, 128, 95, 85, 0] plan _root_.Count.init slots inv router
      _root_.Count.methods groups ready ∧
    IR.Auto.Batch.Timed.Postcondition router _root_.Count.methods groups slots ready "increase" relation
#eval IO.println ("ABI " ++ (abi.jsonWithErrors (declared_errors Count)).compress)
end Hence.Request

namespace Hence.FixedModel
open FixedRequest Request
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
theorem checked : Transition := by
  unfold Transition
  verify_fixed_post with [FixedRequest.condition, Request.relation] finish omega
end Hence.FixedModel
namespace Hence.FixedRequest
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.FrameProof
set_option maxHeartbeats 16000000
set_option maxRecDepth 64000

def readIds : List Nat := [0]
def writeIds : List Nat := [1]
def fields := infer_reads (pick _root_.Count.methods readIds) using slots
def changes : List WidthGuard.Trace := [⟨[], (.next (.push 1 4) (.next .input (.next .zero (.next .load (.calc .add 30 (.pre (.dup 1) (.next .zero (.store .done))))))))⟩]
def boot : Bytes := [97, 0, 107, 56, 24, 52, 23, 21, 96, 15, 87, 91, 95, 95, 253, 91, 97, 0, 78, 97, 0, 29, 95, 57, 97, 0, 78, 95, 243, 95, 92, 96, 30, 87, 95, 53, 96, 224, 28, 128, 99, 6, 102, 26, 189, 20, 96, 34, 87, 128, 99, 48, 243, 240, 219, 20, 96, 47, 87, 91, 95, 95, 253, 91, 80, 52, 96, 30, 87, 95, 84, 95, 82, 89, 95, 243, 91, 80, 52, 96, 36, 54, 16, 23, 96, 30, 87, 95, 95, 93, 96, 4, 53, 95, 84, 129, 1, 144, 129, 16, 96, 30, 87, 128, 95, 85, 0]
def code : Bytes := [95, 92, 96, 30, 87, 95, 53, 96, 224, 28, 128, 99, 6, 102, 26, 189, 20, 96, 34, 87, 128, 99, 48, 243, 240, 219, 20, 96, 47, 87, 91, 95, 95, 253, 91, 80, 52, 96, 30, 87, 95, 84, 95, 82, 89, 95, 243, 91, 80, 52, 96, 36, 54, 16, 23, 96, 30, 87, 95, 95, 93, 96, 4, 53, 95, 84, 129, 1, 144, 129, 16, 96, 30, 87, 128, 95, 85, 0]
def creationPlan : IR.Auto.Batch.Timed.Plan where
  types := []
  nonzero := []
  slot := 0
  delay := 0
  timed := false
  writes := []
def router : Bucket.Plan := { mode := .high, encoding := .linear8, methods := [⟨107354813, 34⟩, ⟨821293275, 47⟩], fallback := none }
def rows : List FixedEntry.Row := router.methods.zip [4, 36]
def paths : List WP.Trace := [(.next .zero (.next .load .word))]
def tags : List Nat := [107354813, 821293275]
theorem destinations : jumpdests code = [47, 34, 30] := by decide +kernel
theorem wired : _root_.Count.methods.map (fun d => FixedEntry.tag d.header) = tags := by decide +kernel
theorem entries : FixedEntry.Checked code router (_root_.Count.methods.map Endpoint.header) rows := by
  refine ⟨by verify_gated_router destinations, rfl, by decide +kernel, ?_, by decide +kernel⟩
  exact Batch.Views.wireSizes wired (by decide +kernel)

theorem tails : FixedEntry.TailIndependent code (_root_.Count.methods.map Endpoint.header) :=
  entries.tails (fuel := 156) (by decide +kernel)

theorem interactions : FixedEntry.Interactions code (_root_.Count.methods.map Endpoint.header) :=
  entries.interactions (fuel := 156) (by decide +kernel)

def Safe (s : _root_.Count.State) := Surface.Narrow fields s ∧ condition s
theorem deployed : Timed.Verified boot code creationPlan _root_.Count.init slots Safe := by
  verify_constructor_core with [condition, Surface.Narrow, fields, Surface.scalar, Surface.array] finish omega
def groups := Batch.Local.groups slots Safe fields readIds writeIds
def ready := Batch.Views.ready slots Safe
theorem queries : Surface.Views code router fields (pick _root_.Count.methods readIds) :=
  Batch.Local.readSet (tags := tags) (ts := paths) entries destinations
    (by verify_read_paths) (by replay_reads) wired rfl
theorem updates : (pick _root_.Count.methods writeIds).length = writeIds.length ∧
    ∀ d ∈ pick _root_.Count.methods writeIds, WidthGuard.Linked code router
      (Eventful.Ready (fun a => Words slots a ∧ Safe a) slots)
      (Eventful.Agrees events slots) d :=
  IR.Auto.Update.certifySelected (pre := Eventful.Ready (fun a => Words slots a ∧ Safe a) slots)
    writeIds changes entries destinations wired
    rfl (by verify_guard_paths) (by replay_updates slots with events using [Safe, fields, condition])
theorem preserved : DSL.Fixed.Stable Safe _root_.Count.methods :=
  Batch.Local.stableAnd (P := Surface.Narrow fields) (Q := condition)
    (by verify_field_bounds fields with [])
    (by verify_state_invariant condition finish omega)
theorem bounded : DSL.Fixed.Stable (FrameProof.Words slots) _root_.Count.methods := by
  verify_slot_bounds slots
theorem certified : Timed.Certified boot code creationPlan _root_.Count.init slots Safe router events
    _root_.Count.methods groups ready :=
  Batch.Local.certify (layout := fields) (reads := readIds) (writes := writeIds)
    deployed entries (by decide +kernel) queries updates (by verify_projection fields)
    (fun _ h => h.1) (by intro s; change 1 ≤ EVM.modulus; decide) (fun _ _ => rfl)
    preserved bounded
theorem total : Timed.Total boot code creationPlan _root_.Count.init slots Safe router
    _root_.Count.methods groups ready :=
  certified.total (by decide +kernel)
end Hence.FixedRequest

namespace Hence.Request
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
theorem delivered : Delivery :=
  ⟨FixedModel.checked, _, _, _, _, _, FixedRequest.certified, FixedRequest.total,
    FixedRequest.certified.post FixedModel.checked (fun _ _ h => h.2.2.2)⟩
#print axioms delivered
end Hence.Request
