import FormalEVM.IR.Auto.Batch.ReadEstimates
import FormalEVM.ThreePool.Entry
import FormalEVM.ThreePool.RemoteBindings
import FormalEVM.ThreePool.RemoteHints
import FormalEVM.ThreePool.Roles
import FormalEVM.ThreePool.VirtualHints

/-! Re-run the generated Fixed proofs with the trace-preserving schedule,
then compute the numerical inputs to Calls.ReadEstimate.runs. -/
namespace TestReadEstimates
open FormalEVM EVM IR IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed FrameProof DSL.ThreePool ThreePool

set_option maxHeartbeats 8000000
set_option maxRecDepth 64000

private def traces : List Remote.Hint := [(true,surplusBody),(false,donationBody)]

example : TokenPeer.Effects coinMethods Token.code :=
  TokenPeer.effects (by decide +kernel)

private theorem funded : Calls.readRows code plan (Eventful.Ready remoteWords storage) storage
    (pick methods remoteRows) traces := by
  unfold traces
  apply Calls.readSchedule (indices := remoteRows) entries destinations allTags
  · verify_remote_paths
  replay_remote [surplusBody,donationBody,storage,remoteWords,DSL.ThreePool.Math.Triple.Fits,
    DSL.ThreePool.Math.Triple.get,Pool.surplus,Pool.funds,Assets.read,Assets.balanceOf,each,commit]

private def table (client peer : Bytes) (ts := traces) :=
  Calls.readEstimates client plan methods remoteRows ts peer coinMethods

-- Display the inferred report, never the expected regression values.
#eval (table code Token.code).map fun rows =>
  rows.map fun b => (b.signature, b.methods.map (·.canonical), b.body, b.frame)

private def budgets : List Calls.ReadEstimate := [
    ⟨"admin_balances(uint256)", [Assets.balanceOf], 9298, 9505⟩,
    ⟨"donate_admin_fees()", List.replicate 3 Assets.balanceOf, 89833, 90134⟩]

private theorem measured : table code Token.code = some budgets := by native_decide

example : obligations (fun d b => ∃ t : Remote.Hint,
    Calls.ReadFunded code plan (Eventful.Ready remoteWords storage) storage d t.2 ∧
    Calls.priceRead plan coinMethods d.header t = some b)
    (pick methods remoteRows) budgets :=
  Calls.readEstimates_funded funded measured

-- Replace STATICCALL in the balance query helper, leaving the router intact.
private def tamper : Bytes → Bytes
  | 0x5a::0xfa::xs => 0x5a::0x00::xs
  | x::xs => x::tamper xs
  | [] => []

example : GatedBucket.check (tamper code) plan true = true ∧
    table (tamper code) Token.code = none := by native_decide

example : table code (Token.code.set 0 0xfe) = none ∧
    table code Token.code traces.tail = none ∧
    table code Token.code [(false,surplusBody),(false,donationBody)] = none := by
  native_decide

-- The LP getter is absent from the coin catalog even when the linked
-- mathematical kernels have a local price.
example : Calls.readEstimates code plan methods virtualRows [(true,virtualBody)]
    Token.code coinMethods = none := by native_decide

-- Probe the recognizer on other header orders, independent of pool paths.
private def read (h : DSL.Fixed.Header) (next : Remote.Trace) : Remote.Trace :=
  .op (.next (.push 4 (FixedEntry.tag h))) (.op (.next .zero) (.word 0 next))

private def allowance := TokenPeer.interface .allowance
private def hs := [Assets.balanceOf,allowance]
private def first := read allowance (.direct 7 true .reply)
private def second := read Assets.balanceOf (.invoke 7 42 .reply)

example : Calls.readHeaders hs (read allowance (.direct 7 true second)) none =
    some [allowance,Assets.balanceOf] ∧
    Calls.readHeaders hs (.branch 99 first second) none = none ∧
    Calls.readHeaders hs (read allowance (.mstore (.direct 7 true .reply))) none = none ∧
    Calls.readHeaders hs (read allowance (.direct 7 true (.invoke 7 42 .reply))) none = none := by
  native_decide

end TestReadEstimates
