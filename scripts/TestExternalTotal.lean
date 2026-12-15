import FormalEVM.IR.Auto.ExternalLifetime
import FormalEVM.DSL.ThreePool.Contract
import FormalEVM.Certificates.Add

/-! Check the entire example table with one DSL traversal. No bytecode
assumption is needed to bound the targets. A separate proof supplies
a coverage certificate for the deployed addresses. -/
namespace FormalEVM.TestExternalTotal
open DSL.Fixed DSL.ThreePool
open IR.Auto.Coverage IR.Auto.FrameProof.Remote World World.Execution

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

def poolDependency (s : Pool) (r : Request) :=
  r.target ∈ [s.token,s.coins.x,s.coins.y,s.coins.z]

theorem targets : Dependencies poolDependency methods := by
  verify_requests methods with [poolDependency,Pool.supply,Pool.funds,Pool.pay,Pool.collect,Pool.issue,
    Pool.redeem,Pool.surplus,Pool.one,Pool.quote,each,allCoins,Assets.read,Assets.move,
    emit,commit,Math.Triple.get]

example {addr rt ready gs images calls}
    (cover : ∀ i ∈ calls, ∀ ⦃j a⦄, Online addr rt ready j a → j.ledger.code = images →
      ∀ req, poolDependency a req → Supported images i.frame.owner req) :
    SupportedSeries addr rt ready methods gs images calls :=
  SupportedSeries.ofDependencies targets cover

/-- A mixed read/write example with a second request after a bad reply. -/
def sum (a : Nat) : Request :=
  ⟨a,⟨"add",[.scalar .uint,.scalar .uint],[.scalar .uint],true⟩,[1,2]⟩

def fallback (a : Nat) : Flow Unit :=
  .call (sum 400) fun
    | .malformed => .call (sum a) fun _ => .done ()
    | _ => .done ()

def table : List (Endpoint Unit) :=
  [query "sum" [] .uint fun _ _ => Assets.read (sum 400),
   action "mixed" [] fun s _ => show Flow (Result Unit) from do
     let _ ← Assets.read (sum 400)
     Assets.move ⟨401,Assets.transfer,[42,1]⟩ false
     fallback 401
     return {state := s}]

def installed : Images := fun _ => Certificates.Add.rt

-- The pure add image can reject an unknown method. The certificate promises
-- a modeled receipt for all gas budgets, never acceptance of that method.
theorem registry : Registry installed [400,401] :=
  .cons (.pure (by decide) rfl Certificates.Add.runtime)
    (.cons (.pure (by decide) rfl Certificates.Add.runtime) .nil)

example {addr rt ready gs calls} :
    SupportedSeries addr rt ready table gs installed calls := by
  apply SupportedSeries.ofFixedPeers registry
  verify_requests table with [sum,Assets.read,Assets.move,fallback]

example : True := by
  fail_if_success
    have wrong : Dependencies (fun _ r => r.target = 400) table := by
      verify_requests table with [sum,Assets.read,Assets.move,fallback]
  trivial

-- COINBASE is outside the interpreter's supported fragment. It is not an
-- EVM revert and must never be accepted as a receipt.
def missing : Images := fun a => if a = 401 then [0x41] else Certificates.Add.rt
def journal : State :=
  {ledger := {state := {}, code := missing}, warm := fun _ => true, depth := 1}
def frame : World.Frame := ⟨401,401,200,0,calldata (sum 401),3000,true⟩

theorem absent : run journal frame = none := by rfl

theorem unsupported : ¬ Supported missing 200 (sum 401) := by
  intro h
  have site : Child missing 200 (sum 401) journal frame :=
    ⟨rfl, by decide, by decide, rfl, rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩
  obtain ⟨o,found⟩ := h site
  rw [absent] at found
  contradiction

example : ¬ Registry missing [400,401] :=
  fun h => unsupported ((h 401 (by simp)).supported rfl)

example : ¬ (fallback 401).Requests (Supported missing 200) :=
  fun h => unsupported (h.2 .malformed).1

#print axioms targets
#print axioms registry
#print axioms unsupported
#print axioms IR.Auto.Batch.Timed.Certified.totalWithPeers

end FormalEVM.TestExternalTotal
