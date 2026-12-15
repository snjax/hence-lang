import FormalEVM.IR.Auto.Remote.Local.Selectors
import FormalEVM.ThreePool.Peers
import FormalEVM.ThreePool.Code
import FormalEVM.Token.Image
import FormalEVM.CurveLP.Code

/-!
The examples below using the real images explicitly trust Lean's native
evaluator. Only these test instances depend on native_decide. For a kernel
replay replace each use of that tactic below with `decide +kernel`.
All generic validators and the history theorem remain kernel-checked.
-/
namespace FormalEVM.TestLocalMethods
open IR.Auto.FrameProof.Remote Local
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

section
open DSL.Fixed DSL.ThreePool

-- A second method is required only after a malformed reply.
def fallback : List (Endpoint Nat) :=
  [query "shares" [] .uint fun s _ =>
    .call ⟨s,Assets.totalSupply,[]⟩ fun
      | .malformed => Assets.read ⟨s,Assets.balanceOf,[42]⟩
      | _ => .fail]
def pin (s : Nat) := [s]
def complete := [Assets.totalSupply, Assets.balanceOf]
def partialList := [Assets.totalSupply]

example : FixedPeers pin fallback ∧ Interfaces complete fallback := by
  verify_interfaces fallback with pin and complete [Assets.read] []

example : True := by
  fail_if_success
    have missing : FixedPeers pin fallback ∧ Interfaces partialList fallback := by
      verify_interfaces fallback with pin and partialList [Assets.read] []
  trivial
end

-- Minimal indexed dispatcher. Index zero terminates locally. Every other
-- bucket takes an unsupported path. Validation must follow actual bytes.
def demo : EVM.Bytes :=
  [0x5f,0x35,0x60,0xe0,0x1c,0x7f,24] ++ List.replicate 31 25 ++
  [0x81,0x60,27,0x1c,0x1a,0x60,1,0x1b,0x56,0,0x5b,0,0x5b,0xfa]

example : Local.check demo = false := by decide +kernel
example : checkTags [0] demo = true := by decide +kernel
example : checkTags [0,2^27] demo = false := by decide +kernel
example : checkTags [0] (demo.set 6 25) = false := by decide +kernel
example : checkTags [0] (demo.set 6 0) = false := by decide +kernel
example : checkTags [0] (demo.set 2 0x00) = false := by decide +kernel
example : checkTags [0] demo 1 = false := by decide +kernel

-- The LP's set_name(string,string) queries issuer.owner(). Its storage
-- can name an unsupported peer. This prevents an all-input local proof.
example : Local.check CurveLP.code = false := by native_decide
example : checkTags [0xe1430e06] CurveLP.code = false := by native_decide
-- Move the mint bucket to the real set_name path without changing the DSL.
example : checkTags [0x40c10f19] (CurveLP.code.set 14 72) = false := by native_decide

-- Both exact runtime images, six signatures verified against the DSL.
-- This models even reverts (e.g. sending mint to a fixed-supply token).
def peers : Images := fun a => if a = 60 then CurveLP.code else Token.code

def start :=
  DSL.ThreePool.init.init ⟨100,200,0⟩ [100,30,40,50,60,200,4000000,0]

theorem actual : ∀ s, start = .done s →
    InterfacesOn ThreePool.peerMethods (fun b => if b = 200 then ThreePool.code else peers b)
      (ThreePool.peerAddresses s) :=
  fromMethodBytes (codes := [CurveLP.code,Token.code]) (limit := 256) (by native_decide)

#print axioms actual
#print axioms ThreePool.peerRequirements
end FormalEVM.TestLocalMethods
