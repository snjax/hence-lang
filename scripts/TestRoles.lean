import FormalEVM.IR.Auto.Batch.RoleNetwork
import FormalEVM.World.CodeDirect
import FormalEVM.ThreePool.Code
import FormalEVM.ThreePool.Roles
import FormalEVM.IR.Auto.Batch.RoleABI
import FormalEVM.CurveLP.Code
import FormalEVM.DSL.CurveLP
import FormalEVM.Token.Image

namespace FormalEVM.TestRoles
open DSL.Fixed DSL.ThreePool IR.Auto.FrameProof
set_option maxRecDepth 32000
set_option maxHeartbeats 3500000

-- Same set of destinations and headers. Only the association differs,
-- and the offending request is reachable only after a malformed reply.
def targets (s : Nat) := [s, s + 1]
def good := [[Assets.totalSupply], [Assets.balanceOf]]
def bad := [[Assets.totalSupply, Assets.balanceOf], []]
def conditional : List (Endpoint Nat) :=
  [query "shares" [] .uint fun s _ =>
    .call ⟨s,Assets.totalSupply,[]⟩ fun
      | .malformed => Assets.read ⟨s+1,Assets.balanceOf,[42]⟩
      | _ => .fail]

example : Routes good targets conditional := by
  verify_routes conditional with targets and good [Assets.read]

example : True := by
  fail_if_success
    have wrong : Routes bad targets conditional := by
      verify_routes conditional with targets and bad [Assets.read]
  trivial

def table : Remote.Images := fun a => if a.val = 60 then [1] else [2]
example : Remote.pins table [60,30,40,50] [[1],[2],[2],[2]] = true := by decide +kernel
example : Remote.pins table [60,30] [[2],[1]] = false := by decide +kernel
example : Remote.pins table [60,30] [[1]] = false := by decide +kernel
example : Remote.pins table [60] [[1],[2]] = false := by decide +kernel
example : Remote.pins table [60,60] [[1],[2]] = false := by decide +kernel
example : Remote.pins table [60,9] [[1],[2]] = false := by decide +kernel
example : Remote.pins table [60,2^160] [[1],[2]] = false := by decide +kernel
example : Remote.pins (fun a => if a.val = 60 then [3] else table a)
    [60,30] [[1],[2]] = false := by decide +kernel

example : exportsAll DSL.CurveLP.program.abi ThreePool.lpMethods = true := by decide +kernel
example : exportsAll DSL.CurveLP.program.abi [{ Assets.issue with «view» := true }] = false :=
  by decide +kernel
example : exportsAll DSL.CurveLP.program.abi [{ Assets.redeem with outputs := [] }] = false :=
  by decide +kernel
example : staticHeader ⟨"transfer",[.uint8],.bool,.nonpayable⟩ = none := by decide +kernel
example : staticHeader ⟨"transfer",[.address],.string,.view⟩ = none := by decide +kernel

-- The coin is a leaf. The LP token also has a path to issuer.owner(),
-- so only its selected methods can be certified by this check.
example : World.Execution.Coverage.localOnly Token.code = true := by native_decide
example : World.Execution.Coverage.localOnly CurveLP.code = false := by native_decide

-- A cyclic peer exhausts finite gas. It is modeled even though bounded
-- selector exploration cannot finish. Supply is not a proof of ABI success.
def cycle : EVM.Bytes := [0x5b,0x5f,0x56]
example : Remote.Local.checkMethods ThreePool.coinMethods cycle = false := by decide +kernel
example : Remote.Supplies good [cycle, cycle] := Remote.suppliesOfChecks (by decide +kernel)
example : Remote.checks good [cycle, [0xfa]] = false := by decide +kernel

example : Remote.Supplies ThreePool.roles [CurveLP.code, Token.code, Token.code, Token.code] :=
  Remote.suppliesOfChecks (by native_decide)
-- Point the mint selector bucket at the call to issuer.owner().
example : Remote.checks ThreePool.roles
    [CurveLP.code.set 14 72, Token.code, Token.code, Token.code] = false := by native_decide
-- Literal-address closure cannot follow a target loaded from storage.
-- Whole-image support and the routed role proof cover the same code.
def peers := [CurveLP.code, Token.code, Token.code, Token.code]
example : World.Execution.Coverage.Direct.checks [60,30,40,50,70] ThreePool.code = false :=
  by native_decide
example : World.Execution.Coverage.Direct.checks [60,30,40,50,70] CurveLP.code = false :=
  by native_decide
example : Remote.networkChecks ThreePool.code ThreePool.roles peers = true := by native_decide
example : Remote.networkChecks ThreePool.code ThreePool.roles
    (peers.set 0 (CurveLP.code.set 14 72)) = false := by native_decide
-- Unreachable unsupported instructions still disqualify either image.
example : Remote.networkChecks (ThreePool.code ++ [0x5b,0xaa]) ThreePool.roles peers = false :=
  by native_decide
example : Remote.networkChecks ThreePool.code ThreePool.roles
    (peers.set 0 (CurveLP.code ++ [0x5b,0xaa])) = false := by native_decide
example : Remote.networkChecks [0] good [cycle,cycle] = true := by decide +kernel
end FormalEVM.TestRoles
