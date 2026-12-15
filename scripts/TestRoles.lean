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

-- Point the mint selector bucket at the call to issuer.owner().
example : Remote.checks ThreePool.roles
    [CurveLP.code, Token.code, Token.code, Token.code] = true := by native_decide
example : Remote.checks ThreePool.roles
    [CurveLP.code.set 14 72, Token.code, Token.code, Token.code] = false := by native_decide
end FormalEVM.TestRoles
