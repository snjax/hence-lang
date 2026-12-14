import token.Keccak

-- Numeric ABI identities used by the universal proofs, checked separately
-- against the ABI imported from the reference contract. Only the closed
-- Keccak evaluations below require Lean's native evaluator.
namespace Fixed
open ABI.Token

theorem binding (d : Dispatch.Input) :
    Dispatch.erc20.plan.ms.map (fun m => parse d m.sel) =
      [.allowance (d.load 4) (d.load 36),.approve (d.load 4) (d.load 36),.balanceOf (d.load 4),
       .decimals,.name,.symbol,.totalSupply,.transfer (d.load 4) (d.load 36),
       .transferFrom (d.load 4) (d.load 36) (d.load 68)] := by rfl

theorem abi_shape :
    (Dispatch.erc20.api.methods.map (fun (a,args) => (a.kind,args,a.outputs))) =
      [("view",[.addr,.addr],["uint256"]), ("nonpayable",[.addr,.uint],["bool"]),
       ("view",[.addr],["uint256"]),("view",[],["uint8"]),("view",[],["string"]),
       ("view",[],["string"]),("view",[],["uint256"]),("nonpayable",[.addr,.uint],["bool"]),
       ("nonpayable",[.addr,.addr,.uint],["bool"])] ∧
    Transfer.indexed = [true,true,false] ∧ Approval.indexed = [true,true,false] ∧
    ERC20.transferError = some ERC20InsufficientBalance := by exact ⟨rfl,rfl,rfl,rfl⟩

def topic (x : ABI.Entry) := (Jaune.Bytes.keccak x.signature.toUTF8.data.toList).toNat
def sig4 (x : ABI.Entry) := topic x >>> 224

theorem events : [Transfer, Approval].map topic = [transferTopic,approvalTopic] := by native_decide
theorem errors :
    [ERC20InvalidSender,ERC20InvalidReceiver,ERC20InvalidApprover,ERC20InvalidSpender,
      ERC20InsufficientBalance,ERC20InsufficientAllowance].map sig4 =
    [invalidSender,invalidReceiver,invalidApprover,invalidSpender,insufficientBalance,insufficientAllowance] := by native_decide

theorem method_ids :
    [allowance,approve,balanceOf,decimals,name,symbol,totalSupply,transfer,transferFrom].map sig4 =
      Dispatch.erc20.plan.ms.map Dispatch.Method.sel := by native_decide

-- Non-vacuity of the collision check, including account zero.
theorem sample_layout : layoutOK keccak [0,1,2,3] = true := by native_decide
theorem collapsed_layout : layoutOK (fun _ _ => 0) [1,2] = false := by decide +kernel

#print axioms binding
#print axioms abi_shape
#print axioms method_ids
#print axioms events
#print axioms errors
#print axioms sample_layout
end Fixed
