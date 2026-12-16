import tests.FixedMintAfterCall
import FormalEVM.IR.Auto.Batch.AddressReads
import FormalEVM.IR.Auto.ActionTable

namespace TestInferAddressReads
open FormalEVM DSL.Fixed IR.Auto Batch FixedMintAfterCall
open scoped DSL.Fixed

def scalarSlots := address_prefix FixedMintAfterCall.State
def accountBase := address_field FixedMintAfterCall.State

def getters : List (Endpoint State) := api (s, msg) {
  view balanceOf(owner : address) : uint256 => s.balances owner
  view token() : address => s.token
  view totalSupply() : uint256 => s.total
  view shares(holder : address) : uint256 => pure (s.balances holder)
}

def invalid : List (Endpoint State) := api (s, msg) {
  view uintKey(k : uint256) : uint256 => s.balances k
  view wrongKey(_k : address) : uint256 => s.balances msg.sender
  view changed(k : address) : uint256 => s.balances k + 1
  view changedType(k : address) : address => s.balances k
  view guarded(k : address) : uint256 => do
    require (k < 256)
    return s.balances k
  view remote() : uint256 => readWord s.token "totalSupply" []
}
def allMethods := methods ++ getters ++ invalid
def ids := infer_address_read_rows allMethods using scalarSlots with_book accountBase
#guard ids == [1,2,3,4]
def fields := infer_address_reads (FrameProof.pick allMethods ids) using scalarSlots with_book accountBase
#guard fields.map (fun r => (r.name, r.slot, r.kind, r.count)) == [
  ("balanceOf", 2, .uint, some (2^160)), ("token", 0, .address, none),
  ("totalSupply", 1, .uint, none), ("shares", 2, .uint, some (2^160))]
#guard fields.map (fun r => (AddressReads.endpoint r).header.canonical) ==
  ["balanceOf(address)", "token()", "totalSupply()", "shares(address)"]
example : fields.map AddressReads.endpoint = FrameProof.pick allMethods ids := rfl

def fixture : State := ⟨37, 20, fun owner => if owner = 2^160-1 then 13 else 7⟩
def lookup (k : Nat) := (AddressReads.endpoint fields[0]).admit fixture ⟨18,19,20⟩ [k]
#guard (match lookup (2^160-1) with | .done r => r.values == [13] | _ => false)
#guard (match lookup 0 with | .done r => r.values == [7] | _ => false)
#guard (match lookup (2^160) with | .fail => true | _ => false)

-- Discovery skips unrelated methods, but an explicit subset is strict.
def moved (s : State) := [s.total, s.token]
def dup (s : State) := [s.token, s.token, s.total]
#guard (infer_address_reads getters using moved with_book accountBase).map (·.slot) == [2,1,0,2]
#guard (infer_address_read_rows getters using dup with_book accountBase) == [0,2,3]
#guard_msgs (drop info) in
#check_failure (infer_address_reads getters using dup with_book accountBase)
#guard_msgs (drop info) in
#check_failure (infer_address_reads (invalid.take 1) using scalarSlots with_book accountBase)
#guard_msgs (drop info) in
#check_failure (infer_address_reads ((invalid.drop 1).take 1) using scalarSlots with_book accountBase)
#guard_msgs (drop info) in
#check_failure (infer_address_reads ((invalid.drop 2).take 1) using scalarSlots with_book accountBase)
#guard_msgs (drop info) in
#check_failure (infer_address_reads ((invalid.drop 3).take 1) using scalarSlots with_book accountBase)
#guard_msgs (drop info) in
#check_failure (infer_address_reads ((invalid.drop 4).take 1) using scalarSlots with_book accountBase)
#guard_msgs (drop info) in
#check_failure (infer_address_reads ((invalid.drop 5).take 1) using scalarSlots with_book accountBase)

end TestInferAddressReads
