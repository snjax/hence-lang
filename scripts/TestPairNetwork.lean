import FormalEVM.IR.Auto.Batch.PairNetwork
import FormalEVM.DSL.Fixed.Balances

open FormalEVM EVM DSL.Fixed DSL.Fixed.Concise IR IR.Auto Batch World.Execution
set_option linter.unusedVariables false

contract Permissions (s, msg) {
  state grants : Nat[address,address]
  view allowance(owner : address, spender : address) : uint256 =>
    s.grants owner spender
  external approve(spender : address, n : uint256) =>
    update s { grants[msg.sender,spender] = n }
  external transferFrom(owner : address, dst : address, n : uint256) =>
    update s { grants[owner, msg.sender] -= n unless max }
}

namespace Permissions
def frame (caller : Nat) (tag : Nat) (args : List Nat) : World.Frame :=
  (PairScope.probe ⟨⟨caller % 2^160, Nat.mod_lt _ (by decide)⟩, 0, write 4 tag ++ args.flatMap (write 32)⟩).frame

def grant := frame 41 0x095ea7b3 [42, 100]
def spend := frame 42 0x23b872dd [41, 55, 25]
def read := frame 55 0xdd62ed3e [42, 41]
def rejected := [frame 42 0x23b872dd [41, 55], frame 41 0x095ea7b3 [2^160, 1],
  {grant with value := 1}, frame 42 0xdd62ed3e [41, 2^160], frame 42 0xdeadbeef [41, 55]]

def touched := PairNetwork.keys methods [0] [1,2] ([grant, spend, read] ++ rejected)
#guard touched == [(41,42), (41,42), (42,41)]
#guard PairScope.check (fun k => LP.limit k.1 k.2) touched
#guard !(PairScope.check (fun _ => 7) touched)
#print axioms PairNetwork.deployments
end Permissions
