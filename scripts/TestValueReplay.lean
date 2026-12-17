import FormalEVM.IR.Auto.Batch.ValueReplay

/-! Run with lake env lean --trust=0 scripts/TestValueReplay.lean. -/
namespace TestValueReplay
open FormalEVM FormalEVM.World FormalEVM.IR.Auto.Batch.ValueReplay

-- A transfer between EOAs pays intrinsic gas. Changing price requires a new receipt.
def budgets : Balances := [(20,2000000),(21,0)]
def deposit : Transaction := ⟨none, 20, 21, [], 50000, 21000, 2100000000, .returned [],
  [], [], 110, 10, [(20,1789890),(21,110)],[]⟩
def cheaper := {deposit with price := 1, balances := [(20,1978890),(21,110)]}
#guard firstFailure [] budgets [deposit] == none
#guard firstFailure [] budgets [cheaper] == none
#guard (firstFailure [] budgets [{deposit with price := 1}]).isSome
#guard (firstFailure [] budgets [{deposit with used := 20999}]).isSome
#guard (firstFailure [] budgets [{deposit with balances := [(20,1789890),(21,111)]}]).isSome
#guard (firstFailure [] budgets [{deposit with balances := [(20,1789890)]}]).isSome
#guard (firstFailure [] budgets [{deposit with balances := [(20,1789890),(20,1789890)]}]).isSome
#guard (firstFailure [] budgets [{deposit with value := 0}]).isSome
#guard (firstFailure [] budgets [{deposit with result := .reverted []}]).isSome
#guard (firstFailure [] budgets [{deposit with logs := [⟨20,[],[]⟩]}]).isSome
#guard (firstFailure [] budgets [{deposit with limit := 300000}]).isSome
#guard (firstFailure [] budgets [{deposit with children := [⟨.call 1,21,20,[],.returned [],2300,0,1⟩]}]).isSome
#guard (firstFailure [] budgets [deposit,deposit]).isSome
#guard (firstFailure [] (budgets ++ [(21,0)]) [deposit]).isSome

-- Install a contract that sends seven wei with a stipend, then reverts.
-- The attempted transfer stays observable. Only the outer gas charge survives.
def runtime : Bytes := [0x5f,0x5f,0x5f,0x5f,0x60,7,0x60,22,0x5f,0xf1,0x50,0x5f,0x5f,0xfd]
def boot : Bytes := [0x6d] ++ runtime ++ [0x5f,0x52,0x60,14,0x60,18,0xf3]
def deploy : Transaction := ⟨some 0, 20, 21, [], 100000, 56171, 1, .returned runtime,
  [], [], 0, 1, [(20,1943829),(21,0),(22,1)],[]⟩
def payment : Child := ⟨.call 7, 21, 22, [], .returned [], 2300, 0,1⟩
def rollback : Transaction := ⟨none, 20, 21, [], 50000, 30322, 2, .reverted [],
  [], [payment], 7, 1, [(20,1913507),(21,0),(22,1)],[]⟩
def replay (t : Transaction) :=
  firstFailure [(boot, runtime)] (budgets ++ [(22,1)]) [deploy,t]
#guard replay rollback == none
#guard (replay {rollback with children := [{payment with depth := 2}]}).isSome
#guard (replay {rollback with children := []}).isSome
#guard (replay {rollback with children := [{payment with used := 1}]}).isSome
#guard (replay {rollback with children := [{payment with limit := 2299}]}).isSome
#guard (replay {rollback with children := [{payment with kind := .call 6}]}).isSome
#guard (replay {rollback with balances := [(20,1913500),(21,0),(22,8)]}).isSome
#guard (replay {rollback with balances := [(20,1913500),(21,7),(22,1)]}).isSome

end TestValueReplay
