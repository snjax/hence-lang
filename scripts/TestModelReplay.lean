import FormalEVM.IR.Auto.Batch.ModelReplay
import FormalEVM.IR.Auto.Batch.PairObserved
import FormalEVM.IR.Auto.Batch.PairUpgradeBooks

/-! Cheap release check. Compare the same Cancun receipts to two different
DSL transitions. The runtime saves TIMESTAMP in slot zero. Gas includes the
transaction envelope and was measured with an empty access list on Anvil. -/
namespace TestModelReplay
open FormalEVM DSL.Fixed IR.Auto.Batch ProjectReplay

def code : EVM.Bytes := [0x42, 0x5f, 0x55, 0x00]
def images : Images :=
  [(EVM.write 29 0x6100213818341715600f575b5f5ffd5b61000461001d5f396100045ff3 ++ code, code)]

def deploy : Transaction :=
  ⟨some 0, 101, 202, [], 100000, 54324, 10, .returned code, [], [],[],[]⟩

def call : Transaction :=
  ⟨none, 101, 202, EVM.write 4 0x266cf109, 100000, 43168, 20, .returned [], [], [],[],[]⟩

def model (offset : Nat) : Model Nat where
  ctor := boot [] fun _ => .done 0
  methods := [action "record" [] fun _ msg => .done {state := msg.time + offset}]
  slots := fun n => [n]

#guard binds (model 0).ctor (fun _ => []) [] [deploy,call]
#guard firstDivergence images (model 0) [deploy,call] == none
#guard firstDivergence images (model 1) [deploy,call] == some (2,"DSL scalar slot 0 differs")
-- Observe a nonzero cell only after the call. A misplaced address book
-- must fail even if all scalar values match.
def indexed := withTables (model 0) (fun n _ => n) (fun _ _ _ => 0) [] [] [deploy,call]
#guard firstDivergence images indexed [deploy,call] == some (2,"DSL indexed slot 102 differs")
#guard firstDivergence images (model 0) [deploy,{call with used := 43169}] ==
  some (2,"call used 43168 gas")
#guard firstDivergence images (model 0) [deploy,{call with input := EVM.write 4 0x266cf108}] ==
  some (2,"DSL revert differs")

-- One 4300 charge on creation. On SSTORE the same list saves the
-- 2100 cold surcharge. The CREATE warm set cannot leak into a later call.
def warmed := {call with access := [(202,[0])], used := 45368}
def listed := {deploy with access := [(202,[0])], used := 58624}
#guard firstDivergence images (model 0) [listed,call] == none
#guard firstDivergence images (model 0) [listed,warmed] == none
#guard firstDivergence images (model 0) [deploy,{warmed with access := [(202,[1])]}] ==
  some (2,"call used 47468 gas")
#guard (firstFailure images [deploy,{warmed with access := [(202,[0,0])]}]).isSome
#guard (firstFailure images [{listed with access := []}]).isSome
#guard (firstFailure images [{listed with access := [(2^160,[0])]}]).isSome
#guard (firstFailure images [deploy,{warmed with access := [(202,[2^256])]}]).isSome

end TestModelReplay
