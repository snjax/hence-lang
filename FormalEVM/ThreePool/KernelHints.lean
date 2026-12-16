-- Generated from linked subroutines by backend/lift_kernel.py.
import FormalEVM.IR.Auto.QueryLink
import FormalEVM.IR.Auto.ActionTable
import FormalEVM.ThreePool.Math.Kernel
import FormalEVM.ThreePool.Math.Limits
import FormalEVM.ThreePool.Solvers

namespace FormalEVM.ThreePool
open IR.Auto.FrameProof

def amplifier : Kernel where
  code := code
  pc := 7263
  reject := 56
  arity := 5
  reserve := 25
  apply := fun
    | [x0,x1,x2,x3,x4] => DSL.ThreePool.Math.ramp x0 x1 x2 x3 x4
    | _ => none
  limit := some (Math.limitRamp 7279 7327 56).val
  certified := by
    intro i m tail ret args target room size words _
    rcases args with _|⟨x0,_|⟨x1,_|⟨x2,_|⟨x3,_|⟨x4,_|⟨_,_⟩⟩⟩⟩⟩⟩ <;> try (simp at size; done)
    exact ⟨_,KernelBudget.known ((Math.limitRamp 7279 7327 56).property x0 x1 x2 x3 x4),Math.runRamp checkTime target room words⟩

def invariantD : Kernel :=
  FormalEVM.ThreePool.Math.invariantKernel (c := code)
    (pc := 7908) (start := 7941) (reject := 56)
    (FormalEVM.ThreePool.Math.Auto.valid invUpdate) checkInv
    (some (FormalEVM.ThreePool.Math.limitD invUpdate 7908 7941 56))

def solveY : Kernel :=
  FormalEVM.ThreePool.Math.reserveKernel (c := code)
    (pc := 8260) (reject := 56)
    (FormalEVM.ThreePool.Math.Auto.valid outUpdate) checkOut
    (some (FormalEVM.ThreePool.Math.limitY outUpdate 8260 56))

def ampReads : List Query.Trace :=
  [(.next (.push 2 601) (.clock (.next (.push 1 13) (.next .load (.next (.push 1 12) (.next .load (.next (.push 1 11) (.next .load (.next (.push 1 10) (.next .load (.next (.push 2 7263) (.go 7263 (.invoke amplifier 601 (.next .label .word))))))))))))))]

def ampStops : List Flow :=
  [(.next (.push 1 8) (.next .load (.next .caller (.xor (.next (.push 1 56) (.branch 56 (.next (.push 2 1099) (.next (.push 2 856) (.go 856 (.next .label (.clock (.next (.push 1 13) (.next .load (.next (.push 1 12) (.next .load (.next (.push 1 11) (.next .load (.next (.push 1 10) (.next .load (.next (.push 2 7263) (.go 7263 (.invoke amplifier 1099 (.next .label (.pre (.dup 1) (.next (.push 1 10) (.store (.pre (.dup 1) (.next (.push 1 11) (.store (.next .zero (.emit [.mstore, .clock, .dup 1, .next (.push 1 12), .store, .dup 1, .next (.push 1 13), .store, .next (.push 1 32), .mstore, .next (.push 32 32061536057235981536404755560481558081396151043422944805836495122164717984056), .next (.push 1 64), .next .zero, .log 1, .next (.push 2 608), .go 608, .next .label]))))))))))))))))))))))))) .revert))))))]

def ampChanges : List Flow :=
  [(.next (.push 1 8) (.next .load (.next .caller (.xor (.next (.push 1 56) (.branch 56 (.next (.push 3 86400) (.next (.push 1 12) (.next .load (.calc .add 56 (.clock (.next (.binary .lt) (.next (.push 1 56) (.branch 56 (.next (.push 3 86400) (.clock (.calc .add 56 (.next (.push 1 36) (.next .input (.next (.binary .lt) (.next (.push 1 56) (.branch 56 (.next (.push 1 4) (.next .input (.next .iszero (.next (.push 1 56) (.branch 56 (.next (.push 3 1000000) (.next (.push 1 4) (.next .input (.next (.binary .lt) (.next .iszero (.next (.push 1 56) (.branch 56 (.next (.push 2 963) (.next (.push 2 856) (.go 856 (.next .label (.clock (.next (.push 1 13) (.next .load (.next (.push 1 12) (.next .load (.next (.push 1 11) (.next .load (.next (.push 1 10) (.next .load (.next (.push 2 7263) (.go 7263 (.invoke amplifier 963 (.next .label (.pre (.dup 1) (.next (.push 1 4) (.next .input (.pre (.dup 2) (.pre (.dup 2) (.next (.binary .lt) (.next (.push 2 976) (.branch 976 (.pre (.swap 1) (.next .label (.next (.push 1 10) (.calc .mul 56 (.pre (.swap 1) (.next (.binary .gt) (.next (.push 1 56) (.branch 56 (.pre (.dup 1) (.next (.push 1 10) (.store (.next .zero (.emit [.mstore, .next (.push 1 4), .next .input, .dup 1, .next (.push 1 11), .store, .next (.push 1 32), .mstore, .clock, .dup 1, .next (.push 1 12), .store, .next (.push 1 64), .mstore, .next (.push 1 36), .next .input, .dup 1, .next (.push 1 13), .store, .next (.push 1 96), .mstore, .next (.push 32 73598226897349203996587124523537723288134027587273360059022185808395684266580), .next (.push 1 128), .next .zero, .log 1, .next (.push 2 608), .go 608, .next .label]))))) .revert)))))))) (.next .label (.next (.push 1 10) (.calc .mul 56 (.pre (.swap 1) (.next (.binary .gt) (.next (.push 1 56) (.branch 56 (.pre (.dup 1) (.next (.push 1 10) (.store (.next .zero (.emit [.mstore, .next (.push 1 4), .next .input, .dup 1, .next (.push 1 11), .store, .next (.push 1 32), .mstore, .clock, .dup 1, .next (.push 1 12), .store, .next (.push 1 64), .mstore, .next (.push 1 36), .next .input, .dup 1, .next (.push 1 13), .store, .next (.push 1 96), .mstore, .next (.push 32 73598226897349203996587124523537723288134027587273360059022185808395684266580), .next (.push 1 128), .next .zero, .log 1, .next (.push 2 608), .go 608, .next .label]))))) .revert)))))))))))))))))))))))))))))))) .revert))))))) .revert))))) .revert)))))))) .revert)))))))) .revert))))))]

end FormalEVM.ThreePool
