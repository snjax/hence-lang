-- Generated from linked subroutines by backend/lift_kernel.py.
import FormalEVM.IR.Auto.QueryLink
import FormalEVM.IR.Auto.ActionTable
import FormalEVM.ThreePool.Math.Kernel
import FormalEVM.ThreePool.Solvers

namespace FormalEVM.ThreePool
open IR.Auto.FrameProof

def amplifier : Kernel where
  code := code
  pc := 7265
  reject := 56
  arity := 5
  reserve := 25
  apply := fun
    | [x0,x1,x2,x3,x4] => DSL.ThreePool.Math.ramp x0 x1 x2 x3 x4
    | _ => none
  certified := by
    intro i m tail ret args target room size words _
    rcases args with _|⟨x0,_|⟨x1,_|⟨x2,_|⟨x3,_|⟨x4,_|⟨_,_⟩⟩⟩⟩⟩⟩ <;> try (simp at size; done)
    exact ⟨_,Math.runRamp checkTime target room words⟩

def invariantD : Kernel :=
  FormalEVM.ThreePool.Math.invariantKernel (c := code)
    (pc := 7910) (start := 7943) (reject := 56)
    (FormalEVM.ThreePool.Math.Auto.valid invUpdate) checkInv

def solveY : Kernel :=
  FormalEVM.ThreePool.Math.reserveKernel (c := code)
    (pc := 8262) (reject := 56)
    (FormalEVM.ThreePool.Math.Auto.valid outUpdate) checkOut

def ampReads : List Query.Trace :=
  [(.next (.push 2 603) (.clock (.next (.push 1 13) (.next .load (.next (.push 1 12) (.next .load (.next (.push 1 11) (.next .load (.next (.push 1 10) (.next .load (.next (.push 2 7265) (.go 7265 (.invoke amplifier 603 (.next .label .word))))))))))))))]

def ampStops : List Flow :=
  [(.next (.push 1 8) (.next .load (.next .caller (.xor (.next (.push 1 56) (.branch 56 (.next (.push 2 1101) (.next (.push 2 858) (.go 858 (.next .label (.clock (.next (.push 1 13) (.next .load (.next (.push 1 12) (.next .load (.next (.push 1 11) (.next .load (.next (.push 1 10) (.next .load (.next (.push 2 7265) (.go 7265 (.invoke amplifier 1101 (.next .label (.pre (.dup 1) (.next (.push 1 10) (.store (.pre (.dup 1) (.next (.push 1 11) (.store (.next .zero (.emit [.mstore, .clock, .dup 1, .next (.push 1 12), .store, .dup 1, .next (.push 1 13), .store, .next (.push 1 32), .mstore, .next (.push 32 32061536057235981536404755560481558081396151043422944805836495122164717984056), .next (.push 1 64), .next .zero, .log 1, .next (.push 2 610), .go 610, .next .label]))))))))))))))))))))))))) .revert))))))]

def ampChanges : List Flow :=
  [(.next (.push 1 8) (.next .load (.next .caller (.xor (.next (.push 1 56) (.branch 56 (.next (.push 3 86400) (.next (.push 1 12) (.next .load (.calc .add 56 (.clock (.next (.binary .lt) (.next (.push 1 56) (.branch 56 (.next (.push 3 86400) (.clock (.calc .add 56 (.next (.push 1 36) (.next .input (.next (.binary .lt) (.next (.push 1 56) (.branch 56 (.next (.push 1 4) (.next .input (.next .iszero (.next (.push 1 56) (.branch 56 (.next (.push 3 1000000) (.next (.push 1 4) (.next .input (.next (.binary .lt) (.next .iszero (.next (.push 1 56) (.branch 56 (.next (.push 2 965) (.next (.push 2 858) (.go 858 (.next .label (.clock (.next (.push 1 13) (.next .load (.next (.push 1 12) (.next .load (.next (.push 1 11) (.next .load (.next (.push 1 10) (.next .load (.next (.push 2 7265) (.go 7265 (.invoke amplifier 965 (.next .label (.pre (.dup 1) (.next (.push 1 4) (.next .input (.pre (.dup 2) (.pre (.dup 2) (.next (.binary .lt) (.next (.push 2 978) (.branch 978 (.pre (.swap 1) (.next .label (.next (.push 1 10) (.calc .mul 56 (.pre (.swap 1) (.next (.binary .gt) (.next (.push 1 56) (.branch 56 (.pre (.dup 1) (.next (.push 1 10) (.store (.next .zero (.emit [.mstore, .next (.push 1 4), .next .input, .dup 1, .next (.push 1 11), .store, .next (.push 1 32), .mstore, .clock, .dup 1, .next (.push 1 12), .store, .next (.push 1 64), .mstore, .next (.push 1 36), .next .input, .dup 1, .next (.push 1 13), .store, .next (.push 1 96), .mstore, .next (.push 32 73598226897349203996587124523537723288134027587273360059022185808395684266580), .next (.push 1 128), .next .zero, .log 1, .next (.push 2 610), .go 610, .next .label]))))) .revert)))))))) (.next .label (.next (.push 1 10) (.calc .mul 56 (.pre (.swap 1) (.next (.binary .gt) (.next (.push 1 56) (.branch 56 (.pre (.dup 1) (.next (.push 1 10) (.store (.next .zero (.emit [.mstore, .next (.push 1 4), .next .input, .dup 1, .next (.push 1 11), .store, .next (.push 1 32), .mstore, .clock, .dup 1, .next (.push 1 12), .store, .next (.push 1 64), .mstore, .next (.push 1 36), .next .input, .dup 1, .next (.push 1 13), .store, .next (.push 1 96), .mstore, .next (.push 32 73598226897349203996587124523537723288134027587273360059022185808395684266580), .next (.push 1 128), .next .zero, .log 1, .next (.push 2 610), .go 610, .next .label]))))) .revert)))))))))))))))))))))))))))))))) .revert))))))) .revert))))) .revert)))))))) .revert)))))))) .revert))))))]

end FormalEVM.ThreePool
