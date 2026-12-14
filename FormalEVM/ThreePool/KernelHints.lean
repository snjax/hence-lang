-- Generated from linked subroutines by backend/lift_kernel.py.
import FormalEVM.IR.Auto.QueryLink
import FormalEVM.IR.Auto.ActionTable
import FormalEVM.ThreePool.Solvers

namespace FormalEVM.ThreePool
open IR.Auto.FrameProof

def amplifier : Kernel where
  code := code
  pc := 7296
  reject := 56
  arity := 5
  reserve := 25
  apply := fun
    | [x0,x1,x2,x3,x4] => DSL.ThreePool.Math.ramp x0 x1 x2 x3 x4
    | _ => none
  certified := by
    intro i m tail ret args target room size words
    rcases args with _|⟨x0,_|⟨x1,_|⟨x2,_|⟨x3,_|⟨x4,_|⟨_,_⟩⟩⟩⟩⟩⟩ <;> try (simp at size; done)
    exact ⟨_,Math.runRamp checkTime target room words⟩

def ampReads : List Query.Trace :=
  [(.next (.push 2 603) (.clock (.next (.push 1 13) (.next .load (.next (.push 1 12) (.next .load (.next (.push 1 11) (.next .load (.next (.push 1 10) (.next .load (.next (.push 2 7296) (.go 7296 (.invoke amplifier 603 (.next .label .word))))))))))))))]

def ampStops : List Flow :=
  [(.next (.push 1 8) (.next .load (.next .caller (.xor (.next (.push 1 56) (.branch 56 (.next (.push 2 1132) (.next (.push 2 858) (.go 858 (.next .label (.clock (.next (.push 1 13) (.next .load (.next (.push 1 12) (.next .load (.next (.push 1 11) (.next .load (.next (.push 1 10) (.next .load (.next (.push 2 7296) (.go 7296 (.invoke amplifier 1132 (.next .label (.pre (.dup 1) (.next (.push 1 10) (.store (.pre (.dup 1) (.next (.push 1 11) (.store (.next .zero (.emit [.mstore, .clock, .dup 1, .next (.push 1 12), .store, .dup 1, .next (.push 1 13), .store, .next (.push 1 32), .mstore, .next (.push 32 32061536057235981536404755560481558081396151043422944805836495122164717984056), .next (.push 1 64), .next .zero, .log 1, .next (.push 2 610), .go 610, .next .label]))))))))))))))))))))))))) .revert))))))]

end FormalEVM.ThreePool
