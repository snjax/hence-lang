-- Untrusted trace hints, generated from runtime bytes by backend/lift.py.
import FormalEVM.IR.Auto.Flow

namespace FormalEVM.ThreePool
open IR.Auto.FrameProof

def changes : List Flow :=
  [(.next (.push 1 8) (.next .load (.next .caller (.xor (.next (.push 1 56) (.branch 56 (.clock (.next (.push 1 14) (.next .load (.pre (.dup 1) (.next .iszero (.next (.push 1 56) (.branch 56 (.next (.binary .gt) (.next (.push 1 56) (.branch 56 (.next .zero (.next (.push 1 14) (.store (.next (.push 1 16) (.next .load (.pre (.dup 1) (.next (.push 1 6) (.store (.next .zero (.emit [.mstore, .next (.push 1 17), .next .load, .dup 1, .next (.push 1 7), .store, .next (.push 1 32), .mstore, .next (.push 32 85972166599512385458144279549717230448103149237144275119644825197546570552785), .next (.push 1 64), .next .zero, .log 1, .next (.push 2 610), .go 610, .next .label])))))))))) .revert))) .revert))))))) .revert)))))),
   (.next (.push 1 8) (.next .load (.next .caller (.xor (.next (.push 1 56) (.branch 56 (.clock (.next (.push 1 15) (.next .load (.pre (.dup 1) (.next .iszero (.next (.push 1 56) (.branch 56 (.next (.binary .gt) (.next (.push 1 56) (.branch 56 (.next .zero (.next (.push 1 15) (.store (.next (.push 1 18) (.next .load (.pre (.dup 1) (.next (.push 1 8) (.store (.next (.push 32 51283180832868621894495922083656662429319960536064970377801066541888431524716) (.next .zero (.next .zero (.emit [.log 2, .next (.push 2 610), .go 610, .next .label])))))))))))) .revert))) .revert))))))) .revert))))))]

end FormalEVM.ThreePool
