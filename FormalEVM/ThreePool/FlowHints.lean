-- Untrusted trace hints, generated from runtime bytes by backend/lift.py.
import FormalEVM.IR.Auto.Flow

namespace FormalEVM.ThreePool
open IR.Auto.FrameProof

def writes : List Flow :=
  [(.next (.push 1 8) (.next .load (.next .caller (.xor (.next (.push 1 56) (.branch 56 (.next .zero (.next (.push 1 14) (.store (.next (.push 2 608) (.go 608 (.next .label .done)))))) .revert)))))),
   (.next (.push 1 8) (.next .load (.next .caller (.xor (.next (.push 1 56) (.branch 56 (.next .zero (.next (.push 1 15) (.store (.next (.push 2 608) (.go 608 (.next .label .done)))))) .revert)))))),
   (.next (.push 1 8) (.next .load (.next .caller (.xor (.next (.push 1 56) (.branch 56 (.next (.push 1 20) (.next .load (.clock (.next (.binary .lt) (.next .iszero (.next (.push 1 56) (.branch 56 (.next (.push 1 1) (.next (.push 1 19) (.store (.next (.push 2 608) (.go 608 (.next .label .done)))))) .revert))))))) .revert)))))),
   (.next (.push 1 8) (.next .load (.next .caller (.xor (.next (.push 1 56) (.branch 56 (.next .zero (.next (.push 1 19) (.store (.next (.push 2 608) (.go 608 (.next .label .done)))))) .revert))))))]

end FormalEVM.ThreePool
