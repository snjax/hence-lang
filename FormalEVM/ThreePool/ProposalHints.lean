-- Untrusted trace hints, generated from runtime bytes by backend/lift.py.
import FormalEVM.IR.Auto.Narrow

namespace FormalEVM.ThreePool
open IR.Auto.FrameProof.WidthGuard

def proposals : List Trace :=
  [⟨[], (.next (.push 1 8) (.next .load (.next .caller (.xor (.next (.push 1 56) (.branch 56 (.next (.push 1 14) (.next .load (.next (.push 1 56) (.branch 56 (.next (.push 3 259200) (.clock (.pre (.dup 2) (.next (.binary .add) (.pre (.swap 1) (.pre (.dup 2) (.next (.binary .lt) (.next (.push 1 56) (.branch 56 (.pre (.dup 1) (.next (.push 1 14) (.store (.next (.push 5 5000000000) (.next (.push 1 4) (.next .input (.next (.binary .gt) (.next (.push 1 56) (.branch 56 (.next (.push 5 10000000000) (.next (.push 1 36) (.next .input (.next (.binary .gt) (.next (.push 1 56) (.branch 56 (.next (.push 1 4) (.next .input (.pre (.dup 1) (.next (.push 1 16) (.store (.next .zero (.emit [.mstore, .next (.push 1 36), .next .input, .dup 1, .next (.push 1 17), .store, .next (.push 1 32), .mstore, .next (.push 32 24028718760248306023476155448019895353172714339455098474949862649868384935904), .next (.push 1 64), .next .zero, .log 2, .next (.push 2 610), .go 610, .next .label]))))))) .revert)))))) .revert))))))))) .revert))))))))) .revert)))) .revert))))))⟩,
   ⟨[⟨4,160⟩], (.next (.push 1 8) (.next .load (.next .caller (.xor (.next (.push 1 56) (.branch 56 (.next (.push 1 15) (.next .load (.next (.push 1 56) (.branch 56 (.next (.push 3 259200) (.clock (.pre (.dup 2) (.next (.binary .add) (.pre (.swap 1) (.pre (.dup 2) (.next (.binary .lt) (.next (.push 1 56) (.branch 56 (.pre (.dup 1) (.next (.push 1 15) (.store (.next (.push 1 4) (.next .input (.pre (.dup 1) (.next (.push 1 18) (.store (.pre (.swap 1) (.next (.push 32 10902575960037813815960884686028630674050713867057865201828657739293077190965) (.next .zero (.next .zero (.emit [.log 3, .next (.push 2 610), .go 610, .next .label]))))))))))))) .revert))))))))) .revert)))) .revert))))))⟩]

end FormalEVM.ThreePool
