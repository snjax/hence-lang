-- Untrusted trace hints, generated from runtime bytes by backend/lift.py.
import FormalEVM.IR.Auto.Trace

namespace FormalEVM.ThreePool
open IR.Auto.WP

def reads : List Trace :=
  [(.next (.push 1 3) (.next (.push 1 4) (.next .input (.next (.binary .lt) (.next .iszero (.next (.push 1 56) (.branch 56 (.next (.push 1 4) (.next .input (.next .load (.next (.push 2 603) (.go 603 (.next .label .word)))))) .revert))))))),
   (.next (.push 1 3) (.next (.push 1 4) (.next .input (.next (.binary .lt) (.next .iszero (.next (.push 1 56) (.branch 56 (.next (.push 1 4) (.next .input (.next (.push 1 3) (.next (.binary .add) (.next .load (.next (.push 2 603) (.go 603 (.next .label .word)))))))) .revert))))))),
   (.next (.push 1 6) (.next .load (.next (.push 2 603) (.go 603 (.next .label .word))))),
   (.next (.push 1 7) (.next .load (.next (.push 2 603) (.go 603 (.next .label .word))))),
   (.next (.push 1 8) (.next .load (.next (.push 2 603) (.go 603 (.next .label .word))))),
   (.next (.push 1 10) (.next .load (.next (.push 2 603) (.go 603 (.next .label .word))))),
   (.next (.push 1 11) (.next .load (.next (.push 2 603) (.go 603 (.next .label .word))))),
   (.next (.push 1 12) (.next .load (.next (.push 2 603) (.go 603 (.next .label .word))))),
   (.next (.push 1 13) (.next .load (.next (.push 2 603) (.go 603 (.next .label .word))))),
   (.next (.push 1 14) (.next .load (.next (.push 2 603) (.go 603 (.next .label .word))))),
   (.next (.push 1 15) (.next .load (.next (.push 2 603) (.go 603 (.next .label .word))))),
   (.next (.push 1 16) (.next .load (.next (.push 2 603) (.go 603 (.next .label .word))))),
   (.next (.push 1 17) (.next .load (.next (.push 2 603) (.go 603 (.next .label .word))))),
   (.next (.push 1 18) (.next .load (.next (.push 2 603) (.go 603 (.next .label .word)))))]

end FormalEVM.ThreePool
