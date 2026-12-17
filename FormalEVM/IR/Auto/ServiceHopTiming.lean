import FormalEVM.IR.Auto.ServiceHop
import FormalEVM.IR.Auto.ServiceTimedPath

/-! Cost of shared pre-price guards, whether entered directly or after a
    lookup. Checking the guard does not depend on budgets for the lookup. -/
namespace FormalEVM.IR.Auto.ServiceRoutes
open EVM World.Execution ServiceReplay

def timedShared (code : Bytes) (resume pricing reject : Nat) (tests : List Test) (fee : Nat) :=
  ∀ (d : Snapshot) (peer recipient : Nat) (m : Bytes),
    TimedPath code d ⟨resume,[peer,recipient],m⟩ (passesAt d peer tests)
      pricing reject [peer,recipient] fee m

end FormalEVM.IR.Auto.ServiceRoutes
