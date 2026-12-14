import FormalEVM.World.Surface
import FormalEVM.Flash.ClientModel

namespace FormalEVM.Flash.Client
open World World.Execution

theorem decoded {f : Frame} (yes : Authorized f) :
    Surface.Single DSL.Examples.FlashClient (Pure.input f) := by
  refine ⟨Examples.Flash.onFlash.method,⟨?_,yes.2.2.1,yes.2.1,yes.1.symm,?_⟩,?_⟩
  · rw [abi]
    exact List.mem_singleton_self _
  · have word (n : Nat) : EVM.read 32 (f.data.drop n) < 2^256 := EVM.read_lt 32 _
    change DSL.Signature.accepts ⟨"onFlash",[.uint,.uint],.bool,.nonpayable⟩
      [EVM.read 32 (f.data.drop 4),EVM.read 32 (f.data.drop 36)] = true
    simp [DSL.Signature.accepts,DSL.Ty.fits,word]
  · intro t h
    have mem := h.1
    rw [abi,List.mem_singleton] at mem
    exact mem.symm

theorem closedABI : Surface.Closed DSL.Examples.FlashClient code := by
  intro j f native installed bad
  exact blocked native installed (fun yes => bad (decoded yes))

end FormalEVM.Flash.Client
