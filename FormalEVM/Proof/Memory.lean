import FormalEVM.Proof.Blocks
import FormalEVM.Proof.MemOps

namespace FormalEVM.EVM

theorem Storage.across {code : Bytes} {i : Input} {e : Storage.Env} {s t u : Storage.State}
    {a b c : Frame} {gas cost : Nat}
    (p : Storage.Plain code i e a s gas b t) (le : gas ≤ cost)
    (q : Storage.Plain code i e b t (cost-gas) c u) : Storage.Plain code i e a s cost c u := by
  have branch := Storage.join p q
  rwa [Nat.add_sub_of_le le] at branch

end FormalEVM.EVM
