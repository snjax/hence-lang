import FormalEVM.Proof.Inventory.Project
import FormalEVM.Proof.Inventory.Short

namespace FormalEVM.Proof.Inventory
open EVM DSL.Inventory

theorem sized {d : Scheme} {raw : List Nat} {creation runtime : Bytes}
    {slot : String → Nat} {table : Split} (src : Translation raw d)
    (l : Layout d slot) (boot : Boot.checked d slot creation runtime = true)
    (methods : table.check d runtime (Short.body slot) = true) :
    Certified raw d (direct d slot) creation runtime :=
  certify src (directBoot src.valid l boot)
    (Split.compile methods fun m i accepted _ => Short.handler src.valid l m i accepted)
    (refreshDirect d slot) (fun _ _ h => h.2.1)

end FormalEVM.Proof.Inventory
