import FormalEVM.IR.Auto.TextProvider
import FormalEVM.ThreePool.Owner
import FormalEVM.CurveLP.Text

namespace FormalEVM.ThreePool
open IR.Auto DSL.ThreePool
set_option maxRecDepth 64000
set_option maxHeartbeats 2400000

theorem poolOwner : Dynamic.GetterBinding code fields Pool.owner CurveLP.textSource.owner := by
  refine Dynamic.GetterBinding.ofTariff (tag := 0x8da5cb5b) (cap := 2324) ?_
    (IR.GatedBucket.installed entries.router) Owner.tariff ?_
  · decide +kernel
  · intro s st rep
    have row : ∃ slot, fields[4]? = some (Surface.scalar "owner" slot .address Pool.owner) :=
      ⟨_,rfl⟩
    obtain ⟨slot,h⟩ := row
    have width := (rep _ (List.mem_of_getElem? h) 0 (show 0 < 1 by decide)).2
    exact of_decide_eq_true width

def Rename (body lp : EVM.Bytes) :=
  CurveLP.textSource.Linked lp (CurveLP.Accepts .set_name) body fields Pool.owner

theorem rename : Rename code CurveLP.code := by
  have proof := CurveLP.installedText
  unfold CurveLP.InstalledText at proof
  exact proof.link poolOwner

end FormalEVM.ThreePool
