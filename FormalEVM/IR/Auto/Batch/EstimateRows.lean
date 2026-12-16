import FormalEVM.IR.Auto.ActionTable

namespace FormalEVM.IR.Auto.Batch.Timed.Calls
open DSL.Fixed FrameProof

/-- A table retains both the generator's exact trace and the corresponding
    proof. The two lists must match, and every trace must have a price. -/
def estimateRows {σ α β : Type} {ds : List (Endpoint σ)} {ts : List α}
    {meaning : Endpoint σ → α → Prop}
    (price : Header → α → Option β)
    (proof : obligations meaning ds ts) :
    Option {bs : List β // obligations (fun d b => ∃ tr, meaning d tr ∧
      price d.header tr = some b) ds bs} :=
  match ds, ts with
  | [], [] => some ⟨[],True.intro⟩
  | d::rest, tr::tail =>
    match eq : price d.header tr, estimateRows (ds:=rest) (ts:=tail) price proof.2 with
    | some b, some bs => some ⟨b::bs.val,⟨⟨tr,proof.1,eq⟩,bs.property⟩⟩
    | _, _ => none
  | _, _ => none

end FormalEVM.IR.Auto.Batch.Timed.Calls
