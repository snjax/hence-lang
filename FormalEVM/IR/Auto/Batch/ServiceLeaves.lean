import FormalEVM.IR.Auto.Batch.ServiceTrace
import FormalEVM.IR.Auto.Batch.LeafReplay
import FormalEVM.Token.Reads
import FormalEVM.DSL.Examples.Token

/-! Run the service model and each local provider against the same annotated
    execution, with a fresh book per instance even if the images coincide. -/
namespace FormalEVM.IR.Auto.Batch.ServiceTrace
open World ValueReplay

def withLeaves (images : Images) (p : DSL.Service.Program) (l : Layout)
    (initial : Balances) (txs : List Transaction) (models : List LeafReplay.Model) :
    Option (Nat × String) :=
  if models.isEmpty || !(0 :: models.map LeafReplay.Model.image).Nodup then
    some (0,"expected distinct service and leaf images")
  else withPeers images p l initial txs [] (fun t j frame books => do
    if t.deploy.isSome && t.value != 0 then throw "payable leaf deployment"
    LeafReplay.inspectFrame models t.deploy t.sender t.target t.input t.logs j frame books)
    (LeafReplay.missing models)

/-- All named accounts and allowance pairs, plus any further keys the DSL
    updates. Every persistent write is checked, including to other slots. -/
def token (image : Nat) (accounts : List Address) : LeafReplay.Model where
  image := image
  program := .contract DSL.Examples.Token
  slot
    | .field "balance" a => some (Token.balanceSlot a)
    | .relation "limit" a b => some (Token.allowanceSlot a b)
    | _ => none
  observed := accounts.flatMap fun a =>
    .field "balance" a.val :: accounts.map fun b => .relation "limit" a.val b.val

end FormalEVM.IR.Auto.Batch.ServiceTrace
