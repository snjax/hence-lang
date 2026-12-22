import Hence.IR.Auto.MigrationReader
import Hence.IR.Auto.StaticDeployment
namespace Hence.IR.Auto
open World World.Execution Proof Proof.Account Migration

/-- Link the reader package to the CREATE address from the checked launch.
    Constructor arguments may differ across all three deployments. As in
    ProxyReaders, reader installation and Live remain explicit premises. -/
def StaticReaders (readers : List Reader) (sender : Address) (nonce : Nat) (target : Address)
    (deploy code : Bytes) (admin first second : Address) (cap : Nat)
    (l l' : Layout) (p : Plan) (abi behavior u v : Bool)
    (raw : List Nat) (init rt : Bytes) (raw' : List Nat) (init' rt' : Bytes) : Prop :=
  StaticDeployment (some (sender,nonce,target)) deploy code admin first second cap l l' p abi behavior u v
    raw init rt raw' init' rt' ∧
  ReaderLinks readers target code admin first second cap l l' u v raw init rt raw' init' rt'

theorem StaticDeployment.withReaders {sender nonce target deploy code admin first second cap
    l l' p abi behavior u v raw init rt raw' init' rt' a b readers}
    (cert : StaticDeployment (some (sender,nonce,target)) deploy code admin first second cap l l'
      p abi behavior u v raw init rt raw' init' rt')
    (old : Version raw a l init rt u) (new : Version raw' b l' init' rt' v)
    (clients : ∀ r ∈ readers, Reader.Checked r target a b) :
    StaticReaders readers sender nonce target deploy code admin first second cap l l' p abi behavior u v
      raw init rt raw' init' rt' := by
  obtain ⟨_,_,_,_,_,_,_,launch⟩ := cert.2
  exact ⟨cert,cert.1.withReaders launch.1.1 old new clients⟩

end Hence.IR.Auto
