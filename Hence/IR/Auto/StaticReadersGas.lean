import Hence.IR.Auto.MigrationReaderGas
import Hence.IR.Auto.StaticReaders

namespace Hence.IR.Auto
open World World.Execution Proof Proof.Account Migration Migration.Reader

def StaticFunded (readers : List Reader) (fees fees' : Fees) (schedule : List (List (String × Nat × Nat)))
    (sender : Address) (nonce : Nat) (target : Address)
    (deploy code : Bytes) (admin firstAddr secondAddr : Address) (cap : Nat)
    (l l' : Layout) (p : Plan) (abi behavior u v : Bool)
    (raw : List Nat) (init rt : Bytes) (raw' : List Nat) (init' rt' : Bytes) : Prop :=
  StaticReaders readers sender nonce target deploy code admin firstAddr secondAddr cap l l' p abi behavior u v
    raw init rt raw' init' rt' ∧
  ReaderFunding readers fees fees' schedule target cap l l' u v raw init rt raw' init' rt'

theorem StaticDeployment.withFunding {sender nonce target deploy code admin firstAddr secondAddr cap
    l l' p abi behavior u v raw init rt raw' init' rt' a b readers fees fees' schedule}
    (cert : StaticDeployment (some (sender,nonce,target)) deploy code admin firstAddr secondAddr cap l l'
      p abi behavior u v raw init rt raw' init' rt')
    (old : Version raw a l init rt u) (new : Version raw' b l' init' rt' v)
    (first : Routed a l rt (Costed a l rt fees)) (second : Routed b l' rt' (Costed b l' rt' fees'))
    (quoted : schedule = readers.map (quoteReader fees fees'))
    (clients : ∀ r ∈ readers, Reader.Checked r target a b) :
    StaticFunded readers fees fees' schedule sender nonce target deploy code admin firstAddr secondAddr cap
      l l' p abi behavior u v raw init rt raw' init' rt' := by
  obtain ⟨_,_,_,_,_,_,_,launch⟩ := cert.2
  exact ⟨cert.withReaders old new clients,ReaderFunding.checked launch.1.1 old new first second quoted clients⟩

end Hence.IR.Auto
