import Hence.Market.Layout
import Hence.Market.Code
import Hence.World.BoolReturn

/-! Concrete return-data checks at the external call sites of Market. -/
namespace Hence.Market.Guards
open World.Execution

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

theorem valid : 63 ∈ EVM.jumpdests code := by rw [destinations]; decide

theorem deny : Gate.Deny code 63 := ⟨rfl,rfl,rfl,rfl⟩

theorem balance : StaticRead.WordGuard code 1226 63 :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,valid,deny⟩,rfl,rfl⟩

theorem transfer : Transfer.Guard code 1427 63 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,valid,deny⟩

theorem factory : PeerCall.Guard code 1471 63 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,valid,deny⟩

theorem peerInput : PeerCall.Guard code Layout.peerInput 63 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,valid,deny⟩

theorem peerQuote : PeerCall.Guard code Layout.peerQuote 63 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,valid,deny⟩

theorem peerOutput : PeerCall.Guard code Layout.peerOutput 63 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,valid,deny⟩

end Hence.Market.Guards
