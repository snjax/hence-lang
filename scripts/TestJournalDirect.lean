import FormalEVM.IR.Auto.Batch.JournalDirect

/-! Request admission does not consume responses. The local-only exception
    for a tagged peer must not extend to that peer's external methods. -/
namespace FormalEVM.TestJournalDirect
open World World.Execution IR.Auto IR.Auto.Batch ServiceReplay JournalReplay
open ProjectReplay (Root Book)

def roots : List Root := [⟨12,[],none⟩, ⟨13,[],some [0x18160ddd]⟩]
def pool := call 90 11 [0xff] 0 5 false
def coin := call 90 12 [] 100 6 true
def tagged := call 90 13 [0x18,0x16,0x0d,0xdd] 10000 7 true

#guard requests roots 11 [pool,coin,tagged,pool]
#guard requests roots 11 [{pool with opening := none, frame := {pool.frame with readOnly := true}}]
#guard !requests roots 11 [pool,{coin with fee := some 0}]
#guard !requests roots 11 [{pool with frame := {pool.frame with value := 1}}]
#guard !requests roots 11 [{pool with frame := {pool.frame with codeAt := 12}}]
#guard !requests roots 11 [coin,call 90 14 [] 0 0 true]
#guard !requests roots 11 [call 90 13 [] 10000 7 false]
#guard !requests roots 11 [{tagged with frame := {tagged.frame with data := [0x18,0x16,0x0d,0xdc]}}]

-- No ABI assumptions for a direct client call, including short calldata,
-- insufficient gas, discarded attempts and arbitrary senders.
example (client sender : Address) (data : EVM.Bytes) (gas : Nat) (keep : Bool)
    (rs : List Root) (t : Fin EVM.modulus) :
    requests rs client [call sender client data gas t keep] = true := by
  simp [requests,call]

-- No execution, deployment or collision freedom may be inferred from
-- syntax alone. Explain an actual domain failure only on reached frames.
example (qs : List RecordedCall) (lp : List Address) (coins : List Book) :
    ledgerKeys lp coins qs = true ∨ Collision lp coins qs := by
  fail_if_success exact .inr (collision rfl)
  cases ok : ledgerKeys lp coins qs
  · exact .inr (collision ok)
  · exact .inl rfl

example (k : Keys) (xs : List Request) (ok : Eligible none k xs) : False := by
  cases ok.installed

end FormalEVM.TestJournalDirect
