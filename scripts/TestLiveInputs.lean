import FormalEVM.Market.LiveInputs

namespace FormalEVM.Market.Replay.TestLiveInputs
open World World.Execution

private def journal (eth : Nat) : State :=
  {ledger := {state := {}, balance := fun _ => eth}}

private def call (sender : Address) (selector : Nat) (args : List Nat) : Frame :=
  ⟨9,9,sender,0,EVM.write 4 selector ++ args.flatMap (EVM.write 32),100000,false⟩

private def approval := call 7 0x095ea7b3 [11,25]
private def query := call 15 0xdd62ed3e [7,11]
private def spend := call 11 0x23b872dd [7,42,12]
private def other := call 11 0x095ea7b3 [7,25]
private def history := [approval,query,spend,approval,other]

-- Three different entry points use the same owner/spender pair.
#guard keysOk history
#guard scopeOf [approval] 7 11
#guard scopeOf [query] 7 11
#guard scopeOf [spend] 7 11
#guard !decide (scopeOf [spend] 7 42)
#guard !decide (scopeOf [approval] 11 7)
#guard admitsFrame [approval] (journal 0) spend
#guard admitsFrame [spend] (journal 0) query
#guard !(admitsFrame [approval] (journal 0) other)
#guard admitsFrame history (journal 0) other

-- A dirty address, a short input and a nonpayable invocation are not
-- decoded LP operations. Static reads and ABI tails retain their pair.
#guard !decide (scopeOf [call 7 0x095ea7b3 [2^160+11,25]] 7 (2^160+11))
#guard !decide (scopeOf [call 7 0x095ea7b3 [11]] 7 11)
#guard !decide (scopeOf [{approval with value := 1}] 7 11)
#guard scopeOf [{query with readOnly := true, data := query.data ++ [255]}] 7 11

-- Inputs covers the ambient entry balance, independently of ABI success.
#guard admitsFrame [] (journal 8) {approval with data := [], value := 8}
#guard !(admitsFrame [] (journal 7) {approval with data := [], value := 8})
-- Ambient checks always use this entry's credited balance. A previous
-- occurrence of the same frame never authorizes a later occurrence.
#guard ambientOK (journal 8) {approval with value := 8}
#guard !ambientOK (journal 7) {approval with value := 8}
#guard !ambientOK (journal EVM.modulus) approval
#guard keysOk (List.replicate 256 approval ++ [spend,query])
#guard !(admitsFrame history (journal EVM.modulus) approval)
#guard admitsFrame history (journal (EVM.modulus-1)) approval

-- The generic checker also rejects two distinct naturals encoded as the
-- same 32-byte word. Such a pair cannot pass the address decoder above.
#guard uniqueKeys [(7,11),(7,11)]
#guard !(uniqueKeys [(7,11),(7+2^256,11)])
#guard !(uniqueKeys [(7,11),(7,11),(7+2^256,11),(7,11)])

end FormalEVM.Market.Replay.TestLiveInputs
