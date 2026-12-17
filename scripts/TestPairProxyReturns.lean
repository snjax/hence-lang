import FormalEVM.IR.Auto.Batch.PairProxyReturns

open FormalEVM DSL.Fixed IR.Auto.Batch.PairProxy

namespace ProxyReturnTest

/-- A revert after a successful read or send, or a failure during the calls.
The 16 Cyrillic characters consume the entire first 32-byte UTF-8 chunk. -/
def pool (message : String) : List (Endpoint Nat) :=
  [query "quote" [] .uint fun s c => show Flow Nat from do
     let reserve ← readWord s "balanceOf" [c.self]
     insist (reserve > 0) message
     return reserve,
   ackAction "transfer" [.scalar .address] fun s c dst => show Flow (Result Nat) from do
     let n ← liftM (some (c.sender + dst))
     send ⟨s, ⟨"move", [.scalar .uint], [.scalar .bool], false⟩, [n]⟩
     insist (c.sender ≠ dst) message
     unchanged s,
   action "sell" [] fun s c => show Flow (Result Nat) from do
     require (s > 0)
     if c.sender = s then .reason message else unchanged s]

example : ReplyBound (pool "абвгдежзийклмноп") 100 := by verify_reply_bound
example : ReplyBound (pool "абвгдежзийклмноп!") 132 := by verify_reply_bound

-- An ACK overwrites the success payload only. Failure messages still escape.
def approval : List (Endpoint Nat) :=
  [ackAction "approve" [] fun s _ => show Flow (Result Nat) from do
    insist (s ≠ 0) "012345678901234567890123456789012"
    unchanged s]

example : ReplyBound approval 132 := by verify_reply_bound

-- The DSL's action ABI is empty here, but the actual body returns four words.
def many : List (Endpoint Nat) :=
  [action "many" [] fun s c => show Flow (Result Nat) from pure { state := s, values := [s,c.sender,1,2] }]

example : ReplyBound many 128 := by verify_reply_bound

example : True := by
  fail_if_success have _bad : ReplyBound (pool "абвгдежзийклмноп!") 100 := by verify_reply_bound
  fail_if_success have _bad : ReplyBound (pool "x") 99 := by verify_reply_bound
  fail_if_success have _bad : ReplyBound approval 100 := by verify_reply_bound
  fail_if_success have _bad : ReplyBound many 100 := by verify_reply_bound
  trivial

end ProxyReturnTest
