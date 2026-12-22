import Hence.Market.RootInputs
import Hence.Market.Book

namespace Hence.TestServiceRootInputs
open World World.Execution IR.Auto.ServiceReplay IR.Auto.ServiceReplay.ServiceRoots

private def site (addr : Address) (code : Bytes) : Proof.Bundle.Item where
  target := addr
  init := []
  image := code
  limit := 10000
  paid := 1000

private def request (dst : UInt8) : Request where
  frame := ⟨100,100,60,0,List.replicate 31 0 ++ [dst],100000,false⟩

private def init (entry leaf : Bytes) : State :=
  {ledger := {state := {}, balance := fun a => if a = 60 then 8 else 0
              code := fun a => if a = 100 then entry else if a = 101 then leaf else []}}

private def table (entry leaf : Bytes) := [site 100 entry,site 101 leaf]

private def args : Bytes := List.replicate 5 0x5f
private def call (target : Bytes) := args ++ target ++ [0x5a,0xf1]
private def direct := call [0x60,101]
private def routed := call [0x5f,0x35]  -- CALLDATALOAD(0)
private def revert : Bytes := [0x5f,0x5f,0xfd]
private def check (entry leaf : Bytes) (xs : List Request) :=
  admission (table entry leaf) (init entry leaf) xs

-- A fully literal graph is checked without running the requests.
#guard fixedTargets (table direct revert) [request 1,request 2]
#guard check direct revert [request 1,request 2]
#guard !fixedTargets (table routed revert) [request 101]
#guard !fixedTargets (table (call [0x60,1]) []) [request 101]

-- Same program, different dynamic targets. Ordinary empty code and
-- reverted calls are allowed. Reached precompiles are outside this model.
#guard check routed revert []
#guard check routed revert [request 101,request 102]
#guard !check routed revert [request 101,request 1]
#guard !check routed revert [request 1,request 101]
#guard !check (routed ++ revert) [] [{request 1 with keep := false}]
#guard !check routed (call [0x60,2]) [request 101]
#guard !check routed [] [{request 101 with frame.codeAt := 101}]
#guard !check routed [] [{request 101 with frame.owner := 102, frame.codeAt := 102}]
-- Check actual code addresses for both STATICCALL and DELEGATECALL,
-- even if the storage owner is still the ordinary address 100.
private def readOrDelegate (op : UInt8) : Bytes :=
  List.replicate 4 0x5f ++ [0x5f,0x35,0x5a,op]
#guard check (readOrDelegate 0xfa) [] [request 101]
#guard !check (readOrDelegate 0xfa) [] [request 10]
#guard check (readOrDelegate 0xf4) [] [request 101]
#guard !check (readOrDelegate 0xf4) [] [request 10]
-- A previous sibling's revert does not excuse a later native entry.
#guard !check (direct ++ routed) revert [request 1]
-- Out-of-gas before reaching CALL is an ordinary modeled failure.
#guard check routed revert [{request 1 with frame.gas := 0}]

-- A calldata word selects a destination for the next transaction. Zero
-- means CALL the address in slot zero. Discard changes which child is reached.
private def fromSlot : Bytes :=
  [0x5f,0x35,0x15,0x60,11,0x57,0x5f,0x35,0x5f,0x55,0x00,0x5b] ++ call [0x5f,0x54]

#guard check fromSlot [] [request 1]
#guard !check fromSlot [] [request 1,request 0]
#guard check fromSlot [] [{request 1 with keep := false},request 0]
#guard check fromSlot [] [request 1,request 101,request 0]

private def charged : Request := {request 101 with frame.value := 5}

-- A subsequent request sees the prior committed payment. Reverting or
-- discarding it restores the opening balance. There is no fee in this case.
#guard !fixedTargets (table direct []) [charged]
#guard !check direct [] [charged,charged]
#guard check direct [] [{charged with keep := false},charged]
#guard check (direct ++ revert) [] [charged,charged]
#guard !check direct [] [{charged with opening := some {}, fee := some 1}]

-- The address in calldata can be outside the ETH ledger. A reverted call
-- still needs the pair, even when the sender is already in the book.
open Market.Replay.Book (ready accounts)
open IR.Auto.AddressBook (cells pairs)
private def approve (spender : Nat) :=
  EVM.write 4 0x095ea7b3 ++ EVM.write 32 spender ++ EVM.write 32 21
private def authorization : Request := {request 0 with frame.data := approve 150}
private def approved (who : List Nat) (xs : List Request) :=
  Market.Replay.Book.check who [site 100 revert] (table revert []) [] (init revert []) xs
#guard ready [60,100,150] 60
#guard !ready [60,100,150] 2
#guard (pairs [60,100,150]).length == 9
#guard (cells [60,100,150]).length == 12
#guard approved [60,150] [authorization]
#guard !approved [60,100] [authorization]
#guard !approved [60,100] [{authorization with keep := false}]
#guard !approved [60,150] [{authorization with frame.sender := 100}]
#guard approved [60] [{authorization with frame.data := approve 60}]
#guard approved [60] [{authorization with frame.data := approve (2^160+150)}]
private def entry : IR.Auto.Batch.ValueReplay.Transaction where
  deploy := none
  sender := 60
  target := 100
  input := approve 150
  limit := 100000
  used := 0
  now := 0
  result := .returned []
  logs := []
  children := [⟨.staticCall,100,101,EVM.write 4 0xdd62ed3e ++ EVM.write 32 180 ++ EVM.write 32 190,
    .returned [],10000,0,1⟩]
  value := 0
  price := 0
  balances := []
#guard accounts [(0,0),(60,8),(100,0)] [entry] == [0,60,100,150,180,190]
-- A non-market parent copies the allowance query into a STATICCALL to a
-- reverting pool or token. Neither address is present in the ETH ledger.
private def probe : Bytes :=
  [0x60,68,0x5f,0x5f,0x37,0x5f,0x5f,0x60,68,0x5f,0x60,101,0x5a,0xfa,0x00]
private def nested (who : List Nat) (pool : Bool) :=
  let data := EVM.write 4 0xdd62ed3e ++ EVM.write 32 180 ++ EVM.write 32 190
  let q := { request 0 with frame.data := data, keep := false }
  Market.Replay.Book.check who (if pool then [site 101 revert] else [])
    (table probe revert) (if pool then [] else [101]) (init probe revert) [q]
#guard nested [60,100,101,180,190] true
#guard !nested [60,100,101,180] true
#guard nested [60,100,101,180,190] false
#guard !nested [60,100,101,190] false
end Hence.TestServiceRootInputs
