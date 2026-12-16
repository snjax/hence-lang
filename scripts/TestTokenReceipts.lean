import FormalEVM.IR.Auto.TokenReceipts

namespace FormalEVM.TestTokenReceipts
open World World.Execution World.Execution.Coverage IR.Auto.TokenReceipts

-- No restriction on calldata, gas, static mode, intervening calls or owner.
example {j f k g keys s} (node : Descendant j f k g)
    (img : j.ledger.code g.codeAt = Token.code) (native : Calls.precompile g.codeAt = false)
    (input : Inputs keys s k g) :
    ∃ a, run k g = some a ∧ Post keys s k g a :=
  (descendant node img native input).verified

example {j f a keys s} (ran : Executed j f a) (img : j.ledger.code f.codeAt = Token.code)
    (input : Inputs keys s j f) (fail : a.exit.success = false) : a.pending = j :=
  (executed ran img input).rollback fail

private def request (data : Bytes) : Frame := ⟨103,103,77,0,data,250000,false⟩
private def calldata (m : Token.Method) (args : List Nat) :=
  EVM.write 4 (Token.header m).selector ++ args.flatMap (EVM.write 32)

-- Trailing bytes are allowed. The high five selector bits alone are insufficient.
#guard Token.all.all fun m =>
  let data := calldata m (List.replicate (Token.method m).inputs.length 1)
  decode (request data) == some m &&
  decode (request (data ++ [0xab])) == some m &&
  decode (request data.dropLast) == none &&
  decode {request data with value := 1} == none
#guard decode (request (EVM.write 4 0x70a08230 ++ EVM.write 32 1)) == none
#guard decode (request (calldata .allowance [77,2^160])) == none

private def ledger (host proxy : Bytes) : State :=
  { ledger := { state := {}, code := fun addr =>
      if addr == 101 then host else if addr == 102 then proxy else Token.code },
    warm := fun _ => true, warmSlot := fun _ _ => true }

-- A rejected call gives an exact receipt even with no storage witness.
example (gas : Nat) :
    ∃ cost, run (ledger [] []) {request [] with gas} =
      some (Pure.expected ⟨cost,true,[]⟩ (ledger [] []) gas) :=
  rejected .root rfl rfl (show decode (request []) = none by native_decide)

#guard (run (ledger [] []) {request [] with gas := 0}).map
  (fun a => (a.exit,a.gasLeft)) == some (.exception,0)

-- Copy up to 96 bytes. The outer CALL enters a proxy, which DELEGATECALLs
-- Token.code on its own storage. The outer frame may subsequently revert.
private def forward (target op : UInt8) : Bytes :=
  ([0,32,64] : List UInt8).flatMap (fun off => [0x60,off,0x35,0x60,off,0x52]) ++
    [0x5f,0x5f,0x36,0x5f] ++ (if op == 0xf1 then [0x5f] else []) ++ [0x60,target,0x5a,op]

private def viaProxy (data : Bytes) (revertParent readOnly : Bool) :=
  let host := forward 102 0xf1 ++ (if revertParent then [0x5f,0x5f,0xfd] else [0])
  let j := ledger host (forward 103 0xf4)
  let f := {request data with codeAt := 101, owner := 101, readOnly}
  let slot := Token.allowanceSlot 101 88
  (run j f).map fun a =>
    (a.observed.map (fun o =>
       (o.frame.owner, o.frame.codeAt, o.frame.sender, decode o.frame, o.exit)),
     a.pending.ledger.state.current 102 slot, a.pending.ledger.state.current 103 slot,
     a.pending.ledger.state.logs.length, a.exit)

private def proxyResult (method : Option Token.Method) (exit : Exit) :
    List (Address × Address × Address × Option Token.Method × Exit) :=
  [(102,102,101,method,.returned []), (102,103,101,method,exit)]

private def approve := calldata .approve [88,23]

#guard viaProxy approve false false ==
  some (proxyResult (some .approve) (.returned (EVM.write 32 1)),23,0,1,.returned [])
#guard viaProxy approve true false ==
  some (proxyResult (some .approve) (.returned (EVM.write 32 1)),0,0,0,.reverted [])
#guard viaProxy approve false true ==
  some (proxyResult (some .approve) .exception,0,0,0,.returned [])
#guard viaProxy [] false false ==
  some (proxyResult none (.reverted []),0,0,0,.returned [])

private def invalidSpender :=
  EVM.write 4 (EVM.methodID "ERC20InvalidSpender(address)") ++ EVM.write 32 0
#guard viaProxy (calldata .approve [0,23]) false false ==
  some (proxyResult (some .approve) (.reverted invalidSpender),0,0,0,.returned [])

#print axioms descendant
#print axioms executed
#print axioms rejected
end FormalEVM.TestTokenReceipts
