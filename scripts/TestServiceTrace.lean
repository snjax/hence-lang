import FormalEVM.IR.Auto.Batch.ServiceTrace

namespace TestServiceTrace
open FormalEVM FormalEVM.IR.Auto.Batch ServiceState

private def ctx : DSL.Ambient := ⟨21,0,1,0⟩
private def c : DSL.Contract :=
  {name := "Supply", methods := [], fields := ["units"], scalars := ["total"],
   invariants := [.sum "units" (.scalar "total")]}
private def src := DSL.Key.field "units" 23
private def dst := DSL.Key.field "units" 24
private def init : Book := [(src,10),(.scalar "total",10)]
private def solve2 (updates : List DSL.Update) :=
  match solve c ctx init updates with
  | .error _ => none
  | .ok s => some (read s src,read s dst)

#guard solve2 [.unknown src,.credit dst 4] == some (6,4)
#guard solve2 [.credit dst 4,.unknown src] == some (6,4)
#guard solve2 [.credit src 4,.unknown src] == some (10,0)
#guard solve2 [.unknown src,.credit src 11] == none
#guard solve2 [.unknown src,.credit dst 11] == none
#guard solve2 [.unknown src,.unknown dst] == none
#guard solve2 [.unknown src,.unknown src] == none
#guard solve2 [.debit src 11,.credit src 11] == none
#guard solve2 [.assign src 7,.assign src 7] == none
#guard solve2 [.assign dst 1] == none
#guard solve2 [.unknown src,.assign (.scalar "total") 12,.credit dst 7] == some (5,7)
#guard solve2 [.unknown src,.credit dst 2,.constrain src [8] (.eq (.arg 0) (.arg 1))] == some (8,2)
#guard solve2 [.unknown src,.credit dst 2,.constrain src [7] (.eq (.arg 0) (.arg 1))] == none
#guard solve2 [.assign (.scalar "$value") 0] == none
#guard solve2 [.assign (.field "units" (2^160)) 0] == none
#guard solve2 [.assign (.relation "pairs" 3 (2^160)) 0] == none

private def p : DSL.Service.Program := {
  base := {contract := {name := "Echo", methods := []}}
  methods := [⟨"caller",[],[.address],false,.finish [] [.sender]⟩,
              ⟨"balance",[],[.uint],true,.finish [] [.scalar "$balance"]⟩] }

open World
private def layout : ServiceTrace.Layout :=
  {slot := fun _ => some 0, observed := [.scalar "x"]}
private def entry (wei : Nat) : Execution.State :=
  {ledger := {state := {},balance := fun a => if a == 22 then wei else 0}}
private def caller : Frame := ⟨22,22,21,0,EVM.write 4 (EVM.methodID "caller()"),700,true⟩
private def paid : Frame := ⟨22,22,21,5,EVM.write 4 (EVM.methodID "balance()"),3000,false⟩
private def leaf (f : Frame) (n : Nat) (j := entry 12) (post := j) : FrameReplay.Node :=
  .frame j f ⟨post,.returned (EVM.write 32 n),5,[]⟩ [] {}

private def run (cs : List (Kind × FrameReplay.Node)) (rollback := false) : Bool :=
  let root : Frame := ⟨21,21,20,10,[],30000,false⟩
  let result := if rollback then Exit.reverted [] else Exit.returned []
  let n := FrameReplay.Node.frame (entry 7) root ⟨entry 7,result,0,[]⟩ cs {}
  match ServiceTrace.visit p layout EVM.methodID 3 [] [(22,[])] n with
  | .ok _ => true
  | .error _ => false

#guard run [(.staticCall,leaf caller 21),(.call 5,leaf paid 12)]
#guard run [(.staticCall,leaf caller 21),(.call 5,leaf paid 12)] true
#guard run [(.call 5,leaf paid 12),(.call 5,leaf paid 17 (entry 17))]
#guard !run [(.call 5,leaf paid 12),(.call 5,leaf paid 12 (entry 17))]
#guard !run [(.staticCall,leaf caller 20)]
#guard !run [(.staticCall,leaf {caller with sender := 30} 21)]
#guard !run [(.delegateCall,leaf caller 21)]
#guard !run [(.staticCall,leaf {caller with codeAt := 21} 21)]

-- Wrong return data, extra events and storage corruption cannot be hidden
-- by an ancestor reverting. Each successful child is checked at its own exit.
private def extra : Execution.State :=
  {ledger := {state := {logs := [⟨22,[],[]⟩]}}}
private def corrupt : Execution.State :=
  {ledger := {state := {current := fun _ _ => 1}}}
#guard !run [(.staticCall,leaf caller 20)] true
#guard !run [(.staticCall,leaf caller 21 (entry 7) extra)] true
#guard !run [(.staticCall,leaf caller 21 (entry 7) corrupt)] true
#guard !run [(.staticCall,leaf caller 21 corrupt (entry 7))] true

-- Execute a real STATICCALL returning to the active owner. A low stipend
-- produces an exception. Even a matching revert without a lock is rejected.
private def gate : Bytes := [0x5f,0x5c,0x60,6,0x57,0,0x5b,0x5f,0x5f,0xfd]
private def reenter (code : Bytes) (busy : Bool) (gas := 200) (static := true) : Bool := Id.run do
  let peer : Bytes := [0x5f,0x5f,0x5f,0x5f] ++ (if static then [] else [0x5f]) ++
    [0x60,22,0x60,gas.toUInt8,if static then 0xfa else 0xf1,0]
  let start : Execution.State := {ledger := {
    state := {transient := fun a k => if a == 22 && k == 0 && busy then 1 else 0}
    code := fun a => if a == 21 then peer else code }}
  let f : Frame := ⟨21,21,22,0,[],40000,false⟩
  let some r := FrameReplay.run start f | return false
  if r.children.length != 1 || !r.result.exit.success then return false
  let n := FrameReplay.Node.frame start f r.result r.children r.writes
  match ServiceTrace.visit p layout EVM.methodID 2 [22] [(22,[])] n with
  | .ok _ => return true
  | .error _ => return false

#guard reenter gate true
#guard reenter gate true 119
#guard reenter gate true 120
#guard reenter gate true 200 false
#guard !reenter gate false
#guard !reenter [0x5f,0x5f,0xfd] false
#guard !reenter [0x5f,0x5f,0xfd] true
#guard !reenter [0] true
#guard !reenter [0] true 200 false

-- Same ABI result and slot 0 for every run. Slot 99 is outside the
-- layout. A successful child must restore it even if its parent reverts.
private def writes (op : UInt8) (restore rollback : Bool) : Bool := Id.run do
  let code : Bytes := [0x60,1,0x60,99,op] ++
    (if restore then [0x5f,0x60,99,op] else []) ++
    [0x60,12,0x5f,0x52,0x60,32,0x5f,0xf3]
  let start : Execution.State := {ledger := {(entry 12).ledger with code := fun _ => code}}
  let f := {paid with gas := 60000}
  let some r := FrameReplay.run start f | return false
  if !r.result.exit.success then return false
  let child := FrameReplay.Node.frame start f r.result r.children r.writes
  return run [(.call 5,child)] rollback

#guard writes 0x55 true false
#guard writes 0x5d true true
#guard !writes 0x55 false false
#guard !writes 0x55 false true
#guard !writes 0x5d false false
#guard !writes 0x5d false true
#guard (ServiceTrace.firstDivergence [] p {slot := fun _ => none} [] []).isSome

#print axioms FrameReplay.run_result
end TestServiceTrace
