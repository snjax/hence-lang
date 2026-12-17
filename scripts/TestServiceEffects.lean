import FormalEVM.IR.Auto.Batch.ServiceEffects

namespace TestServiceEffects
open FormalEVM FormalEVM.IR.Auto.Batch FormalEVM.IR.Auto.Batch.ServiceEffects
open FormalEVM.DSL.Service (Plan Invocation Program)

private def p : Program := {
  base := {contract := {name := "Example", methods := [], errors := [⟨"Denied",[.address,.bool]⟩]}}
  events := [⟨"Sample",[.address,.uint],[true,false]⟩]
  methods := [⟨"pay",[],[],false,.finish [.send (.addr 13) (.lit 7)] []⟩] }

private def query (mode : DSL.Mutability) : Invocation :=
  .abi 12 0 ⟨"read",[.address],.bool,mode⟩ [14] .abi .closed

private def child : ValueReplay.Child :=
  ⟨.staticCall,11,12,EVM.write 4 (EVM.methodID "read(address)") ++ EVM.write 32 14,
   .returned (EVM.write 32 1),800,12,1⟩

private def payment : ValueReplay.Child := ⟨.call 7,11,13,[],.returned [5],2300,25,1⟩

private def event (n : Nat) : EVM.Storage.Log :=
  ⟨11,[EVM.keccak "Sample(address,uint256)".toUTF8.toList,11],EVM.write 32 n⟩

private def plan : Plan := {
  result := .success [11,22]
  trace := [.call (query .view) (.abi (.returned 1)), .log "Sample" [11,25],
            .call (.send 13 7) (.send true [5]), .log "Sample" [11,26]] }

private def ok (x : Except String Unit) : Bool :=
  match x with | .ok _ => true | .error _ => false

private def accepts (cs := [child,payment]) (ls := [event 25,event 26])
    (result := World.Exit.returned (EVM.write 32 11 ++ EVM.write 32 22)) (spec := plan) :=
  ok (check p 11 cs ls result spec)

#guard accepts [child,payment]
#guard !accepts [payment,child]
#guard !accepts [child]
#guard !accepts [child,payment,payment]
#guard !accepts [{child with sender := 9},payment]
#guard !accepts [{child with target := 9},payment]
#guard !accepts [{child with input := child.input ++ [0]},payment]
#guard !accepts [{child with kind := .call 0},payment]
#guard !accepts [child,{payment with limit := 2301}]
#guard !accepts [child,{payment with used := 2301}]
#guard !accepts [child,{payment with kind := .call 8}]
#guard !accepts [child,{payment with result := .returned []}]
#guard !accepts (ls := [event 26,event 25])
#guard !accepts (ls := [event 25])
#guard !accepts (ls := [event 25,event 26,event 27])
#guard !accepts (result := .returned (EVM.write 32 11))

-- A proposed uint word of 2 cannot stand in for a typed bool reply.
private def bad : ValueReplay.Child := {child with result := .returned (EVM.write 32 2)}
#guard answers [bad] == [.abi (.returned 2)]
#guard !ok (check p 11 [bad] [] (.returned [])
  {result := .success [],trace := [.call (query .view) (.abi (.returned 2))]})

-- Failure keeps entered calls but erases both events. Encode the error independently.
private def denied : World.Exit :=
  .reverted (EVM.write 4 (EVM.methodID "Denied(address,bool)") ++ EVM.write 32 12 ++ EVM.write 32 0)
private def rollback : Plan := {plan with result := .failure (.typed "Denied" [12,0])}
#guard accepts [child,payment] [] denied rollback
#guard !accepts [child] [] denied rollback
#guard !accepts [child,payment] [event 25] denied rollback
#guard !accepts [child,payment] [] (.reverted []) rollback
#guard !accepts [child,payment] [] denied {rollback with result := .failure (.typed "Denied" [12,1])}

-- The parent is static, the actual opcode is still CALL with zero value.
private def inherited : Plan := {
  result := .success [], trace := [.call (query .nonpayable) (.abi (.returned 1))] }
#guard ok (check p 11 [{child with kind := .call 0}] [] (.returned []) inherited true)
#guard !ok (check p 11 [child] [] (.returned []) inherited true)
#guard !ok (check p 11 [] [event 25] (.returned [])
  {result := .success [],trace := [.log "Sample" [11,25]]} true)

private def pay (cs : List ValueReplay.Child) (result : World.Exit) (static := false) : Bool :=
  match execute p (.named "pay") {self := 11,balance := 100} {static} cs with
  | .ok spec => ok (check p 11 cs [] result spec static)
  | .error _ => false

#guard pay [payment] (.returned [])
#guard pay [{payment with result := .reverted [9]}] (.reverted [])
#guard !pay [{payment with result := .refused}] (.reverted [])
#guard !pay [{payment with limit := 0,used := 0}] (.returned [])
#guard pay [] .exception true
#guard !pay [payment] (.returned []) true

-- Zero sends use a zero grant, including in static mode.
private def quiet : Plan := {
  result := .success [], trace := [.call (.send 13 0) (.send true [])] }
private def zero : ValueReplay.Child := ⟨.call 0,11,13,[],.returned [],0,0,1⟩
#guard ok (check p 11 [zero] [] (.returned []) quiet true)
#guard !ok (check p 11 [{zero with limit := 2300}] [] (.returned []) quiet true)
#guard !ok (check p 11 [payment] [] (.returned [])
  {result := .success [], trace := [.call (.send 13 7) (.send true [5])]} true)

-- A unit reply may look empty or contain arbitrary return bytes. The bool
-- reply determines whether another child exists. Probe both DSL interpreters.
private def readRule (out : DSL.Ty) : DSL.Rule :=
  {clause := .call ⟨.addr 12,⟨"read",[.address],out,.view⟩,[.addr 14],.abi,.closed⟩}

private def typed : Program := {
  base := {contract := {name := "Typed", methods := [
    {name := "plain", inputs := [], output := .unit, mutability := .view,
     body := [readRule .unit, readRule .bool]}]}}
  methods := [⟨"choice",[],[],false,
    .branch [.rule (readRule .unit),.rule (readRule .bool)] (.response 1)
      (.finish [.send (.addr 13) (.lit 7)] []) (.finish [] [])⟩] }

private def zeroWord : ValueReplay.Child := {child with result := .returned (EVM.write 32 0)}
private def emptyReply : ValueReplay.Child := {child with result := .returned []}
private def ambient : DSL.Ambient := {self := 11,balance := 100}
private def matchesTrace (name : String) (cs : List ValueReplay.Child) (result : World.Exit) :=
  match execute typed (.named name) ambient {} cs with
  | .ok spec => ok (check typed 11 cs [] result spec)
  | .error _ => false

#guard typed.valid
#guard (typed.execute (.named "plain") ambient {} (answers [emptyReply,child])).isNone
#guard matchesTrace "plain" [emptyReply,child] (.returned [])
#guard matchesTrace "plain" [{child with result := .returned [6]},child] (.returned [])
#guard matchesTrace "choice" [emptyReply,child,payment] (.returned [])
#guard matchesTrace "choice" [emptyReply,child,{payment with result := .reverted [8]}] (.reverted [])
#guard matchesTrace "choice" [emptyReply,child,{payment with result := .exception}] (.reverted [])
#guard matchesTrace "choice" [child,zeroWord] (.returned [])
#guard !matchesTrace "choice" [emptyReply,child] (.returned [])
#guard !matchesTrace "choice" [emptyReply,bad,payment] (.reverted [])
#guard matchesTrace "choice" [emptyReply,bad] (.reverted [])
#guard !matchesTrace "choice" [emptyReply,bad] (.returned [])
#guard matchesTrace "plain" [{emptyReply with result := .reverted [9]}] (.reverted [])

-- A complete but mistyped proposed plan must be discarded too.
#guard (typed.execute (.named "plain") ambient {} (answers [zeroWord,bad])).isSome
#guard matchesTrace "plain" [zeroWord,bad] (.reverted [])
#guard (match execute typed (.named "plain") ambient {} [zeroWord,bad] with
  | .ok {trace := [_,.call _ (.abi .malformed)],..} => true
  | _ => false)

end TestServiceEffects
