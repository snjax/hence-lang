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
private def caller : ValueReplay.Child :=
  ⟨.staticCall,21,22,EVM.write 4 (EVM.methodID "caller()"),
    .returned (EVM.write 32 21),700,50⟩
private def paid : ValueReplay.Child :=
  ⟨.call 5,21,22,EVM.write 4 (EVM.methodID "balance()"),
    .returned (EVM.write 32 12),3000,90⟩
private def tx : ValueReplay.Transaction :=
  ⟨none,20,21,[],50000,27000,1,.returned [],[],[caller,paid],10,0,[]⟩
private def world : World.Execution.State :=
  {ledger := {state := {},balance := fun a => if a == 20 then 11 else if a == 22 then 7 else 0}}
private def run (t : ValueReplay.Transaction) :=
  match ServiceTrace.invoke p EVM.methodID world t [(22,[])] with
  | .ok s => some (s.ledger.balance 21,s.ledger.balance 22)
  | .error _ => none

#guard run tx == some (5,12)
#guard run {tx with result := .reverted []} == some (0,7)
#guard run {tx with children := [paid,{paid with result := .returned (EVM.write 32 17)}]} == some (0,17)
#guard run {tx with children := [paid,paid]} == none
#guard run {tx with children := [{caller with result := .returned (EVM.write 32 20)}]} == none
#guard run {tx with children := [{caller with sender := 30}]} == none
#guard run {tx with children := [{caller with kind := .delegateCall}]} == none
#guard run {tx with children := [{caller with target := 21}]} == none
#guard run {tx with children := [{caller with target := 23},{paid with sender := 23}]} == none
#guard run {tx with logs := [⟨22,[],[]⟩]} == none
#guard (ServiceTrace.firstDivergence [] p {slot := fun _ => none} [] []).isSome
end TestServiceTrace
