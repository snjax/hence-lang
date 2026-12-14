import FormalEVM.DSL.Examples.Flash

namespace FormalEVM.DSL.Examples.Flash

def execute (replies : List Reply) : Option Plan :=
  (Flash.method "loan").bind fun m => m.execute {sender := 7, args := [20,30]} replies

private def balance : Signature := ⟨"balanceOf",[.address],.uint,.view⟩
private def send : Signature := ⟨"transfer",[.address,.uint],.bool,.nonpayable⟩
private def hook : Signature := ⟨"onFlash",[.uint,.uint],.bool,.nonpayable⟩

private def loanTrace (amount : Nat) : List Effect :=
  [.call 30 balance [256] (.certified "Token") .closed (.returned 100),
   .call 30 send [20,30] (.certified "Token") .closed (.returned 1),
   .call 20 hook [30,1] .abi (.callback ["repay"] "flash") (.returned 1),
   .call 30 balance [256] (.certified "Token") .closed (.returned amount)]

theorem repaid :
    execute [.returned 100,.returned 1,.returned 1,.returned 101] =
    some {result := .success 1, trace := loanTrace 101 ++ [.log "Settled" [20,30,1]],
          updates := [.credit (.scalar "fees") 1]} := by decide +kernel

theorem short :
    execute [.returned 100,.returned 1,.returned 1,.returned 100] =
    some {result := .failure (.typed "Underpaid" [100,101]), trace := loanTrace 100} := by
  decide +kernel

example : execute [.returned 100,.returned 1,.returned 1] = none := by decide +kernel

example : execute [.returned 100,.returned 1,.returned 1,.returned 101,.returned 0] = none := by
  decide +kernel

example : (execute [.returned 100,.returned 0]).map (·.result) =
    some (.failure .empty) := by decide +kernel

example : (execute [.returned 100,.returned 2]).map (·.result) =
    some (.failure .empty) := by decide +kernel

example : (execute [.returned 100,.returned 1,.malformed]).map (·.result) =
    some (.failure .empty) := by decide +kernel

example : (execute [.returned 100,.returned 1,.reverted]).map (·.result) =
    some (.failure .empty) := by decide +kernel

example : ((Quote.method "read").bind (·.execute {args := [1,2]} [.returned 5])) =
    some {result := .success 5,
          trace := [.call 1 balance [2] (.assumed "ExactBalance") .closed (.returned 5)]} := by
  decide +kernel

end FormalEVM.DSL.Examples.Flash
