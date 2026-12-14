import FormalEVM.Proof.OracleABI

namespace FormalEVM.DSL.Forward.Tests
open FormalEVM.Proof.OracleClient

private def test (caller callee : Mutability) : Bool :=
  let s : Spec := ⟨"Adapter","quote","Market",none⟩
  let i := {s.imported 30 with method := {s.signature with mutability := callee}}
  let m := {s.forward 30 with mutability := caller, body := [⟨[],.call i⟩]}
  ({name := "Adapter", methods := [m]} : Contract).valid

example : test .view .view = true := by decide +kernel
example : test .view .pure = true := by decide +kernel
example : test .view .nonpayable = false := by decide +kernel
example : test .pure .view = false := by decide +kernel
example : test .pure .pure = false := by decide +kernel

private def api : Spec := ⟨"Quote","quote","Market",none⟩
private def rate : Spec := {api with promise := some (.div (.arg 0) (.arg 1))}

example : api.dependency = .abi := rfl
example : rate.dependency = .assumed "Market" := rfl
example (n : Nat) : api.behavior 9 2 (.returned n) := by trivial
example : rate.behavior 9 2 (.returned 4) := by rfl
example : ¬rate.behavior 9 2 (.returned 5) := by
  change ¬(some 4 : Option Nat) = some 5
  decide
example : rate.behavior 9 0 .reverted := by trivial
example : ¬rate.behavior 9 0 (.returned 0) := by
  change ¬(none : Option Nat) = some 0
  decide

example : decode (.returned []) = .malformed := rfl
example : decode (.returned (List.replicate 31 0)) = .malformed := rfl
example : decode (.returned (List.replicate 32 0 ++ [1])) = .returned 0 := by decide +kernel
example : decode (.reverted (List.replicate 32 0)) = .reverted := rfl

end FormalEVM.DSL.Forward.Tests
