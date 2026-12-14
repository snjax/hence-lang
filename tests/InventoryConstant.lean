import FormalEVM.Proof.Inventory.Constant

/- Standalone code controls. Altering the hidden balance, method, payment
   check, payload, rejection or table hints must invalidate the proposal. -/
open FormalEVM FormalEVM.EVM FormalEVM.Proof.Inventory
open FormalEVM.DSL.Inventory (Scheme Entry)
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private def solo (n : Nat) : Scheme :=
  ⟨"Solo",["dock"],[("dock",n)],[⟨"inbound",.read "dock"⟩]⟩
private def cfg : Derived.Config := ⟨"dock",fun _ => 0⟩
private def rt (v : Bytes) (fail : UInt8) : Bytes :=
  [95,53,96,224,28,99,74,2,98,39,24,52,23,96,fail,87] ++ v ++
  [95,82,96,32,95,243,91,95,95,253]
private def accepts (total : Nat) (runtime : Bytes) (fail : Nat) :=
  Constant.check (solo total) cfg runtime ⟨"inbound",fail,16⟩
private def code := rt [96,123] 24

example : accepts 123 code 24 = true := by decide +kernel
#guard accepts 0 (rt [95] 23) 23
#guard accepts (2^256-1) (rt (127 :: List.replicate 32 255) 55) 55
#guard !accepts 0 code 24
#guard !accepts 123 code 25
#guard !Constant.check (solo 123) cfg code ⟨"inbound",24,15⟩
#guard !Constant.check (solo 123) cfg code ⟨"outbound",24,16⟩
#guard !Constant.check {solo 123 with slots := ["dock","other"]} cfg code ⟨"inbound",24,16⟩
#guard (List.range code.length).all fun i => !accepts 123 (code.set i ((code[i]?.getD 0) ^^^ 1)) 24
