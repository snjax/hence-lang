import FormalEVM.Token.Scope

namespace FormalEVM.Token.Tests
open EVM
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

private def call (sender sel : Nat) (args : List Nat) : Boundary :=
  { message := ⟨⟨write 4 sel ++ args.flatMap (write 32),0⟩,
      {caller := sender,self := 30},100000⟩, warm := fun _ => false }

private def calls := [
  call 7 0xa9059cbb [7,100],
  call 7 0x095ea7b3 [8,100],
  call 8 0x23b872dd [7,9,55],
  call 7 0xa9059cbb [9],
  call 7 0x70a08231 [2^160],
  call 7 0x70a08231 [9],
  call 7 0x70a08230 [11]
]

example : (calls.map (fun b => b.message.touched.map Cell.key)) =
    [[.field "balance" 7,.field "balance" 7],[.relation "limit" 7 8],
     [.field "balance" 7,.field "balance" 9,.relation "limit" 7 8],
     [],[],[.field "balance" 9],[]] := by decide +kernel

example : separated (cells 7 calls) = true := by decide +kernel

end FormalEVM.Token.Tests
