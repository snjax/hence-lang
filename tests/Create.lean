import FormalEVM.EVM.CreateAddress

open FormalEVM.EVM.Create

example : nonce 0 = [0x80] := rfl
example : nonce 1 = [1] := rfl
example : nonce 127 = [0x7f] := rfl
example : nonce 128 = [0x81, 0x80] := rfl
example : nonce 255 = [0x81, 0xff] := rfl
example : nonce 256 = [0x82, 1, 0] := rfl
example : nonce (2^64-2) = [0x88,255,255,255,255,255,255,255,254] := rfl

-- Anvil's first development account, using three real CREATE transactions.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
example : Sequence 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266 0
    0x5fbdb2315678afecb367f032d93f642f64180aa3
    0xe7f1725e7734ce288f8367e1bb143e90bb3f0512
    0x9fe46736679d2d9a65f0992f2272de9f3c7fa6e0 := by
  unfold Sequence
  decide +kernel
