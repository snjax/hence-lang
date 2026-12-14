import FormalEVM.Exchange.Price

open FormalEVM FormalEVM.Exchange.Price

-- backend.price.sample() with two valid continuations and 64 bytes of scratch memory.
private def sample : EVM.Bytes := [
  96, 1, 96, 32, 82, 96, 64, 53, 96, 32, 53, 95, 53, 96, 96, 54,
  20, 96, 27, 87, 96, 68, 86, 91, 95, 95, 253, 91, 130, 97, 3, 229,
  2, 146, 129, 97, 3, 232, 2, 132, 1, 147, 131, 2, 146, 131, 4, 97,
  3, 229, 144, 4, 24, 144, 131, 4, 97, 3, 232, 17, 23, 96, 23, 87,
  4, 96, 112, 86, 91, 145, 128, 128, 97, 3, 232, 2, 132, 2, 146, 3,
  146, 130, 4, 97, 3, 232, 144, 4, 24, 130, 97, 3, 229, 2, 146, 131,
  4, 97, 3, 229, 24, 23, 96, 23, 87, 4, 96, 1, 1, 96, 112, 86,
  91, 95, 82, 96, 32, 95, 243]

example : check sample 27 23 112 .input = true := by decide +kernel
example : check sample 68 23 112 .output = true := by decide +kernel

-- Reject an modified input block, a different jump target and a missing reply.
example : check (sample.set 28 0) 27 23 112 .input = false := by decide +kernel
example : check sample 68 23 27 .output = false := by decide +kernel
example : check (sample.set 112 0) 68 23 112 .output = false := by decide +kernel

#print axioms FormalEVM.Exchange.Price.run
