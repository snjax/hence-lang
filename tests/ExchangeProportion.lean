import FormalEVM.Exchange.Proportion

open FormalEVM FormalEVM.Exchange.Proportion

-- backend.proportion.sample(), including the stack sentinel in its caller.
private def sample : EVM.Bytes := [
  96, 42, 96, 58, 96, 128, 53, 96, 96, 53, 96, 64, 53, 96, 32, 53,
  95, 53, 91, 128, 131, 2, 130, 132, 2, 134, 134, 131, 4, 1, 128, 151,
  17, 134, 130, 4, 152, 150, 21, 23, 147, 133, 128, 21, 146, 4, 24, 23,
  147, 144, 4, 24, 23, 23, 96, 74, 87, 86, 91, 95, 82, 96, 32, 82,
  96, 42, 24, 96, 74, 87, 96, 64, 95, 243, 91, 95, 95, 253]

example : check sample 18 74 = true := by decide +kernel
example : 58 ∈ EVM.jumpdests sample := by decide +kernel
example : check (sample.set 19 0) 18 74 = false := by decide +kernel
example : check sample 18 58 = false := by decide +kernel
example : check (sample.set 57 0) 18 74 = false := by decide +kernel
example : check (sample.set 74 0) 18 74 = false := by decide +kernel

#print axioms FormalEVM.Exchange.Proportion.run
