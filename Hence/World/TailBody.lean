import Hence.World.TailCheck

namespace Hence.World.Execution.Tail

/-- An execution starting at this instruction cannot distinguish a complete
request from the same request with extra bytes. No caller, gas, stack,
memory or journal assumptions are needed. -/
def Body (code : EVM.Bytes) (size pc : Nat) : Prop :=
  ∀ {p : Process}, image p = code → p.cpu.pc = pc → size ≤ p.env.data.length →
    ∀ (j : State) (bs : EVM.Bytes), eval j p = eval j (append p bs)

end Hence.World.Execution.Tail
