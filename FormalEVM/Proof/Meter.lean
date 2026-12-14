import FormalEVM.Proof.Blocks

namespace FormalEVM.EVM.Storage

/-- The SSTORE stipend rule makes minimum gas different from total spent.
    Both values compose, including across code that changes slot warmth. -/
structure Meter where
  cost : Nat
  need : Nat

namespace Meter
def fixed (n : Nat) : Meter := ⟨n,n⟩
def put (s : State) (e : Env) (k v : Nat) : Meter :=
  let n := writePrice s e k v
  ⟨n,max 2301 n⟩
def seq (a b : Meter) : Meter := ⟨a.cost + b.cost, max a.need (a.cost + b.need)⟩
end Meter

abbrev Measured (code : Bytes) (i : Input) (e : Env) (a : Frame) (s : State)
    (m : Meter) (b : Frame) (t : State) := Path code i e a s m.cost m.need b t

end FormalEVM.EVM.Storage
