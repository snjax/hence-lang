import Hence.Core.Exec.Goal

/-! The conditions of a constructor. It is one more method that starts from
empty tables. Its arguments follow the initcode. -/
namespace Hence.Core
open EVM (Bytes Hash read)

/-- Words from byte `n` on. -/
def Abi.after (bs : Bytes) (n k : Nat) : List Nat :=
  (List.range k).map fun i => read 32 (bs.drop (n+32*i))

namespace Exec

/-- The arguments behind an initcode of `size` bytes. -/
def supplied (m : Spec.Method) (size : Nat) (σ : Val) : List Nat :=
  Abi.values (Spec.flat m.inputs) (Abi.after (σ.buf .code) size (Abi.words m.inputs))

/-- The condition of one leaf of the initcode. -/
def Leaf.Starts (P : Package) (m : Spec.Method) (size : Nat) [Hash] (l : Leaf) (rows : List Row)
    (σ : Val) (s : Spec.State) : Prop :=
  let flow := m.flow P.spec true s (ctx σ.base σ.frame) (supplied m size σ)
  match l.kind with
  | .fault => False
  | .reverted => ∃ why, flow = .fail why ∧ l.data.den σ = Abi.failure P.spec why
  | .returned => ∃ r, flow = .done r ∧
      l.state.logs.reverse.map (SLog.den σ) = r.logs.map (Abi.log P.spec σ.frame.owner.val) ∧
      r.state = post σ rows s

/-- What the prover owes for one path of the initcode. -/
def Opening (P : Package) (m : Spec.Method) (size : Nat) (l : Leaf) (L : Lowered) : Prop :=
  ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → s = .empty → l.state.holds σ → L.Holds σ s →
    (σ.buf .code).length = size + 32 * Abi.words m.inputs →
    Spec.accepts m.inputs (supplied m size σ) = true → l.Starts P m size L.writes σ s

end Exec
end Hence.Core
