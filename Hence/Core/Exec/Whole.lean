import Hence.Core.Exec.CheckCalls
import Hence.Core.Sound.Likely

/-! The theorem about a contract among foreign code, from the checks of its bytes.

It covers contracts that call others and contracts with loops. A contract that creates others
belongs to a family and needs the packages of its children. -/
namespace Hence.Core
open EVM World.Execution Sound Exec

/-- The contract alone, as a family of one. -/
def Package.alone (P : Package) (init : Bytes) (need : Nat) : List Child := [⟨P.spec.name,P,init,need⟩]

/-- Every history of the contract follows its specification, whatever other code runs in between
and between whose calls. -/
theorem Package.Checked.whole {P : Package} {init : Bytes} {need : Nat} (cert : P.Checked)
    (built : P.Built init need) (isolated : P.Isolated init) (affordable : P.Affordable init need)
    (endowed : P.Endowed init need (P.alone init need)) (wire : Abi.static P.spec = true) (code : P.runtime ≠ [])
    (childless : P.children = []) (alone : P.peers = []) : Open.Guarantee (P.alone init need) := by
  have one {Q : Child → Prop} (h : Q ⟨P.spec.name,P,init,need⟩) : ∀ C ∈ P.alone init need, Q C := fun C m => by
    rw [List.mem_singleton.mp m]; exact h
  refine Open.whole _ ⟨by simp [Package.alone],one cert.frames,one built.constructor,one isolated,
    one affordable,one endowed,one wire,one code,one ?_,one ?_,one (.inl alone)⟩
  · intro x m
    dsimp only at m
    rw [childless] at m
    cases m
  · intro x m
    dsimp only at m
    rw [alone] at m
    cases m

end Hence.Core
