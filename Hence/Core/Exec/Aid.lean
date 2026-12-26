import Hence.Core.Exec.Run
import Hence.Core.Sound.Open

/-! What the executor needs to know about the libraries that a contract asks. `Exec/Library.lean` proves it
from their bytes. -/
namespace Hence.Core
open World World.Execution
open EVM (modulus)
open Exec (Help)

/-- The bytes of the library at this account do what `h` says when they are asked by STATICCALL, at every gas
limit: they change nothing, they answer if the gas is enough, and they never use more than that. -/
def Exec.Help.Right (h : Help) (L : LibraryAt) : Prop :=
  ∀ [EVM.Hash] {j : State} {f : World.Frame} {b : Outcome}, f.owner = Fin.ofNat _ h.address → f.codeAt = f.owner →
    j.ledger.code f.owner = L.runtime → (∀ k, k < modulus → j.ledger.state.current f.owner k < modulus) →
    (∀ k, k < modulus → j.ledger.state.transient f.owner k < modulus) → Sound.Sane j f → Open.Sized j →
    f.readOnly = true → f.value = 0 → f.data.length = 4+32*h.inputs → EVM.read 4 f.data = h.selector → h.law.holds (Abi.head f.data h.inputs) 0 →
    run j f = some b → b.pending.ledger = j.ledger ∧
      (b.exit.success = false ∧ f.gas < h.gas ∨
        ∃ bs, b.exit = .returned bs ∧ bs.length = 32*h.outputs ∧ f.gas ≤ b.gasLeft + h.gas ∧
          h.says.holds (1 :: 32*h.outputs :: ((List.range h.outputs).map fun i => EVM.read 32 (bs.drop (32*i))) ++
            Abi.head f.data h.inputs) 0)

/-- `helps` describes the libraries that the package names, at the same places. -/
structure Package.Aided (P : Package) (helps : List Help) : Prop where
  place : ∀ h ∈ helps, P.text.byte h.pc = some 0xfa
  /-- The machine itself answers nothing there. -/
  native : ∀ h ∈ helps, World.Calls.precompile (Fin.ofNat _ h.address) = false
  named : ∀ {pc : Nat} {h : Help}, helps.find? (·.pc = pc) = some h →
    ∃ L, P.libraries.find? (·.calls.contains pc) = some L ∧ L.address = h.address ∧ h.Right L
  others : ∀ {pc : Nat}, helps.find? (·.pc = pc) = none → P.libraries.find? (·.calls.contains pc) = none

theorem Package.Aided.none {P : Package} (none_ : P.libraries = []) : P.Aided [] :=
  ⟨nofun,nofun,nofun,fun _ => by rw [none_]; rfl⟩

/-- What the executor knows about the world outside. -/
abbrev Package.outside (P : Package) (helps : List Help) : Exec.Outside :=
  ⟨P.guard,P.windows,P.children,helps,((P.spec.methods ++ P.spec.receive.toList).map (·.name)).eraseDups,P.spec.caps,P.spec.owes.isSome⟩

end Hence.Core
