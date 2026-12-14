import FormalEVM.Token.Deployment
import FormalEVM.Token.Profile

namespace FormalEVM.Token.External
open EVM EVM.Deployment

/-- The interface a pool consumes. Each asset has its own initcode, code,
    storage representation proof and price. The issue supplies the same
    number of minimal units, regardless of display decimals. -/
structure Issue where
  init : Bytes
  runtime : Bytes
  cost : Nat → Nat → AccessList → Nat
  profile : Profile runtime
  deploy : ∀ (sender addr gas : Nat) (access : AccessList) (keys : Scope),
    sender ≠ 0 → sender < 2^160 → cost sender addr access ≤ gas →
    Apart keys (.balance sender) → ∃ post,
      EVM.Deployment.run init sender addr 0 gas access =
        .created runtime post (cost sender addr access) ∧
      Represents keys post (DSL.Examples.Token.deployed sender)

def fixed : Issue where
  init := Token.init
  runtime := Token.code
  cost := Creation.deployGas
  profile := standard
  deploy := by
    intro sender addr gas access keys good fits funded sep
    obtain ⟨receipt,_,_,_,rep⟩ := Creation.ready sender addr gas access keys good fits funded
    exact ⟨_,receipt,rep.mpr sep⟩

theorem Issue.certified (t : Issue) : Profile t.runtime := t.profile

end FormalEVM.Token.External
