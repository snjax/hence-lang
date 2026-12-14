import FormalEVM.Registry.Launch

/-! Literal CREATE sequence mirrored by bench/registry_market.py. -/
namespace FormalEVM.Registry.Anvil
open World World.Execution Proof.Account
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def creator : Address := 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266
def registry : Address := 0xdc64a140aa3e981100a9beca4e685f962f0cf6c9
def config : Config :=
  ⟨0x5fbdb2315678afecb367f032d93f642f64180aa3,0xe7f1725e7734ce288f8367e1bb143e90bb3f0512,
   0x9fe46736679d2d9a65f0992f2272de9f3c7fa6e0,0xcf7ed3acca5a467e9e704c703e8d87f634fb0fc9⟩

theorem placed : Located config registry creator 0 := by
  unfold Located
  decide +kernel

theorem deployCost : config.total = 89411 := by decide +kernel

def start (l : Chain) : State := activated config registry creator l

theorem bootstrap {l : Chain} (free : ∀ a ∈ config.sites registry, vacant l a) :
    Flights config registry creator l (start l) ∧ Initial config registry creator l (start l) ∧
    config.total = 89411 ∧ Certified config config.creation config.runtime :=
  ⟨launchAll placed free,initial placed l,deployCost,certify placed.2.2.2.2.2.1 rfl rfl⟩

end FormalEVM.Registry.Anvil
