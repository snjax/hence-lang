import FormalEVM.Flash.GrantBoot

namespace FormalEVM.Flash.Anvil
open World
set_option maxHeartbeats 800000
set_option maxRecDepth 20000

/-- The local transaction sender in bench/flash_grant.py. -/
def sender : Address := 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266

def borrower : Address := 0x9fe46736679d2d9a65f0992f2272de9f3c7fa6e0

/-- Transaction CREATE at nonce 2, after two ordinary creations.
    RLP list length 22, 20 bytes of address, single-byte nonce.
    https://github.com/ethereum/execution-specs/blob/master/src/ethereum/forks/cancun/utils/address.py
    https://ethereum.org/developers/docs/data-structures-and-encoding/rlp/ -/
def third (creator : Address) : Address :=
  ⟨EVM.keccak ([0xd6,0x94] ++ EVM.write 20 creator.val ++ [2]) % 2^160,
    Nat.mod_lt _ (by decide)⟩

theorem address : third sender = borrower := by decide +kernel

def lender : Creation.Request := {creator := sender, gas := 151683}
def asset : Creation.Request := {creator := sender, gas := 231713}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
theorem distinct : Token.separated (Grant.cells borrower sender.val) = true := by decide +kernel

/-- Specialization to the sites staged by the local chain replay. Lender
    and token are placed at 256 and 30. Only the third site is derived. -/
theorem deployment : ∃ r, Grant.Launch (third sender) lender asset sender r := by
  rw [address]
  exact Grant.launch borrower ⟨by decide,by decide,by decide,by decide⟩
    ⟨by decide,distinct,by decide,by decide⟩ sender (by decide)

end FormalEVM.Flash.Anvil
