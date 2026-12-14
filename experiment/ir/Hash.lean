import ir.Quote
import Jaune.Hash

namespace IR.Pool
set_option maxHeartbeats 5000000
set_option maxRecDepth 80000
theorem slot : (Jaune.Bytes.keccak (bytes32 1)).toNat = hash1 := by decide +kernel
end IR.Pool
