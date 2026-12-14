import dispatch.Instances
import Jaune.Hash

/- These four finite evaluations use Lean's native compiler and Jaune's
   Keccak implementation. They are isolated from the universal proofs. -/
namespace Dispatch

def hashes (api : PublicABI.Interface) : List Nat :=
  api.methods.map fun (e,_) => (Jaune.Bytes.keccak e.signature.toUTF8.data.toList).toNat >>> 224

theorem tokenIds : hashes erc20.api = erc20.labels.map Prod.fst := by native_decide
theorem plainIds : hashes erc20_empty.api = erc20_empty.labels.map Prod.fst := by native_decide
theorem exchangeIds : hashes uniswap.api = uniswap.labels.map Prod.fst := by native_decide
theorem poolIds : hashes curve.api = curve.labels.map Prod.fst := by native_decide
#print axioms tokenIds
#print axioms plainIds
#print axioms exchangeIds
#print axioms poolIds
end Dispatch
