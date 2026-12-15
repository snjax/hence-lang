import FormalEVM.IR.Auto.Remote.Local.Deployment
import FormalEVM.ThreePool.Peers
import FormalEVM.ThreePool.Code
import FormalEVM.Token.Certified
import FormalEVM.Certificates.Add

namespace FormalEVM.TestLocalImages
open IR.Auto.FrameProof.Remote Local
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

-- The same image is checked at two different levels. Only the first
-- component follows from the abstract bytecode check.
theorem actualToken : TotalImage Token.code ∧ Token.Implements Token.code :=
  ⟨totalImage (limit := 256) (by decide +kernel), Token.certified⟩

def start (lp : Nat) :=
  DSL.ThreePool.init.init ⟨100,200,0⟩ [100,30,40,50,lp,200,4000000,0]

-- The ERC20 deliberately lacks LP mint/burn. This is a test of the receipt
-- guarantee, which includes a revert for an unsupported ABI selector.
def installed : Images := fun _ => Token.code

example : ∀ s, start 60 = .done s →
    RegistryOn (fun b => if b = 200 then ThreePool.code else installed b)
      (ThreePool.peerAddresses s) :=
  fromCatalog (.cons actualToken.1 .nil) (by decide +kernel)

-- Using the pool itself as LP must test the newly installed bytes.
example : configured ThreePool.code 200 installed ThreePool.peerAddresses
    (start 200) [Token.code] = false := by decide +kernel

example : configured ThreePool.code 200 installed ThreePool.peerAddresses
    .fail [Token.code] = false := by decide +kernel

example : ∀ s, DSL.Fixed.Flow.done [30,40] = .done s →
    RegistryOn (fun b => if b = 50 then [] else Certificates.Add.rt) s :=
  fromBytes (targets := id) (codes := [Certificates.Add.rt]) (limit := 64)
    (by decide +kernel)

example : RegistryOn (fun _ => Certificates.Add.rt) [40,50] :=
  validate (codes := [Certificates.Add.rt]) (limit := 64) (by decide +kernel)

-- A peer changed after the catalog was checked.
example : accepts (fun _ => Token.code.set 0 0x41) [Token.code] [30] = false := by
  decide +kernel

-- Unsupported bytes hidden inside push data or after a terminal are fine.
example : Local.check [0x60,0x41,0,0x41] = true := by decide +kernel
example : Local.check [0x41] = false := by decide +kernel
example : Local.check [0x01] = false := by decide +kernel
example : Local.check [0x36,0x56] = false := by decide +kernel
example : Local.check [0x5b,0x5f,0x56] 8 = false := by decide +kernel
example : Local.check [0x5f,0x50] 2 = false := by decide +kernel
example : Local.check [0x5f,0x50] 3 = true := by decide +kernel

-- A bad branch must be rejected even though empty calldata takes the safe path.
example : Local.check [0x36,0x60,5,0x57,0,0x5b,0x41] = false := by decide +kernel
example : accepts (fun _ => [0x41]) [[0x41]] [30] = false := by decide +kernel
example : accepts (fun _ => [0x00]) [[0x41]] [30] = false := by decide +kernel
example : accepts (fun _ => [0x00]) [[0x00]] [1] = false := by decide +kernel

-- Exact Fixed runtime images from examples/fixed/{Count,OracleCache}.lean.
-- Keep the fixtures independent of .work/ and the untrusted Python emitter.
private def fixedCount : EVM.Bytes :=
  EVM.write 16 0x5f5c6038575f3560e01c7f0f0e0e0e0e ++
  EVM.write 16 0x0e130e0e0e0e0e0e0e0e0e0e0e0e0e0e ++
  EVM.write 16 0x0e0e0e0e0e0e0e0e0e0e0e81601b1c1a ++
  EVM.write 16 0x60021b56000000005b5f5ffd5b806306 ++
  EVM.write 16 0x661abd1461006757603856005b806330 ++
  EVM.write 16 0xf3f0db14610072576038565b5f5f5d00 ++
  EVM.write 16 0x5b5f5260205ff35b50346038575f5460 ++
  EVM.write 16 0x60565b5034602436101760385760015f ++
  EVM.write 16 0x5d6004355f548101908110603857805f ++
  EVM.write 4 0x55605b56

private def oracleCache : EVM.Bytes :=
  EVM.write 16 0x5f5c6038575f3560e01c7f0e0e0e0e0e ++
  EVM.write 16 0x0e0e0f0e0e0e0e0e0e0e0e0e0e130e0e ++
  EVM.write 16 0x0e0e0e0e0e0e0e170e0e1b81601b1c1a ++
  EVM.write 16 0x60021b56000000005b5f5ffd5b806338 ++
  EVM.write 16 0xd52e0f1461009357603856005b806395 ++
  EVM.write 16 0x7aa58c146100b057603856005b8063e5 ++
  EVM.write 16 0x82dd311461008757603856005b8063ff ++
  EVM.write 16 0xf6cae9146100cf576038565b5f5f5d00 ++
  EVM.write 16 0x5b5f5260205ff35b5034603857600154 ++
  EVM.write 16 0x6080565b50346038575f546080565b5a ++
  EVM.write 16 0xfa156038573d6020186038575f519056 ++
  EVM.write 16 0x5b50346038576370a082315f52306020 ++
  EVM.write 16 0x52608060205f6024601c5f54609e565b ++
  EVM.write 16 0x503460385760015f5d6370a082315f52 ++
  EVM.write 16 0x3060205260f260205f6024601c5f5460 ++
  EVM.write 9 0x9e565b600155607b56

theorem fixedCountSupported : TotalImage fixedCount :=
  totalImage (limit := 256) (by decide +kernel)

-- A reachable unsupported opcode instead of acquiring or releasing the lock.
example : Local.check (fixedCount.set 128 0xfa) = false := by decide +kernel
example : Local.check (fixedCount.set 94 0xfa) = false := by decide +kernel
-- The remote peer is excluded specifically because it reaches STATICCALL.
example : Local.check oracleCache = false := by decide +kernel
example : Local.check (oracleCache.set 160 0) = true := by decide +kernel
-- No storage-only certificate for a transient prefix. Shape requirements
-- remain mandatory, and a loaded transient word is not a known jump target.
example : analyze fixedCount 256 0 [] = false := by decide +kernel
example : Local.check [0x5c] = false := by decide +kernel
example : Local.check [0x5f,0x5d] = false := by decide +kernel
example : Local.check [0x5f,0x5c,0x56] = false := by decide +kernel
example : Local.check [0x30,0x42,0x5d,0x3d,0x5c,0x47,0x5a] = true := by decide +kernel

#print axioms fixedCountSupported
#print axioms actualToken
#print axioms validate
end FormalEVM.TestLocalImages
