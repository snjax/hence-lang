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

#print axioms actualToken
#print axioms validate
end FormalEVM.TestLocalImages
