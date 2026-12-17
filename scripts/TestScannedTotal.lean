import FormalEVM.IR.Auto.Batch.Total

namespace FormalEVM.TestScannedTotal
open IR.Auto.Batch.Timed

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

-- Fixed void update with a checked addition, an ordinary guard and two
-- typed failures. The first selector includes all three call opcodes.
private def image : EVM.Bytes :=
  EVM.write 24 0x5f5c6014575f3560e01c806312345678146018575b5f5ffd ++
  EVM.write 24 0x5b5034604436101760145760015f5d60043560a01c601457 ++
  EVM.write 24 0x3360043518605a57602435156014576024355f5481019081 ++
  EVM.write 24 0x1060145760148111607157805f555f5f5d005b635bf1f4fa ++
  EVM.write 24 0x5f52336020526004356040526044601cfd5b63fe1234565f ++
  EVM.write 24 0x52806020525f54604052602435606052336080526084601c ++
  EVM.write 1 0xfd

example {σ : Type} {ctor : DSL.Fixed.Constructor σ} {boot plan slots inv router events ds gs ready}
    (v : Certified boot image plan ctor slots inv router events ds gs ready) :
    Total boot image plan ctor slots inv router ds gs ready :=
  v.totalScanned (by decide +kernel)

-- Replace the PUSH4 with executable CALL, DELEGATECALL or STATICCALL.
#guard image[91]? == some 0x63
#guard [0xf1, 0xf4, 0xfa].all fun op => !World.Execution.Coverage.localOnly (image.set 91 op)

end FormalEVM.TestScannedTotal
