import FormalEVM.Market.Code
import FormalEVM.IR.GatedService
import FormalEVM.Exchange.Service

namespace FormalEVM.Market
open EVM IR
set_option maxRecDepth 80000
set_option maxHeartbeats 80000000

def plan : Bucket.Plan := {
  mode := .divisor 31
  methods := [
    ⟨0x66d38203, 931⟩,
    ⟨0x422f1043, 1501⟩,
    ⟨0xf88bf15a, 1774⟩,
    ⟨0xf39b5b9b, 2006⟩,
    ⟨0xad65d76d, 2020⟩,
    ⟨0x6b1d4db7, 2052⟩,
    ⟨0x0b573638, 2066⟩,
    ⟨0x95e3c50b, 2098⟩,
    ⟨0x7237e031, 2114⟩,
    ⟨0x013efd8b, 2148⟩,
    ⟨0xd4e4841d, 2164⟩,
    ⟨0xddf7e1a7, 2595⟩,
    ⟨0xf552d91b, 2659⟩,
    ⟨0xb040d545, 2875⟩,
    ⟨0xf3c0efe9, 2939⟩,
    ⟨0xb1cb43bf, 2629⟩,
    ⟨0xec384a3e, 2702⟩,
    ⟨0xea650c7d, 2909⟩,
    ⟨0x981a1327, 2982⟩,
    ⟨0xcd7724c3, 1078⟩,
    ⟨0x59e94862, 1107⟩,
    ⟨0x95b68fe7, 1136⟩,
    ⟨0x2640f62c, 1165⟩,
    ⟨0x9d76ea58, 995⟩,
    ⟨0x966dae0e, 979⟩,
    ⟨0x70a08231, 591⟩,
    ⟨0xa9059cbb, 786⟩,
    ⟨0x23b872dd, 751⟩,
    ⟨0x095ea7b3, 668⟩,
    ⟨0xdd62ed3e, 620⟩,
    ⟨0x06fdde03, 1007⟩,
    ⟨0x95d89b41, 1036⟩,
    ⟨0x313ce567, 1061⟩,
    ⟨0x18160ddd, 578⟩]
  fallback := some 2198 }

theorem checked : GatedBucket.check code plan = true := by decide +kernel
theorem wired : ServiceRoute.Covers DSL.Exchange.Full.program plan :=
  Exchange.Service.Full.linked

theorem installed : World.Execution.Gate.Installed code reject :=
  GatedBucket.installed checked

theorem bounded : GatedBucket.bounded plan 3 = true := by decide +kernel

end FormalEVM.Market
