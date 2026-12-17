import FormalEVM.IR.Auto.Batch.ProjectAdmission

/-! Eligibility is a check on inputs, not on EVM success. Unknown or short
selectors, low gas and read-only calls are still classified by the image. -/
namespace TestProjectAdmission
open FormalEVM World IR.Auto IR.Auto.Batch.ProjectReplay.ProjectSymbolic

def call (x : Address) : ServiceReplay.Request :=
  {frame := ⟨x,x,45,0,[0xfe],0,true⟩, opening := some {}}

def allowed := eligible (σ := Unit) [] [] [] 21 [(1,22),(1,23)]

#guard allowed []
#guard allowed [call 21,call 22,call 23,call 21]
#guard allowed (List.replicate 128 (call 22))
#guard !allowed [call 21,call 24]
#guard !allowed [call 22,{call 21 with frame.codeAt := 22}]
#guard !allowed [call 21,{call 23 with frame.value := 1}]
#guard !allowed [{call 22 with keep := false},call 21]
#guard !allowed [call 23,{call 21 with fee := some 0}]

end TestProjectAdmission
