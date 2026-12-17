import FormalEVM.IR.Auto.Batch.Activation

/-! Minimal deployment setup for testing activation without the production
    profiles. The same bytecode is deployed twice at distinct addresses. -/
namespace TestActivation
open FormalEVM DSL.Fixed IR.Auto.Batch ProjectReplay

private def code : EVM.Bytes := [0x42, 0x5f, 0x55, 0x00]
private def init := EVM.write 29 0x6100213818341715600f575b5f5ffd5b61000461001d5f396100045ff3 ++ code
private def deploy : Transaction :=
  ⟨some 0, 101, 202, [], 100000, 54324, 10, .returned code, [], []⟩
private def other : Transaction := {deploy with deploy := some 1, target := 303}
private def peerCall : Transaction :=
  ⟨none, 101, 303, EVM.write 4 0x266cf109, 100000, 43168, 20, .returned [], [], []⟩
private def plan : Timed.Plan := {types := [], nonzero := [], delay := 0, slot := 0, writes := []}

private def active (txs : List Transaction) (peer := 303) (images := [code]) :=
  activation init code plan (boot [] fun _ => .done peer) (fun a => [a]) images [(init,code)] txs

#guard active [other,deploy]
#guard active [other,peerCall,deploy]
-- An arbitrary suffix cannot repair an incomplete initialization.
#guard !active [deploy,other]
#guard !active [other]
#guard !active [other,deploy] 304
#guard !active [other,deploy] (303 + 2^160)
#guard !active [other,deploy] (images := [[0x00]])
#guard !active [other,deploy] (images := [code,code])
#guard !active [{other with used := other.used + 1},deploy]
#guard !active [other,{peerCall with result := .reverted []},deploy]
#guard !active [other,{deploy with used := deploy.used + 1}]
#guard !active [other,{deploy with target := 3}]
#guard !active [other,{deploy with target := other.target}]
#guard !activation init code plan (boot [] fun _ => (.fail : Flow Nat)) (fun a => [a])
  [code] [(init,code)] [other,deploy]

private def permits (peer : ProjectReplay.Root) :=
  access init code [(init,code)] [other,deploy] [peer]

#guard permits ⟨303,code,none⟩
#guard !permits ⟨304,code,none⟩
#guard !permits ⟨303,[0x00],none⟩
#guard !permits ⟨303,code,some [0x266cf109]⟩
#guard !publicRoles [⟨303,[0xf1],none⟩] (fun _ => [0xf1])
#guard !publicRoles [⟨3,code,none⟩] (fun _ => code)

private def incoming : World.Frame :=
  ⟨303,303,101,0,EVM.write 4 0x266cf109,0,true⟩
private def exposed : ProjectReplay.Root := ⟨303,code,some [0x266cf109]⟩

-- Membership is only a domain check. It cannot substitute for publicRoles.
example : exposed.admits incoming := by
  unfold ProjectReplay.Root.admits exposed
  decide
example : ¬exposed.admits {incoming with data := EVM.write 4 0x266cf108} := by
  unfold ProjectReplay.Root.admits exposed
  decide
example : ¬exposed.admits {incoming with codeAt := 304} := by
  unfold ProjectReplay.Root.admits exposed
  decide

end TestActivation
