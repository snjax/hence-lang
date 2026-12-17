import FormalEVM.IR.Auto.Batch.MixedTokens
import FormalEVM.IR.Auto.Batch.FixedBooks

/-! Minimal deployment setup for testing activation without the production
    profiles. The same bytecode is deployed twice at distinct addresses. -/
namespace TestActivation
open FormalEVM DSL.Fixed IR.Auto.Batch ProjectReplay

private def code : EVM.Bytes := [0x42, 0x5f, 0x55, 0x00]
private def init := EVM.write 29 0x6100213818341715600f575b5f5ffd5b61000461001d5f396100045ff3 ++ code
private def deploy : Transaction :=
  ⟨some 0, 101, 202, [], 100000, 54324, 10, .returned code, [], [],[],[]⟩
private def other : Transaction := {deploy with deploy := some 1, target := 303}
private def peerCall : Transaction :=
  ⟨none, 101, 303, EVM.write 4 0x266cf109, 100000, 43168, 20, .returned [], [], [],[],[]⟩
private def plan : Timed.Plan := {types := [], nonzero := [], delay := 0, slot := 0, writes := []}

private def active (txs : List Transaction) (peer := 303) (images := [code]) :=
  activation init code plan (boot [] fun _ => .done peer) (fun a => [a]) images [(init,code)] txs

#guard active [other,deploy]
#guard active [other,peerCall,deploy]

-- Only the prefix through client creation matters to the network rule.
-- Its image checks scan opcodes, skipping PUSH data.
#guard validated [(init,code),(init,code)] [other,deploy,peerCall]
#guard validated [(init,code),(init,[0x60,0xf0,0])] [other,other,other,other,deploy]
#guard !validated [(init,code),(init,[0xf0])] [other,deploy]
#guard !validated [(init,[0xf0]),(init,code)] [other,deploy]
#guard !validated [(init,code),(init,code)] [other,peerCall,deploy]
#guard !validated [(init,code),(init,code)] [other]
#guard !validated [] []
#print axioms Timed.FixedNetwork.deployments
#print axioms ProjectReplay.networkFromActivation
#print axioms ProjectReplay.booksFromActivation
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

open World.Execution

-- A direct approve followed by an indirect transferFrom. Even if the
-- parent reverts, both entries are used to infer the storage domain.
private def token : Book := ⟨303,101⟩
private def approved : World.Frame :=
  {incoming with data := EVM.write 4 0x095ea7b3 ++ EVM.write 32 202 ++ EVM.write 32 12}
private def delegated : World.Frame :=
  {incoming with
    sender := 202
    data := EVM.write 4 0x23b872dd ++ EVM.write 32 101 ++ EVM.write 32 404 ++ EVM.write 32 7}
private def receipt : Outcome := ⟨{ledger := {state := {}}},.returned [],1,[]⟩
private def touched := frames [{frame := approved},{frame := {incoming with owner := 202,codeAt := 202}}]
  [receipt,{receipt with exit := .reverted [], observed := [⟨.call 0,delegated,.returned [],0⟩]}]

private def ledger (unexpected : Nat := 0) : World.Calls.Ledger Accounts :=
  {state := {current := fun target k => if target != 303 then 0 else
    if k == Token.balanceSlot 101 then DSL.Examples.Token.supply else
    if k == Token.balanceSlot 404 then unexpected else 0}}

#guard (domain token touched).map Token.Cell.key ==
  ([.balance 101,.allowance 101 202,.balance 101,.balance 404,.allowance 101 202] :
    List Token.Cell).map Token.Cell.key
#guard prepared token (ledger 0) (domain token touched)
#guard !prepared token (ledger 1) (domain token touched)
#guard !prepared ⟨303,102⟩ (ledger 0) (domain ⟨303,102⟩ touched)
#guard !checkBooks init code [(init,code)] [other,deploy] [token]
#guard !seeds [(init,code),(init,code)] [other,deploy] [token]
#guard !seeds [(init,code),(init,code)] [other] [token]

end TestActivation
