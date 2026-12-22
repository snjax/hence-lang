import Hence.CurveLP.Arguments
import Hence.IR.Auto.Batch.JournalClosed
import Hence.ThreePool.Linked
import Hence.CurveLP.Wire

namespace Hence.Tests.ParticipantInputs
open IR.Auto IR.Auto.Batch IR.Auto.Batch.ProjectReplay IR.Auto.Batch.JournalReplay
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

def lp : World.Address := 11
def coins : List Book := [⟨12,19⟩,⟨13,19⟩,⟨14,19⟩]
def who := [11,12,13,14,19,20,21]

def root (dst sender : World.Address) (sig : Nat) (args : List Nat)
    (keep := true) (extra : EVM.Bytes := []) : ServiceReplay.Request :=
  { frame := ⟨dst,dst,sender,0,EVM.write 4 sig ++ FrameProof.payload args ++ extra,90000,false⟩, keep }

def checked := Participants.preflight who lp coins

-- LP spender, owner, and token recipient are all independently checked
-- even if the outer caller will subsequently discard the receipt.
example : checked [root lp 19 0x095ea7b3 [22,10] false] = false := by native_decide
example : checked [root lp 19 0xdd62ed3e [22,21]] = false := by native_decide
example : checked [root lp 19 0xdd62ed3e [20,22]] = false := by native_decide
example : checked [root lp 19 0x23b872dd [22,21,10]] = false := by native_decide
example : checked [root 12 19 0x23b872dd [20,22,10]] = false := by native_decide
example : checked [root 13 19 0x095ea7b3 [22,10]] = false := by native_decide
example : checked [root 14 19 0x70a08231 [22]] = false := by native_decide
example : checked [root 20 22 0x3df02124 [0,1,5,0]] = false := by native_decide
example : checked [root 22 19 0x3df02124 [0,1,5,0]] = false := by native_decide

-- Neither a large amount nor trailing bytes should expand the book.
def seeds := [root lp 19 0x1652e9fc [20], root lp 19 0x095ea7b3 [21,2^256-1] false,
  root 12 19 0x23b872dd [20,21,22] true (EVM.write 32 22),
  root 13 19 0xa9059cbb [20,22], root 14 19 0xdd62ed3e [21,19],
  root 20 19 0x3df02124 [0,1,22,0]]

example : Participants.derive lp coins seeds = [19,11,21,12,20,13,14] := by native_decide
example : checked seeds = true := by native_decide
example : Participants.ready who coins = true := by native_decide
example : Participants.ready [11,12,13,14,20,21] coins = false := by native_decide

-- 12 peer headers, including mint and burn. The checker fails closed if
-- dispatch could interpret a numeric argument as an address.
example : Participants.abiOK ThreePool.roles CurveLP.textSource.owner = true := by decide +kernel
example : Participants.abiOK [[⟨"transfer",[.scalar .uint,.scalar .uint],[],false⟩]]
    CurveLP.textSource.owner = false := by decide +kernel

attribute [local irreducible] Dynamic.Installed

abbrev images := [CurveLP.code,Token.code,Token.code,Token.code]
example {peers : Images} {txs : List Transaction} {roots : List Root}
    {books : List Book} {initial : DSL.State}
    (network : NetworkFromActivation ThreePool.init ThreePool.code ThreePool.creationPlan DSL.ThreePool.init
      ThreePool.storage ThreePool.Bounds ThreePool.plan DSL.ThreePool.methods ThreePool.groups
      ThreePool.Ready peers txs roots)
    (origins : BooksFromActivation ThreePool.init ThreePool.code peers txs books)
    (family : AuthoredOn (deploy ((ThreePool.init,ThreePool.code)::peers) txs roots) lp
      CurveLP.External.withKeys initial CurveLP.textSource (CurveLP.Accepts .set_name)
      (fun _ => CurveLP.External.rejection))
    (present : installed ThreePool.init ThreePool.code peers txs lp CurveLP.External.catalog = true)
    (total : ExceptTotal (deploy ((ThreePool.init,ThreePool.code)::peers) txs roots) lp
      (CurveLP.Accepts .set_name))
    (stable : StableRole (deploy ((ThreePool.init,ThreePool.code)::peers) txs roots) lp CurveLP.textSource.key)
    (query : QueriesFromActivation ThreePool.init ThreePool.code ThreePool.creationPlan DSL.ThreePool.init
      ThreePool.storage ThreePool.Bounds ThreePool.plan DSL.ThreePool.methods ThreePool.groups
      ThreePool.Ready peers txs roots lp CurveLP.code ThreePool.authorized)
    (frames : ParticipantFrames (deploy ((ThreePool.init,ThreePool.code)::peers) txs roots)
      lp ThreePool.roles images)
    (exposed : access ThreePool.init ThreePool.code peers txs roots = true)
    (ordinary : ∀ f : World.Frame, f.owner = lp → f.codeAt = f.owner →
      ¬ CurveLP.Accepts .set_name (World.Pure.input f) → ∃ r ∈ roots, r.permits f) :
    Participants.Closed ThreePool.init ThreePool.code ThreePool.creationPlan DSL.ThreePool.init
      ThreePool.storage ThreePool.Bounds ThreePool.plan DSL.ThreePool.methods ThreePool.groups
      ThreePool.Ready peers txs roots lp books CurveLP.External.withKeys initial
      CurveLP.textSource (CurveLP.Accepts .set_name) (fun _ => CurveLP.External.rejection) ∧
    Participants.Closed ThreePool.init ThreePool.code ThreePool.creationPlan DSL.ThreePool.init
      ThreePool.storage ThreePool.Bounds ThreePool.plan DSL.ThreePool.methods ThreePool.groups
      ThreePool.Ready peers txs roots lp books CurveLP.External.withKeys initial
      CurveLP.textSource (CurveLP.Accepts .set_name) (fun _ => CurveLP.External.rejection) .ordinary ∧
    Participants.Closed ThreePool.init ThreePool.code ThreePool.creationPlan DSL.ThreePool.init
      ThreePool.storage ThreePool.Bounds ThreePool.plan DSL.ThreePool.methods ThreePool.groups
      ThreePool.Ready peers txs roots lp books CurveLP.External.withKeys initial
      CurveLP.textSource (CurveLP.Accepts .set_name) (fun _ => CurveLP.External.rejection)
      (.decoded (Dynamic.fields DSL.CurveLP.rename.params) (CurveLP.price .set_name + 214)) :=
  by
    have abi : Participants.abiOK ThreePool.roles CurveLP.textSource.owner = true := by decide +kernel
    have reader := CurveLP.installedArguments
    unfold CurveLP.InstalledArguments at reader
    have withoutSetup := Participants.closedDecoded network origins family stable query frames exposed ordinary abi total present reader
    exact ⟨Participants.closed network origins family stable query frames exposed ordinary abi,
      Participants.closedOrdinary network origins family stable query frames exposed ordinary abi total,
      withoutSetup⟩
end Hence.Tests.ParticipantInputs
