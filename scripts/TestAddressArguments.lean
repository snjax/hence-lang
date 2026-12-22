import Hence.ThreePool.AddressArguments
import Hence.DSL.Fixed.Send
import Hence.IR.Auto.Batch.JournalParticipants
import Hence.ThreePool.Linked

namespace Hence.Tests.AddressArguments
open DSL.Fixed DSL.ThreePool

example : LocalArguments methods := ThreePool.localArguments

abbrev pay (foreignAddress : Bool) : List (Endpoint Nat) :=
  [action "pay" [.scalar .uint] (fun s c n => show Flow (Result Nat) from do
     transferFrom s c.sender c.self n
     transfer s (if foreignAddress then n else c.self) n
     pure ⟨s,[],[]⟩)]

def good := pay false
def bad := pay true

example : LocalArguments good := by verify_local_args good with [transfer,transferFrom,send]
example : True := by
  fail_if_success
    have badSource : LocalArguments bad := by
      verify_local_args bad with [transfer,transferFrom,send]
  trivial

abbrev probe (malformed returned : Bool) : List (Endpoint Nat) :=
  [query "probe" [] .uint (fun s c => .call ⟨s,Assets.totalSupply,[]⟩ fun
    | .malformed => Assets.read ⟨s,Assets.balanceOf,[if malformed then s else c.sender]⟩
    | .returned [n] => Assets.read ⟨s,Assets.balanceOf,[if returned then n else c.self]⟩
    | _ => .fail)]

def safe := probe false false
def afterMalformed := probe true false
def afterReturn := probe false true

example : LocalArguments safe := by verify_local_args safe with [Assets.read]
example : True := by
  fail_if_success
    have badSource : LocalArguments afterMalformed := by
      verify_local_args afterMalformed with [Assets.read]
  trivial

example : True := by
  fail_if_success
    have badSource : LocalArguments afterReturn := by
      verify_local_args afterReturn with [Assets.read]
  trivial

def batch : Header := ⟨"batch",[.vector .address 2,.scalar .uint],[],false⟩

example : scopeArgs 1 2 batch.layout [2,1,999] := ⟨.inr rfl,.inl rfl,trivial⟩
example : ¬ scopeArgs 1 2 batch.layout [2,999,1] := by
  simp [batch, Header.layout, Field.layout, scopeArgs]
example : ¬ scopeArgs 1 2 batch.layout [2,1] := by
  simp [batch, Header.layout, Field.layout, scopeArgs]
example : ¬ scopeArgs 1 2 batch.layout [2,1,999,0] := by
  simp [batch, Header.layout, Field.layout, scopeArgs]

-- Replay the same composition used by a generated deployment. The deployment
-- assumptions are parameters, so the test covers more than the saved sample.
open IR.Auto.Batch IR.Auto.FrameProof IR.Auto.Batch.ProjectReplay IR.Auto.Batch.JournalReplay
set_option maxRecDepth 32000
set_option maxHeartbeats 1200000

abbrev images := [CurveLP.code,Token.code,Token.code,Token.code]
example {peers : Images} {txs : List Transaction} {roots : List Root} {lp : World.Address}
    {scope : Type} {catalog : Leaf.Catalog scope} {calls : Accounting} {accepts : ExceptionSet}
    (network : Remote.networkChecks ThreePool.code ThreePool.roles images = true)
    (active : FromActivation ThreePool.init ThreePool.code ThreePool.creationPlan DSL.ThreePool.init
      ThreePool.storage ThreePool.Bounds ThreePool.plan DSL.ThreePool.methods ThreePool.groups
      ThreePool.Ready ThreePool.peerAddresses images calls peers txs)
    (journal : NetworkFromActivation ThreePool.init ThreePool.code ThreePool.creationPlan DSL.ThreePool.init
      ThreePool.storage ThreePool.Bounds ThreePool.plan DSL.ThreePool.methods ThreePool.groups
      ThreePool.Ready peers txs roots)
    (present : installed ThreePool.init ThreePool.code peers txs lp catalog = true)
    (others : localPeers roots lp = true)
    (exposed : access ThreePool.init ThreePool.code peers txs roots = true)
    (ordinary : ∀ f : World.Frame, f.owner = lp → f.codeAt = f.owner → ¬ accepts (World.Pure.input f) →
      ∃ r ∈ roots, r.permits f) :
    ParticipantFrames (deploy ((ThreePool.init,ThreePool.code)::peers) txs roots) lp ThreePool.roles images :=
  foreignParticipants (c := catalog) (accepts := accepts) ThreePool.certified ThreePool.fixedPeers
    ThreePool.routed ThreePool.localArguments (Remote.networkPeers.sound ((Bool.and_eq_true _ _).mp network).2).2
    active journal present others (ThreePool.certified.network ThreePool.routed network) exposed ordinary
end Hence.Tests.AddressArguments
