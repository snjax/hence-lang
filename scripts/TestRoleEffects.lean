import FormalEVM.IR.Auto.Batch.RoleEffects
import FormalEVM.CurveLP.External
import FormalEVM.ThreePool.Roles

namespace FormalEVM.TestRoleEffects
open DSL.Fixed DSL.ThreePool IR.Auto IR.Auto.Batch FrameProof World.Execution
set_option maxRecDepth 16000

def effects : Remote.EffectLaw := fun caller req j f o =>
  CurveLP.External.profile.law caller req j f o ∨ TokenPeer.law Token.code caller req j f o

def codes := [CurveLP.code, Token.code, Token.code, Token.code]

-- Different implementations can be used at different positions. The
-- compiled runtime, complete ABI and actual subcall all remain bound.
theorem services : Remote.Services effects ThreePool.roles codes := by
  have lp : Remote.Service effects ThreePool.lpMethods CurveLP.code :=
    (CurveLP.External.effects (methods := ThreePool.lpMethods) (by decide +kernel)).service.weaken
      (fun _ _ _ _ _ h => .inl h)
  have coin : Remote.Service effects ThreePool.coinMethods Token.code :=
    (TokenPeer.effects (hs := ThreePool.coinMethods) (by decide +kernel)).service.weaken
      (fun _ _ _ _ _ h => .inr h)
  exact ⟨lp,coin,coin,coin,trivial⟩

-- No success condition on the outer receipt. Even an interrupted sequence
-- accounts for each child actually observed before execution stopped.
example {init rt plan ctor encode inv router events gs ready}
    (cert : Timed.Certified init rt plan ctor encode inv router events methods gs ready)
    {j a f o b} (step : Coverage.StrictStep router methods gs encode j a f o b)
    (loaded : Remote.pins j.ledger.code (ThreePool.peerAddresses a) codes = true) :
    Remote.Delivered effects j.ledger.code f.owner [] o.observed :=
  cert.boundRoles ThreePool.routed services step loaded

-- Stronger generator target. All actual children remain linked even if
-- the enclosing frame ultimately fails and discards the pending state.
example {init rt plan ctor encode inv router events gs ready}
    (cert : Timed.Certified init rt plan ctor encode inv router events methods gs ready) :
    Timed.ThreadedRoles router methods gs encode ThreePool.peerAddresses codes effects :=
  cert.threadedRoles ThreePool.routed services

-- Initial storage is supplied once. Each split leaves the next child
-- anchored at the pending outcome of the first one, not at its parent.
example {P images caller j final x xs} (h : Remote.Threaded P images caller final j [])
    (observed : final.observed = x :: xs)
    {keys s} (neq : x.frame.owner ≠ caller)
    (rep : Token.Represents keys (project j x.frame.owner) s) :
    ∃ req k o, Token.Represents keys (project k x.frame.owner) s ∧
      Remote.Child images caller req k x.frame ∧ run k x.frame = some o ∧
      P caller req k x.frame o ∧ Remote.Threaded P images caller final o.pending (x :: o.observed) := by
  obtain ⟨req,k,o,_,slots,child,_,ran,response,_,_,_,_,tail⟩ :=
    h.firstChild (x := x) (xs := xs) observed
  exact ⟨req,k,o,slots.storage.token neq rep,child,ran,response,tail⟩

-- A role cannot be silently discharged by a proof for the other peer.
example : TokenPeer.supports ThreePool.lpMethods = false := by decide +kernel
example : CurveLP.External.supports ThreePool.coinMethods = false := by decide +kernel
example : TokenPeer.supports [{Assets.transfer with outputs := [.scalar .uint]}] = false :=
  by decide +kernel
example : Remote.pins (fun _ => Token.code) [60,30,40,50] codes = false := by decide +kernel

-- The first constituent of a nonempty delivery is a real answer satisfying
-- the law. Descendants are a suffix of the first segment.
example {images caller x obs} (h : Remote.Delivered effects images caller [] (x :: obs)) :
    ∃ req j o, Remote.Child images caller req j x.frame ∧
      run j x.frame = some o ∧ effects caller req j x.frame o ∧
      x.exit = o.exit ∧ x.gasLeft = o.gasLeft := by
  obtain ⟨req,j,o,_,child,_,ran,response,_,exit,gas,_⟩ :=
    Remote.Delivered.firstChild (front := []) (x := x) (xs := obs) h
  exact ⟨req,j,o,child,ran,response,exit,gas⟩

end FormalEVM.TestRoleEffects
