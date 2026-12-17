import FormalEVM.ThreePool.Linked

namespace FormalEVM.TestRoleAssets
open DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed FrameProof World.Execution
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

def codes := [CurveLP.code, Token.code, Token.code, Token.code]

-- Exercise the same four actual images and the same service check as
-- verify_three_pool. The previous token-only catalog rejects mutable LP calls.
example : Calls.checkRoles ThreePool.roles codes = false := by decide +kernel

theorem delivered : ThreePool.Linked ThreePool.init ThreePool.code CurveLP.code Token.code :=
  ThreePool.link (by native_decide)

example : AssetHistory ThreePool.init ThreePool.code ThreePool.creationPlan DSL.ThreePool.init
    ThreePool.peerAddresses codes CurveLP.External.profile :=
  delivered.2.2.2.2.2.2.2.2.1

example : CurveLP.InstalledArguments CurveLP.code :=
  delivered.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1

example : CurveLP.InstalledGuard CurveLP.code :=
  delivered.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1

example : CurveLP.InstalledWrites CurveLP.code :=
  delivered.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1

example : CurveLP.InstalledText CurveLP.code :=
  delivered.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1

example : ThreePool.Rename ThreePool.code CurveLP.code :=
  delivered.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2

#print axioms ThreePool.rename
#print axioms ThreePool.authorizedByPool

-- The caller's other slots, including balances, need no invariant.
-- Authorization is checked against the current owner and the actual issuer.
example (j : State) (f : World.Frame) (pool : World.Address) (s : DSL.ThreePool.Pool)
    (native : World.Calls.precompile f.codeAt = false) (img : j.ledger.code f.codeAt = CurveLP.code)
    (normal : World.Calls.precompile pool = false) (deployed : j.ledger.code pool = ThreePool.code)
    (state : ThreePool.Ready s (project j pool))
    (header : CurveLP.Accepts .set_name (World.Pure.input f))
    (issuer : (project j f.owner).current 0 = pool.val) :
    ∃ o, run j f = some o ∧ (o.exit.success = true → ¬Gate.locked j pool ∧ f.sender.val = s.owner) := by
  obtain ⟨o,ran,quiet | queried⟩ :=
    ThreePool.authorizedByPool j f pool s native img normal deployed state header issuer
  · exact ⟨o,ran,fun ok => False.elim (Bool.noConfusion (quiet.2.symm.trans ok))⟩
  · obtain ⟨_,_,_,_,_,authorized⟩ := queried
    exact ⟨o,ran,fun ok => ⟨(authorized ok).1,(authorized ok).2.1⟩⟩

example : NetworkRoles ThreePool.code ThreePool.Ready ThreePool.peerAddresses codes :=
  delivered.2.2.2.2.2.2.2.2.2.2.2.2.2.2

-- An alias between the LP and a managed ERC20 cannot meet both pins.
example : Remote.pins (fun x => if x.val = 60 then CurveLP.code else Token.code)
    [60,30,40,60] codes = false := by decide +kernel

variable {caller lp coin : World.Address} {live : World.Address → LP.Scope}
    {images : Remote.Images} {keys : Calls.Keys} {peers : Calls.Peers}
    {book last : Calls.Books} {o : Outcome} {vs : List Calls.Visit}

-- A failed outer frame undoes all of its successful inner writes.
-- Both peer representations are available in the same actual pending ledger.
example (statement : Calls.StatementsBy
      (Calls.Backed CurveLP.External.profile live images peers keys caller)
      (Calls.Movement CurveLP.External.profile live keys caller) [o] [vs] book last)
    (failed : o.exit.success = false)
    (lpSeen : peers lp) (lpImage : images lp = CurveLP.code)
    (coinSeen : peers coin) (coinImage : images coin = Token.code) :
    last = book ∧
    (project o.pending lp).current 1 = DSL.LP.supply (book lp) ∧
    (∀ a, a < 2^160 → (project o.pending lp).current (LP.units a) = DSL.LP.balance (book lp) a) ∧
    Token.Represents (keys coin) (project o.pending coin) (book coin) := by
  cases statement with
  | cons _ post tail =>
    simp only [Calls.settle,failed,Bool.false_eq_true,↓reduceIte] at post tail
    cases tail
    have a := (post lp lpSeen).2
    have b := (post coin coinSeen).2
    unfold Calls.Holds at a b
    have diff : CurveLP.code ≠ Token.code := by decide +kernel
    rw [lpImage,ite_eq_right diff] at a
    rw [coinImage,ite_eq_left rfl] at b
    exact ⟨rfl,a.2.ledger.total,a.2.ledger.funds,b.2⟩

-- Classification cannot swap the implementations even for identical selectors.
example {v : Calls.Visit} (effect : Calls.Movement CurveLP.External.profile live keys caller v book last)
    (erc : v.entry.ledger.code v.frame.codeAt = Token.code) :
    Calls.Change keys v book last := by
  cases effect with
  | coin _ h => exact h
  | leaf code _ _ =>
    have diff : CurveLP.code ≠ Token.code := by decide +kernel
    exact False.elim (diff (code.symm.trans erc))

end FormalEVM.TestRoleAssets

namespace FormalEVM.TestRoleAssets
open IR.Auto.Dynamic

-- Each slot must come from the layout. The inferred effect alone could
-- otherwise silently follow a backend that writes a different slot.
example : True := by
  fail_if_success
    have wrong : ({CurveLP.textLayout with first := CurveLP.symbolKey, second := CurveLP.nameKey}).Matches CurveLP.storageEffect 64 32 := by
      apply TextLayout.check (by decide) (by decide)
      intro i e s a b
      rfl
  trivial

example : ({CurveLP.textLayout with first := CurveLP.extraKey}).apart = false := by decide +kernel

end FormalEVM.TestRoleAssets
