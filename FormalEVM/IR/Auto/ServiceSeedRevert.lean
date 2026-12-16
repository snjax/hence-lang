import FormalEVM.IR.Auto.ServiceLPRevert
import FormalEVM.IR.Auto.ServiceSeedResult

/-! A registry call can be declined, return unusable data or identify a
    different pool. A successful lookup hands off to ordinary LP payment. -/
namespace FormalEVM.IR.Auto.ServiceLiquidityEntry
open World World.Execution ServiceSeed ServicePaymentResult
open Market.LiquidityTerms DSL.Exchange.Full
set_option maxRecDepth 18000
set_option maxHeartbeats 200000
attribute [local irreducible] run project EVM.read

variable {code : EVM.Bytes} {j : State} {p : Process} {target token : Address}
  {bad perform gas : Nat} {seed : Site} {o : Outcome} {bs : EVM.Bytes} {st : DSL.State}
  {raw : List Nat}

theorem seedDeclined (checked : ServiceSeed.Certificate code bad seed)
    (shared : ServicePayout.Shared code bad perform gas)
    (img : image p = code) (direct : p.env.codeAt = p.env.owner)
    (before : p.observations = []) (asset : DSL.Exchange.token st = token.val)
    (factory : DSL.Exchange.factory st = target.val)
    (eq : ServiceFirstIssue.result raw imports code seed perform gas j p target token = some o)
    (stop : o.exit = .reverted bs) :
    Declined p.env.owner o bs st (registryModel (Exchange.ambient p.journal p.env) st
      p.env.sender.val (amount (Pure.input p.env)) false) := by
  unfold ServiceFirstIssue.result ServiceSeed.outcome at eq
  unfold Declined
  dsimp only at eq
  obtain ⟨static,eq⟩ := Revert.low eq stop
  obtain ⟨_,eq⟩ := Revert.low eq stop
  obtain ⟨_,eq⟩ := Revert.low eq stop
  unfold invoke at eq
  obtain ⟨_,eq⟩ := Revert.low eq stop
  split at eq
  · obtain ⟨empty,_,seen,_⟩ := Revert.rejected eq stop
    change o.observed = p.observations at seen
    rw [seen,before]
    refine ⟨empty,_,_,.stop .nil (.nil [])
      (.declined (req:=Exchange.Factory.request target token)),?_⟩
    intro extra
    simp only [registryModel,asset,factory]
    rfl
  obtain ⟨a,ran,eq⟩ := Option.bind_eq_some_iff.mp eq
  dsimp only at eq
  let q := registryCall p seed token
  let u := StaticRead.finish q target (Exchange.Factory.query token) [seed.registry] a
  have reads : ServiceRouteSource.Reads p.env.owner [Exchange.Factory.reply a.exit]
      [.call (Exchange.Factory.request target token) (Exchange.Factory.reply a.exit)] u.observations := by
    change ServiceRouteSource.Reads _ _ _ (p.observations ++ (_ :: a.observed))
    rw [before,List.nil_append,←List.append_nil a.observed]
    exact .cons ran (checked.blocked (target:=target) (asset:=token) img direct ran)
      (ServiceRouteSource.observedFactory (q:=q) (a:=a) rfl) .nil
  cases dec : StaticRead.answer a.exit with
  | none =>
    simp only [dec] at eq
    obtain ⟨empty,_,seen,_⟩ := Revert.rejected eq stop
    change o.observed = u.observations at seen
    rw [seen]
    refine ⟨empty,_,_,.reads reads,?_⟩
    intro extra
    unfold StaticRead.answer at dec
    cases h : Wire.decode .address a.exit <;> rw [h] at dec <;> first
      | contradiction
      | simp [registryModel,asset,factory,Exchange.Factory.reply,h,Wire.Decoded.reply,Liquidity.ask] <;> rfl
  | some n =>
    have replyEq : Exchange.Factory.reply a.exit = .abi (.returned n) := by
      unfold Exchange.Factory.reply
      unfold StaticRead.answer at dec
      cases h : Wire.decode .address a.exit <;> rw [h] at dec <;> simp [StaticRead.value] at dec
      rw [dec]; rfl
    rw [replyEq] at reads
    have fit : Liquidity.registry.output.fits n = true := reads.firstFits
    simp only [dec] at eq
    obtain ⟨_,eq⟩ := Revert.low eq stop
    unfold reply at eq
    dsimp only at eq
    split at eq
    next yes =>
      change p.env.owner.val = n at yes
      subst n
      obtain ⟨_,eq⟩ := Revert.low eq stop
      obtain ⟨_,eq⟩ := Revert.low eq stop
      let b := Gate.back u seed.registry [p.env.owner.val] 65
      have r := ServiceSeedResult.witnessed (p:=p) (seed:=seed) (target:=target) (token:=token)
        (Bool.eq_false_iff.mpr static) ran dec
      have ready : Open code b := ⟨r.img.trans img,by unfold b u q; rw [r.frame]; exact direct,r.busy,r.rw⟩
      have paying : Open code (collecting (minting b seed) seed) :=
        ⟨ready.img,ready.direct,ready.busy,ready.rw⟩
      have paid := ServiceLPResult.issue_reverted shared paying asset (EVM.read_lt 32 _) eq stop
      change Reverted b _ _ _ (Liquidity.collect (ServiceTradeEntry.ambient (snapshot b)) _
        p.env.sender.val (amount (Pure.input p.env)) (snapshot p).balance false) at paid
      have snap : snapshot b = snapshot p := r.snap
      rw [snap] at paid
      obtain ⟨empty,rs,tr,suffix,sem⟩ := paid
      have own : b.env.owner = p.env.owner := r.owner
      have obs : b.observations = u.observations := rfl
      rw [own,obs] at suffix
      refine ⟨empty,_,_,suffix reads,?_⟩
      intro extra
      have yes : p.env.owner.val = (Exchange.ambient p.journal p.env).self := rfl
      simp only [registryModel,List.cons_append,List.nil_append,Liquidity.ask,asset,factory,fit,←yes,↓reduceIte]
      exact sem extra [.call (Exchange.Factory.request target token) (.abi (.returned p.env.owner.val))]
    next no =>
      change ¬p.env.owner.val = n at no
      obtain ⟨empty,_,seen,_⟩ := Revert.rejected eq stop
      change o.observed = u.observations at seen
      rw [seen]
      refine ⟨empty,_,_,.reads reads,?_⟩
      intro extra
      have other : n ≠ (Exchange.ambient p.journal p.env).self := Ne.symm no
      simp only [registryModel,List.cons_append,List.nil_append,Liquidity.ask,asset,factory,fit,other,↓reduceIte]
      rfl

end FormalEVM.IR.Auto.ServiceLiquidityEntry
