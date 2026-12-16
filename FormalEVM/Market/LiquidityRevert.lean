import FormalEVM.Market.LiquidityRefusal
import FormalEVM.IR.Auto.ServiceRevertHistory
import FormalEVM.IR.Auto.ServiceSeedRevert

/-! Lift the generated prefix and payment certificates to source refusals.
    The same proof applies to all parsed names, floors and price policies. -/
namespace FormalEVM.Market.Replay
open World World.Execution IR IR.Auto DSL.Exchange.Full
open ServiceReplay (passes SourceRevert)
open ServiceLiquidityEntry (Method Branch Declined)
open DSL.Exchange.Full.Liquidity (Matches frame)
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
attribute [local irreducible] run project EVM.read

variable {actions : List Nat} {boot body : EVM.Bytes} {base total : Nat} {w : Witness}
  {j : State} {f : Frame} {live : LP.Scope} {s : DSL.State} {p : DSL.Service.Program}
  {m : Method} {o : Outcome} {bs : EVM.Bytes} {g : ServiceReplay.Header}

theorem Chosen.header {d : Snapshot} {e : DSL.Service.Endpoint}
    (c : Chosen p d.input e) (allowed : ¬ ServiceReplay.denied p d.input)
    {h : ServiceReplay.Header} {ts : ServiceReplay.Targets}
    (matched : h.matchesSource p ts e = true) :
    (h.width ≤ d.input.data.length ∧ (h.payable = true ∨ d.input.value = 0)) ∧
    ServiceReplay.fits e.types d.input := by
  obtain ⟨xs,key,dec⟩ := c.args
  obtain ⟨size,typed,_⟩ := (ServiceRoute.decode_iff c.long).mp dec
  obtain ⟨_,_,width,pay⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp matched).1
  have value : p.payable e.name = true ∨ d.input.value = 0 := by
    simp only [ServiceReplay.denied,key] at allowed
    cases ep : p.payable e.name with
    | true => exact .inl rfl
    | false => exact .inr (Decidable.byContradiction fun sent => allowed ⟨ep,sent⟩)
  exact ⟨by simp only [width,pay]; exact ⟨size,value⟩,typed⟩

theorem LPGuards.passed
    (guards : LPGuards w.floor.minimum j f s (m.branch (project j f.owner)))
    (shape : liquidityGuards w = true)
    (rep : Exchange.Represents live (project j f.owner) s)
    (ok : g.width ≤ f.data.length ∧ (g.payable = true ∨ f.value = 0))
    (before : g.before = m.before w.lpLayout) :
    let d := snapshot (start j f)
    g.accepts d = true ∧ (m.branch (project j f.owner)).admits w.lpLayout d (project j f.owner) := by
  obtain ⟨_,_,minimum,_,_,common,funded,redeemed⟩ := of_decide_eq_true shape
  intro d
  have start : decide (g.width ≤ d.input.data.length ∧ (g.payable = true ∨ d.input.value = 0)) = true :=
    decide_eq_true ok
  simp only [ServiceReplay.Header.accepts,start,Bool.true_and,before]
  cases m with
  | issue =>
    simp only [Method.branch,Method.before,decide_eq_true_eq] at guards ⊢
    split at guards <;> rename_i branch
    · rw [ite_eq_left branch]
      obtain ⟨_,time,paid,value,reg,asset,amount⟩ := guards
      have pass : passes d (Method.issue.guards w.lpLayout) :=
        passes.subset (tested := [.after 2,.positive 1,.value]) ⟨time,paid,value,trivial⟩ common
      exact ⟨pass.1,branch,pass.2,minimum ▸ amount,rep.token ▸ asset,rep.factory ▸ reg⟩
    · rw [ite_eq_right branch]
      obtain ⟨_,time,paid,value,min⟩ := guards
      have pass : passes d (Method.issue.guards w.lpLayout) :=
        passes.subset (tested := [.after 2,.positive 1,.value]) ⟨time,paid,value,trivial⟩ common
      exact ⟨pass.1,branch,pass.2,passes.subset (tested := [.positive 0]) ⟨min,trivial⟩ funded⟩
  | burn =>
    obtain ⟨_,amount,time,eth,tokens,pos⟩ := guards
    exact ⟨rfl,rep.lp.total ▸ Nat.ne_of_gt pos,passes.subset (tested := [.positive 0,.after 3,.positive 1,.positive 2]) ⟨amount,time,eth,tokens,trivial⟩ redeemed⟩

private theorem sourceRevert {model : List DSL.Service.Answer → Liquidity.Verdict}
    {name : String} {e : DSL.Service.Entry} {args : List Nat}
    (rev : Declined f.owner o bs s model)
    (program : p.valid = true ∧ p.base.contract = DSL.Exchange.contract)
    (env : (Exchange.ambient j f).Valid) (valid : DSL.Exchange.Valid s)
    (clean : DSL.Ambient.Clean s)
    (key : ServiceRoute.route p (Pure.input f) = (.named name,args))
    (found : Market.Liquidity.Replay.Agrees (p.method name) e)
    (execute : ∀ rs, Matches (Exchange.ambient j f) s
      (e.execute f.value (frame (Exchange.ambient j f) s f.sender.val args f.readOnly) rs)
      (model rs)) : SourceRevert p j f s o bs := by
  obtain ⟨empty,rs,tr,seen,sem⟩ := rev
  obtain ⟨actual,lookup,same⟩ := found
  unfold SourceRevert
  rw [key]
  refine ⟨empty,_,_,seen,?_⟩
  intro extra out t
  have post := execute (rs ++ extra)
  rw [←same] at post
  exact (ServiceLimits.entry_admits_iff (o:=out) (t:=t) program.2 program.1 lookup env clean valid
    f.sender.isLt post).trans (by rw [sem]; cases extra <;> simp [Liquidity.stop,eq_comm])

open ServiceLiquidityEntry in
private theorem arrivalRevert {l : ServiceLiquidityEntry.Layout} {branch : Branch} {z : Cut}
    {first add remove : Nat}
    {cap : Nat} (path : Resolved body j f first add remove l g branch z cap)
    (img : j.ledger.code f.codeAt = body) (lock : Gate.Acquire body (branch.pc first add remove))
    (ran : run j f = some o) (stop : o.exit = .reverted bs) (free : ¬ Gate.locked j f.owner)
    (pass : g.accepts (snapshot (start j f)) = true ∧
      branch.admits l (snapshot (start j f)) (project j f.owner)) :
    f.readOnly = false ∧ ∃ t, Ready body j f first add remove l g branch t ∧ eval j t = some o := by
  obtain ⟨cost,_,out,eq,resume⟩ := path.complete (finish:=fun t result => eval j t = result)
    img lock (fun _ _ => rfl)
  rw [eq] at ran
  unfold ServiceLiquidityEntry.outcome at ran
  rw [ite_eq_right free,ite_eq_left pass] at ran
  obtain ⟨paid,done⟩ := Revert.low ran stop
  have rw := Bool.eq_false_iff.mpr (fun h => paid (.inl h))
  change out = some o at done
  rw [←done]
  exact ⟨rw,_,resume free pass rw (Nat.le_of_not_lt fun h => paid (.inr h))⟩

theorem Checked.liquidityRevert
    (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p)
    (selected : Chosen p (Pure.input f) (m.endpoint w.issueName w.burnName))
    (img : ServiceReplay.Installed body j f)
    (rep : Exchange.Represents live (project j f.owner) s)
    (env : (Exchange.ambient j f).Valid) (valid : DSL.Exchange.Valid s)
    (clean : DSL.Ambient.Clean s)
    (ran : run j f = some o) (stop : o.exit = .reverted bs)
    (free : ¬ Gate.locked j f.owner) (allowed : ¬ ServiceReplay.denied p (Pure.input f)) :
    SourceRevert p j f s o bs := by
  have program := h.program src
  by_cases guards : LPGuards w.floor.minimum j f s (m.branch (project j f.owner))
  case neg =>
    have rejected := h.liquidityRefused src selected img.image img.native rep guards
    exact rejected.sourceRevert env clean (by rw [program.2]; exact (valid.inject env).pre) ran stop
  obtain ⟨g,_,matched,before,path⟩ :=
    (h.lpPaths.resolve h.views.decoding h.lpSource src m).2 j f img.image img.native selected.hit
  have passed := guards.passed h.lpGuards rep
    (selected.header (d:=snapshot (start j f)) allowed matched).1 before
  have lock : Gate.Acquire body ((m.branch (project j f.owner)).pc w.acquireFirst
      w.addReserve.acquire w.removeReserve.acquire) := by
    cases m.branch (project j f.owner)
    · exact h.lpPaths.seedLock
    · exact h.lpPaths.addLock
    · exact h.lpPaths.removeLock
  obtain ⟨rw,t,r,eq⟩ := arrivalRevert path img.image lock ran stop free passed
  have stack := r.stack rep
  have state := r.represented rep
  have width : (snapshot t).balance < EVM.modulus := by rw [r.snap]; exact env.balance
  have cash : (snapshot t).input.value ≤ (snapshot t).balance := by rw [r.snap]; exact env.payment
  have direct : t.env.codeAt = t.env.owner := by rw [r.frame]; exact img.direct
  have owner : t.journal.ledger.code t.env.owner = body := by
    rw [←direct]; exact r.img
  have ambient : Exchange.ambient t.journal t.env = Exchange.ambient j f := by
    unfold Exchange.ambient; rw [r.ledger,r.frame]
  let token : Address := ⟨DSL.Exchange.token s,valid.metadata.token⟩
  let factory : Address := ⟨DSL.Exchange.factory s,valid.metadata.factory⟩
  let i := Pure.input f
  have fit (k : Nat) : Token.arg i k < 2^256 := EVM.read_lt 32 (i.data.drop k)
  have scope := Market.Liquidity.Replay.Source.bounded h.liquidity.parsed
  obtain ⟨_,parsed,_,issue,burn⟩ := Market.Liquidity.Replay.elaborated h.liquidity.parsed
  rw [←src.unique parsed] at issue burn
  have shared := h.settlement.ether.charge.shared
  cases m with
  | issue =>
    have key : ServiceRoute.route p i = (.named w.issueName,
        [Token.arg i 4,Token.arg i 36,Token.arg i 68]) := selected.decodedWords
    simp only [Method.branch] at guards stack
    split at guards <;> rename_i branch
    · rw [ite_eq_left branch] at stack
      rw [h.firstIssue (token:=token) (factory:=factory) r.img stack state.token state.factory] at eq
      have rev := ServiceLiquidityEntry.seedDeclined h.seed shared r.img direct r.observed
        (st:=s) rfl rfl eq stop
      rw [ambient,r.frame] at rev
      apply sourceRevert rev program env valid clean key issue
      rw [rw]
      exact fun _ => LiquidityTerms.seedAll env clean valid f.sender.isLt (fit 4) (fit 36) (fit 68) guards
    · rw [ite_eq_right branch] at stack
      obtain ⟨c,d,more⟩ := h.moreIssueAt.forget
      obtain ⟨go,endEq⟩ := more t token live s r.img stack state.token state valid width cash
      have result : ServiceLiquidityEntry.ReadResult body j t token w.query w.addReserve
          (DSL.LP.supply s) (some o) (fun b n replies =>
            ServiceMoreIssue.Result actions body w.adds w.reject w.addPriced w.collect w.issued
              w.perform w.transferGas c d token live s t b n replies) :=
        ⟨eval,fun k pre => eq.symm.trans (go j k pre),endEq⟩
      have rev : Declined t.env.owner o bs s (LiquidityTerms.addition (Exchange.ambient t.journal t.env)
          s t.env.sender.val false w.adds (Pure.input t.env)) :=
        result.declined h.lpPrice.addQuery r.img owner state.token r.observed rfl stop
          fun ans done prep => ServiceLiquidityEntry.addDeclined ans direct shared rfl prep done stop
      rw [ambient,r.frame] at rev
      apply sourceRevert rev program env valid clean key issue
      rw [rw]
      exact fun _ => LiquidityTerms.addAll env clean valid f.sender.isLt (fit 4) (fit 36) (fit 68) guards
        (ServiceLimits.inScope.decoded (i:=i) scope.1 rfl)
  | burn =>
    have key : ServiceRoute.route p i = (.named w.burnName,
        [Token.arg i 4,Token.arg i 36,Token.arg i 68,Token.arg i 100]) := selected.decodedWords
    obtain ⟨c,d,z,redeem⟩ := h.redemptionAt.forget
    obtain ⟨go,endEq⟩ := redeem t token live s r.img stack state.token state valid width
    have result : ServiceLiquidityEntry.ReadResult body j t token w.query w.removeReserve
        (DSL.LP.supply s) (some o) (fun b n replies =>
          ServiceRedemption.Result actions body w.removes w.reject w.removePriced w.refundShares
            w.perform w.transferGas w.removed c d z token live s t b n replies) :=
      ⟨eval,fun k pre => eq.symm.trans (go j k pre),endEq⟩
    have rev : Declined t.env.owner o bs s (LiquidityTerms.removal (Exchange.ambient t.journal t.env)
        s t.env.sender.val (Token.arg (Pure.input t.env) 4) false w.removes (Pure.input t.env)) :=
      result.declined h.lpPrice.removeQuery r.img owner state.token r.observed rfl stop
        fun ans done prep => ServiceLiquidityEntry.removeDeclined ans direct shared rfl prep done stop
    rw [ambient,r.frame] at rev
    apply sourceRevert rev program env valid clean key burn
    rw [rw]
    exact fun _ => LiquidityTerms.removeAll env clean valid f.sender.isLt (fit 4) (fit 36)
      (fit 68) (fit 100) guards (ServiceLimits.inScope.decoded (i:=i) scope.2 rfl)

end FormalEVM.Market.Replay
