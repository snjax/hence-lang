import FormalEVM.IR.Auto.ServiceTradeRevert
import FormalEVM.IR.Auto.ServiceLiquidityHistory
import FormalEVM.Market.LiquidityTerms

/-! Invert a completed LP refusal using the checked reservation, price and
    payment continuations. The exact refusal trace includes attempted calls
    that were declined before a child could be launched. -/
namespace FormalEVM.IR.Auto.ServiceLiquidityEntry
open World World.Execution
open ServicePaymentResult ServiceReserveHistory
open ServiceLPSettlement (Replies Priced)
open Market.LiquidityTerms DSL.Exchange.Full
open DSL.LP (supply)
set_option maxRecDepth 18000
set_option maxHeartbeats 600000
attribute [local irreducible] run project EVM.read

variable {code : EVM.Bytes} {j : State} {p b : Process} {token : Address}
  {queryAt bad shares : Nat} {site : ServiceReserve.Site} {o : Outcome}
  {bs : EVM.Bytes} {st : DSL.State} {replies : Replies} {n : Nat}

def Declined (pool : Address) (o : Outcome) (bs : EVM.Bytes) (s : DSL.State)
    (model : List DSL.Service.Answer → Liquidity.Verdict) :=
  bs = [] ∧ ∃ rs tr, ServiceAttempt.Trace pool rs tr o.observed ∧
    ∀ extra, model (rs ++ extra) = Liquidity.stop s extra tr

theorem ReadResult.declined {settle : Process → Nat → Replies → Prop} {quote accept pay}
    (h : ReadResult code j p token queryAt site shares (some o) settle)
    (checked : ServiceReserve.Checked code queryAt bad site)
    (img : image p = code) (owner : p.journal.ledger.code p.env.owner = code)
    (slot : (project p.journal p.env.owner).current 0 = token.val)
    (before : p.observations = []) (asset : DSL.Exchange.token st = token.val)
    (stop : o.exit = .reverted bs)
    (finish : ∀ {b n replies}, ServiceQuoteResult.Answer code p token queryAt site shares [] b n →
      replies j b = some o → settle b n replies → Reverted b o bs st (settled st (quote n) accept pay)) :
    Declined p.env.owner o bs st (reserveModel (Exchange.ambient p.journal p.env) st quote accept pay) := by
  obtain ⟨replies,go,result⟩ := h
  have path := (go (fun b _ => replies j b) (fun _ _ _ => rfl)).symm
  obtain ⟨_,⟨empty,ex,bad,trace⟩ | ⟨q,n,ans,next⟩⟩ :=
    ServiceQuoteResult.readReserve_reverted checked img owner slot before path stop
  · refine ⟨empty,_,_,trace,?_⟩
    intro extra
    unfold PeerCall.result at bad
    cases h : Wire.decode .uint ex <;> rw [h] at bad <;> first
      | contradiction
      | simp [reserveModel,Liquidity.ask,asset,ServiceReserveHistory.answer,ServiceReserveHistory.event,Market.Request.read,h,Wire.Decoded.reply,Exchange.ambient] <;> rfl
  obtain ⟨logs,obs,reads⟩ := ans.reads checked owner
  have firstRead : ServiceRouteSource.Reads p.env.owner [.abi (.returned n)]
      [effect p.env.owner token n] q.observations := by
    rw [obs,before,List.nil_append,←List.append_nil logs]
    exact reads .nil
  obtain ⟨empty,rs,tr,suffix,sem⟩ := finish ans next (result _ _ ans)
  have who : q.env.owner = p.env.owner := by rw [ans.frame]
  rw [who] at suffix
  refine ⟨empty,_,_,suffix firstRead,?_⟩
  intro extra
  have fits : Liquidity.balanceOf.output.fits n = true := decide_eq_true ans.history.fit
  simp only [reserveModel,List.cons_append,List.nil_append,Liquidity.ask,asset,fits,↓reduceIte]
  exact sem extra [effect p.env.owner token n]

theorem noPayment {cost : Nat}
    (eq : Gate.rejected j b cost = some o) (stop : o.exit = .reverted bs) :
    Reverted b o bs st (fun rs tr => Liquidity.stop st rs tr) := by
  obtain ⟨empty,_,seen,_⟩ := Revert.rejected eq stop
  refine ⟨empty,[],[],?_,?_⟩
  · intro rs tr reads
    rw [seen,List.append_nil,List.append_nil]
    exact .reads reads
  · intro rs tr
    rw [List.append_nil]; rfl

theorem pricedDeclined {cost x y units den bonus priced : Nat} {cont : Process → Nat → Nat → Prop}
    {accept : Nat → Nat → Bool} {pay : Nat → Nat → Tail}
    (ans : ServiceQuoteResult.Answer code p token queryAt site (supply st) [] b n)
    (direct : p.env.codeAt = p.env.owner)
    (r : Priced b cost bad priced (supply st) (Liquidity.proportion x y units den bonus) cont replies)
    (eq : replies j b = some o) (stop : o.exit = .reverted bs)
    (finish : ∀ a d spent, let q := next b spent ⟨priced,[a,d,supply st],b.cpu.memory⟩ b.journal
      a < EVM.modulus → d < EVM.modulus → Open code q → replies j q = some o → cont q a d →
      Reverted q o bs st (if accept a d then pay a d else fun rs tr => Liquidity.stop st rs tr)) :
    Reverted b o bs st (settled st (Liquidity.proportion x y units den bonus) accept pay) := by
  have ready : Open code b := ⟨ans.img,by rw [ans.frame]; exact direct,ans.busy,ans.rw⟩
  unfold Priced at r
  cases h : Liquidity.proportion x y units den bonus with
  | none =>
    rw [h] at r
    exact noPayment ((r j).symm.trans eq) stop
  | some pair =>
    obtain ⟨a,d⟩ := pair
    obtain ⟨wa,wd⟩ := ServiceLPSettlement.widths h
    rw [h] at r
    rw [r.1 j] at eq
    have paid := finish a d _ wa wd (ready.next _ _) (Revert.low eq stop).2 r.2
    unfold settled
    split at paid <;> rename_i cond <;> simp only [cond,↓reduceIte] <;> exact paid


variable {raw : List Nat} {live : LP.Scope} {gs : List Market.Liquidity.Replay.Bound}
  {perform gas priced collect issued refund removed guardCost testCost funds : Nat}

theorem provisionalDeclined {frame : EVM.Frame} {t : EVM.Storage.State} {post : DSL.State}
    {k : Replies} {model : Tail}
    (prep : ServiceLPSettlement.Provisional code b frame t live post k replies)
    (h : Open code b) (eq : replies j b = some o) (stop : o.exit = .reverted bs)
    (finish : ∀ spent, let q := applyStorage b spent frame t
      Open code q → k j q = some o → Reverted q o bs st model) :
    Reverted b o bs st model := by
  obtain ⟨_,_,_,spent,_,_,path⟩ := prep
  rw [path j] at eq
  exact finish spent ⟨h.img,h.direct,h.busy,h.rw⟩ (Revert.low eq stop).2

macro "declined_lp " result:ident " via " ans:ident ", " direct:ident ", " eq:ident ", "
    stop:ident ", " paid:ident ", " shared:ident ", " coin:ident ", " width:ident ", " base:ident : tactic =>
  `(tactic|
    (refine pricedDeclined $ans $direct $result $eq $stop ?_
     intro x y spent q wx wy ready next prep
     simp only [Bool.and_eq_true,decide_eq_true_eq]
     dsimp only at prep
     split at prep
     · rename_i good
       rw [ite_eq_left good]
       simp only [ServiceMoreIssue.Payment,ServiceRedemption.Payment] at prep
       refine provisionalDeclined prep ready next $stop ?_
       intro used pending opened path
       have billed := $paid $shared opened $coin ($width (And.intro wx wy)) path $stop
       first
         | change Reverted _ _ _ _ (Liquidity.collect (ServiceTradeEntry.ambient (snapshot $base)) _
             ($base).env.sender.val x y false) at billed
           rw [($ans).snap,($ans).frame] at billed
           exact billed
         | change Reverted pending _ _ _ (Liquidity.refund _ ($base).env.sender.val
             (EVM.read 32 (($base).env.data.drop 4)) x y false) at billed
           rw [($ans).frame] at billed
           exact billed
     · rename_i bad
       rw [ite_eq_right bad]
       exact noPayment ((prep _).symm.trans next) $stop))

theorem addDeclined
    (ans : ServiceQuoteResult.Answer code p token queryAt site (supply st) [] b n)
    (direct : p.env.codeAt = p.env.owner)
    (shared : ServicePayout.Shared code bad perform gas)
    (coin : DSL.Exchange.token st = token.val)
    (result : ServiceMoreIssue.Result raw code gs bad priced collect issued perform gas
      guardCost testCost token live st p b n replies)
    (eq : replies j b = some o) (stop : o.exit = .reverted bs) :
    Reverted b o bs st (settled st (ServiceMoreIssue.quote (snapshot p) (supply st) n)
      (fun x y => gs.all (·.holds (Pure.input p.env) x y) && decide (supply st + y < EVM.modulus))
      (fun x y => Liquidity.collect (Exchange.ambient p.journal p.env) st p.env.sender.val x y false)) := by
  declined_lp result via ans, direct, eq, stop, ServiceLPResult.issue_reverted, shared, coin, And.left, b

theorem removeDeclined
    (ans : ServiceQuoteResult.Answer code p token queryAt site (supply st) [] b n)
    (direct : p.env.codeAt = p.env.owner)
    (shared : ServicePayout.Shared code bad perform gas)
    (coin : DSL.Exchange.token st = token.val)
    (result : ServiceRedemption.Result raw code gs bad priced refund perform gas removed
      guardCost testCost funds token live st p b n replies)
    (eq : replies j b = some o) (stop : o.exit = .reverted bs) :
    Reverted b o bs st (settled st (ServiceRedemption.quote (snapshot p) (supply st) n)
      (fun x y => gs.all (·.holds (Pure.input p.env) x y) &&
        decide (Token.arg (Pure.input p.env) 4 ≤ DSL.LP.balance st p.env.sender.val))
      (fun x y => Liquidity.refund st p.env.sender.val (Token.arg (Pure.input p.env) 4) x y false)) := by
  declined_lp result via ans, direct, eq, stop, ServiceLPResult.redeem_reverted, shared, coin, And.right, b

end FormalEVM.IR.Auto.ServiceLiquidityEntry
