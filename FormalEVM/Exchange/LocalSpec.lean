import FormalEVM.Exchange.Ledger
import FormalEVM.Exchange.Setup
import FormalEVM.DSL.Exchange.Extended
import FormalEVM.DSL.Service.Guard

namespace FormalEVM.Exchange
open EVM IR
open Token (arg)
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

variable {m : Method} {i : Input} {e : Storage.Env} {s t : DSL.State}
  {a : DSL.Ambient} {o : DSL.Outcome}

/-- Word-valued metadata is conditional on setup. Only local methods are
    interpreted by this relation. Quotes have a separate call trace. -/
def localResult (s : DSL.State) (e : Storage.Env) (i : Input) (m : Method) : DSL.Outcome × DSL.State :=
  match inherited m with
  | some k => LP.result s e i k
  | none =>
    match m with
    | .setup => DSL.Exchange.setupResult s e.caller (arg i 4) e.static
    | .factoryAddress => (⟨.success (DSL.Exchange.factory s),[]⟩,s)
    | .tokenAddress => (⟨.success (DSL.Exchange.token s),[]⟩,s)
    | .name => (⟨.success (DSL.Exchange.visible s .name),[]⟩,s)
    | .symbol => (⟨.success (DSL.Exchange.visible s .symbol),[]⟩,s)
    | .decimals => (⟨.success (DSL.Exchange.visible s .decimals),[]⟩,s)
    | _ => DSL.LP.failed .empty s

theorem local_iff (lc : localCall m) (ok : Decodes m i) (who : e.caller < 2^160)
    (v : DSL.Exchange.Valid s) :
    admits s e i m o t ↔ (o,t) = localResult s e i m := by
  cases m with
  | totalSupply | balanceOf | allowance | transfer | approve | transferFrom =>
    exact agreement rfl (lpOK ok rfl) v who _
  | setup => exact DSL.Exchange.setup_iff v who (assetFits ok)
  | tokenAddress => exact (DSL.Exchange.tokenAddress_iff v who).trans (Prod.mk.injEq ..).symm.to_iff
  | factoryAddress => exact (DSL.Exchange.factoryAddress_iff v who).trans (Prod.mk.injEq ..).symm.to_iff
  | name => exact (DSL.Exchange.view_iff (v := .name) v who
      (by simp [DSL.LP.View.Valid,DSL.LP.View.args])).trans (Prod.mk.injEq ..).symm.to_iff
  | symbol => exact (DSL.Exchange.view_iff (v := .symbol) v who
      (by simp [DSL.LP.View.Valid,DSL.LP.View.args])).trans (Prod.mk.injEq ..).symm.to_iff
  | decimals => exact (DSL.Exchange.view_iff (v := .decimals) v who
      (by simp [DSL.LP.View.Valid,DSL.LP.View.args])).trans (Prod.mk.injEq ..).symm.to_iff
  | _ => contradiction

section
open DSL (Ambient replace move credit)

private theorem setupInject (a : DSL.Ambient) (s : DSL.State) (x y : Nat) :
    DSL.Exchange.installed (a.inject s) x y = a.inject (DSL.Exchange.installed s x y) := by
  funext k
  by_cases h0 : k = .scalar "$self"
  · subst k; rfl
  by_cases h1 : k = .scalar "$balance"
  · subst k; rfl
  by_cases h2 : k = .scalar "$timestamp"
  · subst k; rfl
  by_cases h3 : k = .scalar "$value"
  · subst k; rfl
  simp only [DSL.Exchange.installed,replace,Ambient.inject,h0,h1,h2,h3,↓reduceIte]

private theorem sendInject (a : DSL.Ambient) (s : DSL.State) (x y n : Nat) :
    DSL.LP.transfer (a.inject s) x y n = a.inject (DSL.LP.transfer s x y n) := by
  funext k
  cases k <;> simp [Ambient.inject,DSL.LP.transfer,move,credit,replace]

private theorem approveInject (a : DSL.Ambient) (s : DSL.State) (x y n : Nat) :
    DSL.LP.approve (a.inject s) x y n = a.inject (DSL.LP.approve s x y n) := by
  funext k
  cases k <;> simp [Ambient.inject,DSL.LP.approve,replace]

theorem injectLocal (a : DSL.Ambient) (s : DSL.State) (e : Storage.Env) (i : Input) (m : Method) :
    localResult (a.inject s) e i m = Prod.map id a.inject (localResult s e i m) := by
  have bal (x : Nat) : DSL.LP.balance (a.inject s) x = DSL.LP.balance s x := rfl
  have lim (x y : Nat) : DSL.LP.allowance (a.inject s) x y = DSL.LP.allowance s x y := rfl
  have tok : DSL.Exchange.token (a.inject s) = DSL.Exchange.token s := rfl
  have fac : DSL.Exchange.factory (a.inject s) = DSL.Exchange.factory s := rfl
  cases m with
  | setup =>
    simp only [localResult,inherited,DSL.Exchange.setupResult,tok,fac,setupInject]
    split
    · split <;> rfl
    · rfl
  | transfer =>
    simp only [localResult,inherited,LP.result,DSL.LP.sendResult,bal,sendInject]
    split
    · rfl
    · split <;> rfl
  | approve =>
    simp only [localResult,inherited,LP.result,DSL.LP.approveResult,approveInject]
    split <;> rfl
  | transferFrom =>
    simp only [localResult,inherited,LP.result,DSL.LP.spendResult,DSL.LP.spend,bal,lim,
      sendInject,approveInject]
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  | _ => rfl

end

theorem found (m : Method) :
    DSL.Exchange.contract.method (method m).name = some (method m) := by cases m <;> rfl


def localContext (s : DSL.State) (e : Storage.Env) (i : Input) (m : Method) : DSL.Context :=
  {sender := e.caller,args := StaticABI.args (method m) i,read := s,static := e.static}

theorem localSpec (v : DSL.Exchange.Valid s) (pre : DSL.Ambient.Clean s)
    (valid : a.Valid) (zero : a.value = 0) (lc : localCall m) (ok : Decodes m i)
    (who : e.caller < 2^160) (post : DSL.Ambient.Clean (localResult s e i m).2)
    (out : DSL.Service.Outcome) (t : DSL.State) :
    DSL.Exchange.Full.program.guardedAdmits false false (.named (method m).name) a
      (localContext s e i m) [] out t ↔
      out = DSL.Service.liftOutcome (method m).output (localResult s e i m).1 ∧
      t = (localResult s e i m).2 := by
  have base (o : DSL.Outcome) :
      a.admits DSL.Exchange.contract (method m).name (localContext s e i m) [] o t ↔
      (o,t) = localResult s e i m := by
    apply DSL.Ambient.exact_result valid pre post
    intro o u
    change admits (a.inject s) e i m o u ↔ _
    rw [local_iff lc ok who (v.inject valid),injectLocal]
    exact (Prod.mk.injEq ..).to_iff
  rw [DSL.Service.Program.available (.inl rfl)]
  refine (DSL.Exchange.Full.inherited (rs := []) (found m) zero).trans ?_
  constructor
  · rintro ⟨o,admit,rfl⟩
    have result := (base o).mp admit
    exact ⟨congrArg (DSL.Service.liftOutcome (method m).output) (congrArg Prod.fst result),
      congrArg Prod.snd result⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,(base _).mpr rfl,rfl⟩

end FormalEVM.Exchange
