import FormalEVM.Market.Advance

namespace FormalEVM.Market
open World World.Execution IR
open Exchange (method localContext localResult LocalEffectAt output changes)
open DSL.Exchange.Full (program)
set_option maxRecDepth 36000
set_option maxHeartbeats 500000

variable {live : LP.Scope} {j : State} {f : Frame} {s : DSL.State} {a : Outcome}
  {xs : List Nat} {m : Exchange.Method}

private theorem flat (m : Exchange.Method) (x : Nat) :
    output m x = (if (method m).output == .unit then [] else [x]).flatMap (EVM.write 32) := by
  unfold output
  cases (method m).output <;> simp

attribute [local irreducible] method localResult IR.StaticABI.args Exchange.quoteMethod Quote.Agreement

private theorem localStep (h : Ready live j f s) (ran : run j f = some a)
    (ask : Allowed f (.base m) xs) (ok : LocalAgreement live j f m s)
    (keep : Bool) : Advances live j f s a keep := by
  have named := ask.named
  rw [ask.base.2] at named
  unfold LocalAgreement at ok
  dsimp only at ok
  obtain ⟨spec,eff⟩ := ok
  generalize localResult _ _ _ _ = pair at spec eff
  cases eff with
  | failure done => exact h.stopped ran (Exchange.unchanged done) keep
  | staticViolation _ eq => exact h.stopped ran ⟨_,eq,rfl⟩ keep
  | @success t n tr _ valid _ rep _ done =>
    obtain ⟨cost,need,_,_,eq⟩ := done
    split at eq
    · exact h.stopped ran ⟨_,eq,rfl⟩ keep
    rw [ran] at eq
    cases eq
    let ns := if (method m).output == .unit then [] else [n]
    have model := (spec _ _).mpr ⟨rfl,rfl⟩
    refine h.success (guard:=false) (ns:=ns) (tr:=tr.map DSL.Service.liftEffect)
      (rs:=[]) (t:=t) named model ?_ valid ?_ keep
    · exact congrArg Exit.returned (flat m n)
    · change Exchange.Represents live (project (patch j f.owner (changes j f m)) f.owner) t
      rwa [project_patch]

theorem BaseAgreement.advances (ok : BaseAgreement live j f s m)
    (h : Ready live j f s) (ran : run j f = some a)
    (ask : Allowed f (.base m) xs) (keep : Bool) : Advances live j f s a keep := by
  rcases ok with ⟨_,localOK⟩ | ⟨d,e,token,_,_,quote⟩
  · exact localStep h ran ask localOK keep
  · exact h.unchanged (quote.preserved ran) keep

theorem Denied.advances {target : DSL.Service.Target} (stop : Denied j f target xs)
    (h : Ready live j f s) (ran : run j f = some a) (keep : Bool) : Advances live j f s a keep :=
  h.stopped ran (Exchange.unchanged stop.receipt) keep

theorem lockedAdvance (stop : run j f = some (Gate.refusal j f.gas))
    (h : Ready live j f s) (ran : run j f = some a) (keep : Bool) : Advances live j f s a keep :=
  h.stopped ran ⟨_,stop,by unfold Gate.refusal; split <;> rfl⟩ keep

end FormalEVM.Market
