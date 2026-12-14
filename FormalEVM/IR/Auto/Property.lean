import FormalEVM.IR.Auto.Deploy
import FormalEVM.DSL.Property

namespace FormalEVM.IR.Auto
open EVM DSL.Property

variable {c : Bytes} {i : Input} {e : Storage.Env} {s t : Storage.State}
  {d : DSL.Contract} {l : Layout} {raw query : List Nat} {m : DSL.Method}
  {r : DSL.Result} {measure : DSL.Expr}

theorem outcomes {cap rev data} (p : Finished c i e s cap rev data t) (gas : Nat) :
    (Storage.run c i e gas s).2 = s ∨ (Storage.run c i e gas s).2 = t := by
  obtain ⟨_,_,_,_,run⟩ := p
  rw [Storage.run, run gas]
  split <;> simp

theorem settled {errors entries} (p : Settles c i e s m r t errors entries) (gas : Nat) :
    (Storage.run c i e gas s).2 = s ∨ (Storage.run c i e gas s).2 = t := by
  match r with
  | .failure .staticViolation => exact .inl (congrArg Prod.snd (p.2.2 gas))
  | .failure .empty => exact .inl ((outcomes p.2.choose_spec gas).elim id id)
  | .failure (.typed ..) =>
    obtain ⟨_,_,_,_,_,run⟩ := p
    exact .inl ((outcomes run gas).elim id id)
  | .success _ => exact outcomes p.2.2.choose_spec gas

/-- Calls may have arbitrary gas, calldata and caller, and transaction-local
warmth, logs and refunds may be reset between frames. The modeled storage
visible to the next call must equal the preceding post-state. -/
inductive Runs (code : Bytes) (l : Layout) (start : Storage.State) : Storage.State → Prop where
  | nil : Runs code l start start
  | next {old s : Storage.State} (i : Input) (e : Storage.Env) (gas : Nat) :
      Runs code l start old → state l s = state l old → s.Valid → e.Valid →
      Runs code l start (Storage.run code i e gas s).2

/-- Transfer a separately verified model property to a literal code image.
Nothing in the proof of the property depends on layout, opcodes or gas. -/
theorem Verified.histories {xs init} (v : Verified raw d l xs init c)
    {ord : DSL.Property.Order} (claim : Claim raw query ord) (parsed : (parse raw query).toOption = some measure)
    (valid : Good d l s) (calls : Runs c l s t) :
    Good d l t ∧ Ordered measure (state l s) (state l t) ord := by
  obtain ⟨p,f,source,obs,total,mono⟩ := claim
  obtain rfl := v.source.unique source
  obtain rfl := Option.some.inj (parsed.symm.trans obs)
  induction calls with
  | nil => exact ⟨valid,total _⟩
  | @next prev start i e gas _ same well env ih =>
    rw [← same] at ih
    have ok : Good d l start := ⟨well, same.symm ▸ ih.1.2⟩
    rcases v.runtime i e start env ok with bad | ⟨m,_,_,_,r,u,_,_,adm,good,run,_⟩
    · rcases outcomes bad.2 gas with h|h <;> rw [h] <;> exact ⟨ok,ih.2⟩
    · rcases settled run gas with h|h
      · rw [h]; exact ⟨ok,ih.2⟩
      · rw [h]; exact ⟨good,ih.2.trans (mono _ _ _ _ _ adm)⟩

end FormalEVM.IR.Auto
