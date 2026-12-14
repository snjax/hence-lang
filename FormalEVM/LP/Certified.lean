import FormalEVM.LP.Boot
import FormalEVM.LP.Request
import FormalEVM.LP.Spend

namespace FormalEVM.LP
open EVM IR
open Token (Method)

variable {live : Scope} {i : Input} {e : Storage.Env} {st : Storage.State}
  {s : DSL.State} {m : Method}

theorem realize (ok : Decodes m i) (who : e.caller < 2^160)
    (v : DSL.LP.Valid s) (rep : Represents live st s) (sep : Separate live)
    (used : Uses live e i m) :
    Realizes live e i m st s (result s e i m) := by
  cases m with
  | name => exact name ok v rep
  | symbol => exact symbol ok v rep
  | decimals => exact decimals ok v rep
  | totalSupply => exact totalSupply fragment.toShared ((beginCall ok e st).relax (by decide)) v rep
  | balanceOf => exact balanceOf fragment.toShared ((beginCall ok e st).relax (by decide)) ok v rep
  | allowance => exact allowance fragment.toShared ((beginCall ok e st).relax (by decide)) v rep used
  | approve => exact approve fragment ((beginCall ok e st).relax (by decide)) v rep sep used
  | transfer => exact transfer fragment.toShared ((beginCall ok e st).relax (by decide)) ok v rep who
  | transferFrom => exact transferFrom fragment ((beginCall ok e st).relax (by decide)) ok v rep sep used

/-- Dispatch is exhaustive. A well-formed call has exactly one DSL outcome,
    including any failure. Actual execution agrees for every gas limit with
    an explicitly bounded threshold. Malformed calls have no storage effects. -/
def Matches (live : Scope) (i : Input) (e : Storage.Env) (st : Storage.State) (s : DSL.State) :=
  (∃ m, Decodes m i ∧ (∀ n, Decodes n i → n = m) ∧ ∃ out t,
    (∀ o u, admits s e i m o u ↔ (o,u) = (out,t)) ∧ Realizes live e i m st s (out,t)) ∨
  ((∀ m, ¬ Decodes m i) ∧ ∃ cost, cost ≤ 124 ∧ ∀ gas,
    Storage.run code i e gas st = Region.denied st cost gas)

theorem matches_call (who : e.caller < 2^160)
    (v : DSL.LP.Valid s) (rep : Represents live st s) (sep : Separate live)
    (used : ∀ m, Decodes m i → Uses live e i m) : Matches live i e st s := by
  by_cases h : ∃ m, Decodes m i
  · obtain ⟨m,ok⟩ := h
    exact .inl ⟨m,ok,fun _ h => unique h ok,_,_,fun _ _ => admits_iff ok v who,
      realize ok who v rep sep (used _ ok)⟩
  have bad : ∀ m, ¬ Decodes m i := fun m ok => h ⟨m,ok⟩
  exact .inr ⟨bad,malformed i bad e st⟩

theorem runtime : DSL.Source.Translation DSL.LP.raw DSL.LP.program ∧
    Token.all.map method = DSL.LP.program.contract.methods ∧
    ∀ (live : Scope) (i : Input) (e : Storage.Env) (st : Storage.State) (s : DSL.State),
    e.caller < 2^160 → DSL.LP.Valid s → Represents live st s → Separate live →
    (∀ m, Decodes m i → Uses live e i m) → Matches live i e st s :=
  ⟨DSL.LP.translated,complete,fun _ _ _ _ _ => matches_call⟩

end FormalEVM.LP

