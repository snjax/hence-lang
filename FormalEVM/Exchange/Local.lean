import FormalEVM.Exchange.Boot
import FormalEVM.Exchange.Ledger
import FormalEVM.Exchange.Setup
import FormalEVM.Exchange.Views

namespace FormalEVM.Exchange
open EVM IR
set_option maxRecDepth 28000
set_option maxHeartbeats 1200000

variable {live : LP.Scope} {s : DSL.State} {st : Storage.State} {e : Storage.Env} {i : Input}
  {m : Method}

theorem localVerified (internal : localCall m) (ok : Decodes m i) (who : e.caller < 2^160)
    (v : DSL.Exchange.Valid s) (rep : Represents live st s) (sep : LP.Separate live)
    (used : Uses live e i m) : Verified live e i m st s := by
  cases m with
  | setup => exact setup ok who v rep
  | factoryAddress => exact factoryAddress ok who v rep
  | tokenAddress => exact tokenAddress ok who v rep
  | name => exact name ok who v rep
  | symbol => exact symbol ok who v rep
  | decimals => exact decimals ok who v rep
  | totalSupply | balanceOf | allowance | transfer | approve | transferFrom =>
    exact ledger rfl ok who v rep sep used
  | _ => contradiction

/-- Exhaustive result for the local portion of the runtime. The four
    external queries are explicitly left to the call-frame theorem. -/
theorem partition (i : Input) (e : Storage.Env) (st : Storage.State) (s : DSL.State)
    (who : e.caller < 2^160) (v : DSL.Exchange.Valid s) (rep : Represents live st s)
    (sep : LP.Separate live) (used : ∀ m, Decodes m i → Uses live e i m) :
    ((∀ m, ¬ Decodes m i) ∧ Finished code i e st 300 true [] st) ∨
    (∃ m, Decodes m i ∧ (∀ n, Decodes n i → n = m) ∧
      ((localCall m ∧ Verified live e i m st s) ∨
       (¬ localCall m ∧ Reached code i e st 512 ⟨resume m,stack m i,[]⟩ st))) := by
  by_cases h : ∃ m, Decodes m i
  · obtain ⟨m,ok⟩ := h
    refine .inr ⟨m,ok,fun _ p => unique p ok,?_⟩
    by_cases l : localCall m
    · exact .inl ⟨l,localVerified l ok who v rep sep (used m ok)⟩
    · exact .inr ⟨l,decode ok e st⟩
  have bad : ∀ m, ¬ Decodes m i := fun m p => h ⟨m,p⟩
  exact .inl ⟨bad,malformed i bad e st⟩

end FormalEVM.Exchange
