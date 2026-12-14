import FormalEVM.Exchange.Live

namespace FormalEVM.Exchange
open World World.Execution
open World.Calls (precompile)
open DSL.Exchange (Direction Exact)
set_option maxRecDepth 16000
set_option maxHeartbeats 90000

theorem outside (m : Method) (h : ¬ localCall m) : ∃ d t, m = quoteMethod d t := by
  cases m with
  | getEthToTokenInputPrice => exact ⟨.ethToToken,.input,rfl⟩
  | getEthToTokenOutputPrice => exact ⟨.ethToToken,.output,rfl⟩
  | getTokenToEthInputPrice => exact ⟨.tokenToEth,.input,rfl⟩
  | getTokenToEthOutputPrice => exact ⟨.tokenToEth,.output,rfl⟩
  | _ => exact (h (by unfold localCall; decide)).elim

def QuoteFrame (j : State) (f : Frame) (s : DSL.State) (d : Direction) (t : Exact) : Prop :=
  if amount f = 0 then
    Specifies j f s d t [] ⟨.failure .empty,[]⟩ ∧
    LocalReceipt j f 280 true [] (project j f.owner)
  else ∃ target : Address, DSL.Exchange.token s = target.val ∧
    (∀ r, DSL.Exchange.effect ((ambient j f).inject s) r =
      .call target.val DSL.Exchange.balanceOf [f.owner.val] .abi .closed r) ∧
    Live j f s d t target

def Matches (scope : LP.Scope) (j : State) (f : Frame) (s : DSL.State) : Prop :=
  ((∀ m, ¬ Decodes m (Pure.input f)) ∧ LocalReceipt j f 300 true [] (project j f.owner)) ∨
  (∃ m, Decodes m (Pure.input f) ∧ (∀ n, Decodes n (Pure.input f) → n = m) ∧
    ((localCall m ∧ LocalFrame scope j f m s) ∨
     (∃ d t, m = quoteMethod d t ∧ QuoteFrame j f s d t)))

variable {scope : LP.Scope} {j : State} {f : Frame} {s : DSL.State} {d : Direction} {t : Exact}

theorem quoteFrame (native : precompile f.codeAt = false) (img : j.ledger.code f.codeAt = code)
    (ok : Decodes (quoteMethod d t) (Pure.input f)) (eth : j.ledger.balance f.owner < EVM.modulus)
    (clean : DSL.Ambient.Clean s) (v : DSL.Exchange.Valid s)
    (rep : Represents scope (project j f.owner) s) : QuoteFrame j f s d t := by
  unfold QuoteFrame
  split
  next z =>
    exact ⟨zeroSpec ok eth clean v z,localReceipt native img (zeroQuote ok _ _ z)⟩
  next pos =>
    let token : Address := ⟨DSL.Exchange.token s,v.metadata.token⟩
    exact ⟨token,rfl,observedRequest rfl,live native img rep.token ok eth clean v pos⟩

attribute [local irreducible] QuoteFrame amount method Live AtCall EVM.read Token.arg IR.StaticABI.Decodes

/-- Every frame, including malformed calldata, depth failure, child reverts
    and any amount of gas. An unsupported child remains explicitly unsupported. -/
theorem runtime (native : precompile f.codeAt = false) (img : j.ledger.code f.codeAt = code)
    (eth : j.ledger.balance f.owner < EVM.modulus)
    (clean : DSL.Ambient.Clean s) (v : DSL.Exchange.Valid s)
    (rep : Represents scope (project j f.owner) s) (sep : LP.Separate scope)
    (used : ∀ m, Decodes m (Pure.input f) → Uses scope (context j f) (Pure.input f) m) :
    Matches scope j f s := by
  by_cases h : ∃ m, Decodes m (Pure.input f)
  · obtain ⟨m,ok⟩ := h
    refine .inr ⟨m,ok,fun _ p => unique p ok,?_⟩
    by_cases internal : localCall m
    · exact .inl ⟨internal,localFrame native img internal ok v rep sep (used m ok)⟩
    obtain ⟨d,t,eq⟩ := outside m internal
    have decoded := Eq.mp (congrArg (fun k => Decodes k (Pure.input f)) eq) ok
    refine .inr ⟨d,t,eq,?_⟩
    exact quoteFrame (j:=j) (f:=f) (s:=s) (scope:=scope) (d:=d) (t:=t)
      native img decoded eth clean v rep
  have bad : ∀ m, ¬ Decodes m (Pure.input f) := fun m p => h ⟨m,p⟩
  exact .inl ⟨bad,refused native img bad⟩

end FormalEVM.Exchange
