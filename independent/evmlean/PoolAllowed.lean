import PoolSwap
import FormalEVM.V1.Reject

/-! Recover the admission guards directly from a successful DSL plan,
    with the two token replies used by the pool. -/
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State)
open FormalEVM.DSL.Examples.V1 (Direction replies seedMethod seed_lookup)
open FormalEVM.V1 (Method Committed)
set_option maxRecDepth 16000
set_option maxHeartbeats 950000

variable {s : State} {z a b : DSL.State} {ka kb : Token.Scope}
  {d : Direction} {buy : Bool} {m : Method}

def Realizable (s : State) (m : Method) (z a b : DSL.State) : Prop :=
  ∃ out next a' b' n, Step s m z out next ∧ out.result = .success n ∧
    Committed out a b a' b'

theorem Step.unique {out out' : DSL.Outcome} {t u : DSL.State}
    (h : Step s m z out t) (k : Step s m z out' u) : out = out' := by
  have l := h.2.2.2
  have r := k.2.2.2
  cases e : DSL.Examples.V1.method (V1.method m).name <;> rw [e] at l r
  · exact l.2.1.trans r.2.1.symm
  obtain ⟨p,exe,rfl,_⟩ := l
  obtain ⟨q,exe',rfl,_⟩ := r
  rw [Option.some.inj (exe.symm.trans exe')]

theorem Realizable.delivers {out : DSL.Outcome} {next : DSL.State}
    (h : Realizable s m z a b) (step : Step s m z out next) :
    ∃ a' b', Committed out a b a' b' := by
  obtain ⟨_,_,x,y,_,other,_,children⟩ := h
  rw [step.unique other]
  exact ⟨x,y,children⟩

private theorem allowedByRule {meth : DSL.Method} {ctx : DSL.Context} {p : DSL.Plan}
    {rest : List DSL.Rule} (guard : meth.rest = ⟨[],.enterTransient⟩ :: rest)
    (ran : meth.execute ctx replies = some p) :
    meth.passes ctx = true ∧ ctx.static = false := by
  have accepted : meth.toSignature.accepts ctx.args = true := by
    by_contra bad
    simp [DSL.Method.execute,replies,bad] at ran
  have pass : meth.passes ctx = true := by
    by_contra bad
    unfold DSL.Method.passes DSL.Method.tests at bad
    simp [DSL.Method.execute,accepted,DSL.Frame.tests_fold meth.body ctx [.returned 1,.returned 1],
      bad,DSL.Frame.fail,replies] at ran
  refine ⟨pass,?_⟩
  by_contra ro
  have static := Bool.eq_true_of_not_eq_false ro
  unfold DSL.Method.passes DSL.Method.tests at pass
  unfold DSL.Method.rest at guard
  simp [DSL.Method.execute,accepted,DSL.Frame.tests_fold meth.body ctx replies,pass,
    guard,List.foldlM_cons,DSL.Frame.step,DSL.enabled,DSL.Frame.apply,static] at ran
  rw [DSL.Frame.stopped_fold rfl] at ran
  contradiction

theorem Realizable.seedAllowed (h : Realizable s .seed z a b)
    (model : Agreement ka kb s z a b) (mounted : Mounted s) :
    (Slots.project s).current 1 = 0 ∧ seedCheck s ∧ s.executionEnv.perm = true := by
  obtain ⟨_,_,_,_,_,step,_,_⟩ := h
  have ran := step.2.2.2
  rw [show (V1.method .seed).name = "seed" from rfl,seed_lookup] at ran
  obtain ⟨_,exe,_,_⟩ := ran
  obtain ⟨pass,rw⟩ := allowedByRule (rest:=seedMethod.rest.tail) rfl exe
  obtain ⟨who,shares,aPos,bPos⟩ := V1.seed_pass.mp pass
  have fresh := model.valid.pool.valid.2.resolve_right (Nat.not_lt_of_ge (Nat.le_of_eq shares))
  refine ⟨?_,⟨?_,bPos,aPos⟩,?_⟩
  · rw [model.rep.issued,fresh]; rfl
  · rw [Slots.env,mounted.self]
    exact who.symm
  · change (!s.executionEnv.perm) = false at rw
    simpa using rw

private theorem passedTrade {amount limit sender : Nat} {static : Bool} {out : DSL.Outcome}
    {next : DSL.State} (d : Direction) (buy : Bool)
    (step : DSL.Examples.V1.admits (if buy then d.buy else d.swap)
      {args := [amount,limit],sender,read := z,static} replies out next) :
    V1.Quote.allowed 256 sender (z d.input) (z d.output) buy.toNat amount limit ∧
      static = false := by
  have ran := step.2.2.2
  cases buy
  · simp only [Bool.false_eq_true,↓reduceIte,d.swap_lookup] at ran
    obtain ⟨_,exe,_,_⟩ := ran
    obtain ⟨pass,rw⟩ := allowedByRule (meth:=d.swapMethod) (rest:=d.swapMethod.rest.tail)
      (by cases d <;> rfl) exe
    exact ⟨(V1.swap_pass d).mp pass,rw⟩
  · simp only [↓reduceIte,d.buy_lookup] at ran
    obtain ⟨_,exe,_,_⟩ := ran
    obtain ⟨pass,rw⟩ := allowedByRule (meth:=d.buyMethod) (rest:=d.buyMethod.rest.tail)
      (by cases d <;> rfl) exe
    exact ⟨(V1.buy_pass d).mp pass,rw⟩

theorem Realizable.tradeAllowed (h : Realizable s (V1.Quote.trade d buy) z a b)
    (mounted : Mounted s) :
    acceptsTrade s buy (z d.input) (z d.output) ∧ s.executionEnv.perm = true := by
  obtain ⟨_,_,_,_,_,step,_,_⟩ := h
  have name : (V1.method (V1.Quote.trade d buy)).name = if buy then d.buy else d.swap := by
    cases d <;> cases buy <;> rfl
  have args : V1.arguments (Pure.input s) (V1.Quote.trade d buy) = [amount s,limit s] := by
    cases d <;> cases buy <;> rfl
  have rs : responses (V1.Quote.trade d buy) = replies := by
    cases d <;> cases buy <;> rfl
  rw [Step,inputs,name,args,rs] at step
  obtain ⟨good,rw⟩ := passedTrade d buy step
  simp only [acceptsTrade,Slots.env,mounted.self]
  exact ⟨good,by simpa using rw⟩

end FormalEVM.Bridge.ERC20.Pool
