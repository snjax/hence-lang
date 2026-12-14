import FormalEVM.Liquidity.Job
import FormalEVM.V1.Reject

namespace FormalEVM.Liquidity.Job
open DSL.Examples.Liquidity

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

section
open DSL
open DSL.Examples.V1 (pull push)
private theorem pull_def (h) : DSL.Examples.TokenABI.select "transferFrom" .bool h = pull := rfl
private theorem push_def (h) : DSL.Examples.TokenABI.select "transfer" .bool h = push := rfl

variable {s : State} {lp m a b : Nat} {static : Bool}

private theorem seed_pass :
    seedMethod.passes {args := [a,b], sender := lp, read := s, static} = true ↔
    S s = 0 ∧ 0 < a ∧ 0 < b ∧ lp ≠ 0 ∧ lp ≠ 256 := by
  simp [seedMethod,Contract.method,DSL.Examples.Liquidity,guardCalls,pull_def,pull,DSL.Method.passes,
    DSL.Method.tests,List.takeWhile,Rule.isTest,Rule.test,Expr.eval,S]
  omega

private theorem provide_pass (bound : S s ≤ 10^36) :
    provideMethod.passes {args := [m,a,b], sender := lp, read := s, static} = true ↔
    0 < S s ∧ 0 < m ∧ m ≤ 10^36 - S s ∧ lp ≠ 0 ∧ lp ≠ 256 ∧
      charge (X s) m (S s) ≤ a ∧ charge (Y s) m (S s) ≤ b := by
  unfold S at bound
  by_cases active : s (.scalar "shares") = 0
  · simp [provideMethod,Contract.method,DSL.Examples.Liquidity,guardCalls,pull_def,pull,DSL.Method.passes,
      DSL.Method.tests,List.takeWhile,Rule.isTest,Rule.test,Expr.eval,S,active]
  have ample (z : Nat) : 1 ≤ z + s (.scalar "shares") := by omega
  simp [provideMethod,Contract.method,DSL.Examples.Liquidity,guardCalls,pull_def,pull,DSL.Method.passes,
    DSL.Method.tests,List.takeWhile,Rule.isTest,Rule.test,Expr.eval,S,X,Y,charge,bound,ample,active]
  omega

private theorem remove_pass (h : Valid s) :
    removeMethod.passes {args := [m,a,b], sender := lp, read := s, static} = true ↔
    0 < m ∧ m ≤ U s lp ∧ lp ≠ 0 ∧ lp ≠ 256 ∧
      a ≤ payout (X s) m (S s) ∧ b ≤ payout (Y s) m (S s) ∧
      0 < payout (X s) m (S s) + payout (Y s) m (S s) := by
  have limit := h.limit lp
  simp only [U,S] at limit
  by_cases active : s (.scalar "shares") = 0 <;>
    simp [removeMethod,Contract.method,DSL.Examples.Liquidity,guardCalls,push_def,push,DSL.Method.passes,
      DSL.Method.tests,List.takeWhile,Rule.isTest,Rule.test,Expr.eval,S,U,X,Y,payout,active,← Nat.ne_zero_iff_zero_lt] <;>
    omega
end

open World

variable {t : Job} {f : Frame} {s : DSL.State}

/-- Every argument of these seven methods is a full unsigned ABI word. -/
private theorem accepts (t : Job) (f : Frame) (s : DSL.State) :
    (method t.api).toSignature.accepts (message t.api f s).args = true := by
  apply (clean_iff t.api (Pure.input f)).mpr
  have h : addressFirst t.api = false := by
    cases t with
    | seed | provide | remove => rfl
    | trade d buy => cases d <;> cases buy <;> rfl
  simp [clean,h]

/-- In every case the next rule tries to take the transient lock. -/
private theorem lock (t : Job) :
    (method t.api).rest = ⟨[],.enterTransient⟩ :: (method t.api).rest.tail := by
  cases t with
  | seed | provide | remove => rfl
  | trade d buy => cases d <;> cases buy <;> rfl

private theorem passes (pre : Bounds s) (loc : AtPool f) :
    (method t.api).passes (message t.api f s) = true ↔ t.allowed f s := by
  cases t with
  | seed => exact seed_pass
  | provide => exact provide_pass pre.shares
  | remove => exact remove_pass pre.valid
  | trade d buy =>
    rw [allowed,Quote.Allowed,loc.fixed]
    cases buy
    · cases d
      · exact V1.swap_pass .aToB
      · exact V1.swap_pass .bToA
    · cases d
      · exact V1.buy_pass .aToB
      · exact V1.buy_pass .bToA

private theorem failed {why : DSL.Failure} (pre : Bounds s)
    (ran : (method t.api).execute (message t.api f s) [] = some {result := .failure why}) :
    Admits t.api f s [] {result := .failure why} s := by
  have addr : DSL.Ty.address.fits f.sender.val = true := by simp [DSL.Ty.fits,f.sender.isLt]
  have lookup : DSL.Examples.Liquidity.method (method t.api).name = some (method t.api) := by
    cases t with
    | seed | provide | remove => rfl
    | trade d buy => cases d <;> cases buy <;> rfl
  refine ⟨DSL.Examples.Liquidity.checked,addr,pre.valid.invariant,?_⟩
  rw [lookup]
  exact ⟨_,ran,rfl,rfl⟩

theorem denied (pre : Bounds s) (loc : AtPool f) (bad : ¬ t.allowed f s) :
    Admits t.api f s [] {result := .failure .empty} s := by
  apply failed pre
  apply DSL.Method.reject (accepts t f s)
  exact Bool.eq_false_iff.mpr fun h => bad ((passes pre loc).mp h)

theorem readonly (pre : Bounds s) (loc : AtPool f) (ok : t.allowed f s) (ro : f.readOnly = true) :
    Admits t.api f s [] {result := .failure .staticViolation} s :=
  failed pre (DSL.Method.static_reject (accepts t f s) ((passes pre loc).mpr ok) (lock t) ro)

end FormalEVM.Liquidity.Job
