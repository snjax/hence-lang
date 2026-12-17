import FormalEVM.CurveLP.External
import FormalEVM.IR.Auto.Batch.ProfileStart

/-! A layout adapter for any installer of a zero-supply LP token. The
    executable test checks scalars and strings. Shield covers the full
    balance and allowance domains independent of the subsequent workload. -/
namespace FormalEVM.CurveLP.Bootstrap
open DSL.CurveLP IR.Auto.Batch.ProjectReplay

def protectedKeys (k : Nat) := decide ((2 ≤ k ∧ k ≤ 2^160+1) ∨ 2^161 ≤ k)

def metadata (issuer : World.Address) (name symbol : EVM.Bytes) (digits : Nat)
    (st : EVM.Storage.State) :=
  let s := initial issuer.val name symbol digits 0
  decide (name.length ≤ 64 ∧ symbol.length ≤ 32 ∧ digits ≤ 77 ∧
    st.current 1 = DSL.LP.supply s ∧
    st.current 0 = minter s ∧
    st.current metaKey = packed (precision s) (s (.scalar "tokenName")) (s (.scalar "tokenSymbol")) ∧
    st.current nameKey = s (.scalar "tokenName$0") ∧
    (32 < s (.scalar "tokenName") → st.current extraKey = s (.scalar "tokenName$1")) ∧
    st.current symbolKey = s (.scalar "tokenSymbol$0"))

theorem repr (issuer : World.Address) (name symbol : EVM.Bytes) (digits : Nat) (live : LP.Scope)
    (st : EVM.Storage.State) (ok : metadata issuer name symbol digits st = true)
    (zero : Shield.Clear protectedKeys st.current) :
    External.profile.repr live (initial issuer.val name symbol digits 0) st := by
  simp only [metadata,decide_eq_true_eq] at ok
  obtain ⟨n,s,d,total,owner,header,a,b,c⟩ := ok
  refine ⟨Valid.initial issuer.isLt n s d (by simp),⟨⟨total,?_,?_⟩,owner,header,a,b,c⟩⟩
  · intro x h
    rw [zero _ (by simp [protectedKeys,LP.units]; omega),initial,DSL.LP.balance_mint]
    simp [DSL.LP.balance,appoint,relabel,DSL.replace,DSL.empty]
  intro x y _
  rw [zero _ (by exact decide_eq_true (Or.inr (LP.limit_ge x y))),initial,DSL.LP.allowance_mint]
  simp [DSL.LP.allowance,appoint,relabel,DSL.replace,DSL.empty]

end FormalEVM.CurveLP.Bootstrap
