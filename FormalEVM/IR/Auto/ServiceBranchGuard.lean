import FormalEVM.IR.Auto.ServiceEarlyBody
import FormalEVM.IR.Auto.ServiceRefusalAt

/-! Check a source-level refusal under a sequence of pure branch tests.
    Each test and demand is found in the parsed body, independently of the
    candidate's labels or optimized guard order. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open DSL.Service DSL.Exchange.Full.Liquidity World.Execution

structure BranchGuard where
  name : String
  tests : List (DSL.Expr × Bool)
  demand : DSL.Expr

namespace BranchGuard

def check (p : Program) (rule : BranchGuard) : Bool :=
  match p.method rule.name with
  | some e => decide (Action.rule ⟨[], .require rule.demand none⟩ none ∈
      Conjunction.prefixAt rule.tests e.body)
  | none => false

def linked (raw : List Nat) (deps : Imports) (rules : List BranchGuard) : Bool :=
  match parse raw deps with
  | .ok p => rules.all (check p)
  | .error _ => false

def blocked (r : BranchGuard) (c : DSL.Context) : Prop :=
  Conjunction.follows c r.tests ∧ r.demand.eval {c with responses := []} ≠ some 1

theorem certify {raw : List Nat} {deps : Imports} {rules : List BranchGuard} {r : BranchGuard}
    {p : Program} {j : State} {f : World.Frame} {st : DSL.State} {args : List Nat}
    (h : linked raw deps rules = true) (src : Translation raw deps p)
    (valid : p.valid = true) (mem : r ∈ rules)
    (key : ServiceRoute.route p (World.Pure.input f) = (.named r.name,args))
    (evm : refused j f)
    (no : r.blocked (frame (frameEnv (snapshot (start j f))) st f.sender.val args f.readOnly)) :
    RejectedAt p j f st := by
  unfold linked at h
  rw [translated src] at h
  have ok := List.all_eq_true.mp h r mem
  unfold check at ok
  split at ok
  · rename_i e found
    exact RejectedAt.body valid key found evm fun rs =>
      Conjunction.failsOnPath (of_decide_eq_true ok) no.1 no.2 e.outputs rs
  · contradiction

end BranchGuard
end FormalEVM.IR.Auto.ServiceReplay
