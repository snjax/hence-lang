import FormalEVM.IR.Auto.Remote.Sequence.Pair

/-! Cover repeated and invalid signed indices for an arbitrary arity.
This rule uses all bits of both input words. The ABI acceptance check
is evaluated separately from the action's index checks. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open DSL.Fixed

theorem boundedIndex {x n : Nat} (bound : x < 2^256) (small : n ≤ 2^127) :
    index (signed x) n = if x < n then some x else none := by
  unfold index signed
  split <;> split <;> split
  all_goals first | rfl | omega | simp <;> omega

macro "deny_index_pair" limit:num flagField:ident "[" rules:ident,* "]" : tactic => `(tactic|
  (intro u v hu hv bad
   refine addWrite ?_ True.intro
   intro j f a s history ready data bound
   have invalid : ¬ (u < $limit ∧ v < $limit ∧ u ≠ v) := bad
   have one := boundedIndex hu (n := $limit) (by decide)
   have two := boundedIndex hv (n := $limit) (by decide)
   by_cases h : u < $limit <;> by_cases k : v < $limit
   all_goals try have eq : v = u := by omega
   all_goals
     simp only [↓atFlag,↓atIndex,↓atDistinct,pairWords,replaceWord, *,↓reduceIte,
       Nat.reduceEqDiff,ite_self,$[$rules:ident],*]
     try split
   all_goals
     cases killed : $flagField:ident a <;>
       sequence_simp [admitted,fromWords,List.range_succ,replaceWord,one,two,killed,bound] <;>
       simp [*,DSL.Fixed.Flow.bind]))

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence

