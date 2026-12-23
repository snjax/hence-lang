import Lean

/-- Evaluation of a specification on a literal method. -/
register_simp_attr core_flow
/-- Machine words as natural numbers. -/
register_simp_attr core_word
/-- Runs of a literal method that remember where they fail. -/
register_simp_attr core_trace

initialize
  Lean.registerTraceClass `Hence.core
  Lean.registerTraceClass `Hence.core.goal
