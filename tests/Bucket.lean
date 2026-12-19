import Hence.Examples.ExchangeRouter
import Hence.Examples.ThreePoolRouter

open Hence Hence.IR.Bucket

section
open Hence.Examples.ExchangeRouter
#guard check code plan
-- Bad table entry, altered selector on a collision chain, altered fallback condition.
#guard !check (code.set 6 0) plan
#guard !check (code.set 74 0) plan
#guard !check (code.set 50 0) plan
-- A JUMPDEST byte inside a PUSH operand is not an instruction.
#guard !check (code.set 571 0x60) plan
#guard !check (code.set 563 0) plan
#guard !check code { plan with fallback := none }
#guard !check code { plan with methods := plan.methods ++ plan.methods.take 1 }
-- The final return opcode belongs to a continuation. It requires a separate theorem.
#guard check (code.set (code.length - 1) 0) plan
#print axioms Hence.Examples.ExchangeRouter.wired
#print axioms Hence.Examples.ExchangeRouter.dispatch
end

section
open Hence.Examples.ThreePoolRouter
#guard check code plan
#guard !check (code.set 38 0) plan
#guard !check (code.set 48 0) plan
#guard !check code { plan with mode := .high }
#print axioms Hence.Examples.ThreePoolRouter.wired
#print axioms Hence.Examples.ThreePoolRouter.dispatch
#print axioms Hence.IR.Bucket.denied
end
