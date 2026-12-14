import FormalEVM.DSL.Examples.V1Complete
import FormalEVM.DSL.Guards

namespace FormalEVM.V1
open DSL DSL.Examples.V1

private theorem pull_def (h) : DSL.Examples.TokenABI.select "transferFrom" .bool h = pull := rfl

variable {s : State} {sender amount limit : Nat} {static : Bool}

set_option maxHeartbeats 2500000 in
theorem swap_pass (d : Direction) :
    d.swapMethod.passes {args := [amount,limit],sender,read := s,static} = true ↔
      sender ≠ 256 ∧ 0 < s d.input ∧ 0 < limit ∧
      limit ≤ exactIn (s d.input) (s d.output) amount := by
  cases d <;>
    simp [Direction.swapMethod,Direction.swap,Contract.method,DSL.Examples.V1,guardCalls,pull_def,pull,
      Method.passes,Method.tests,List.takeWhile,Rule.isTest,Rule.test,Expr.eval,exactIn,
      Direction.input,Direction.output]
  all_goals
    split <;> simp_all <;> omega

set_option maxHeartbeats 2500000 in
theorem buy_pass (d : Direction) :
    d.buyMethod.passes {args := [amount,limit],sender,read := s,static} = true ↔
      sender ≠ 256 ∧ 0 < s d.input ∧ 0 < amount ∧ amount < s d.output ∧
      exactOut (s d.input) (s d.output) amount ≤ limit := by
  cases d <;>
    simp [Direction.buyMethod,Direction.buy,Contract.method,DSL.Examples.V1,guardCalls,pull_def,pull,
      Method.passes,Method.tests,List.takeWhile,Rule.isTest,Rule.test,Expr.eval,exactOut,
      Direction.input,Direction.output]
  all_goals
    split <;> simp_all <;> (first | omega | split <;> simp_all <;> omega)

theorem seed_pass :
    seedMethod.passes {args := [amount,limit],sender,read := s,static} = true ↔
      sender ≠ 256 ∧ s (.scalar "shares") = 0 ∧ 0 < amount ∧ 0 < limit := by
  simp [seedMethod,Contract.method,DSL.Examples.V1,guardCalls,pull_def,pull,Method.passes,Method.tests,
    List.takeWhile,Rule.isTest,Rule.test,Expr.eval]
  omega

private theorem rejected {m : Method} {name : String} {why : Failure}
    (pre : DSL.Examples.V1.invariant s) (user : sender < 2^160)
    (lookup : DSL.Examples.V1.method name = some m)
    (ran : m.execute {args := [amount,limit],sender,read := s,static} [] =
      some {result := .failure why}) :
    DSL.Examples.V1.admits name {args := [amount,limit],sender,read := s,static} []
      {result := .failure why} s := by
  refine ⟨DSL.Examples.V1.checked,by simp [Ty.fits,user],pre,?_⟩
  rw [lookup]
  exact ⟨_,ran,rfl,rfl⟩

private theorem accepted {m : Method} (inputs : m.inputs = [.uint,.uint])
    (wire : amount < 2^256) (tolerance : limit < 2^256) :
    m.toSignature.accepts [amount,limit] = true := by
  simp [Signature.accepts,inputs,Ty.fits,wire,tolerance]

theorem swap_reject (d : Direction)
    (pre : DSL.Examples.V1.invariant s) (user : sender < 2^160)
    (wire : amount < 2^256) (tolerance : limit < 2^256)
    (bad : ¬ (sender ≠ 256 ∧ 0 < s d.input ∧ 0 < limit ∧
      limit ≤ exactIn (s d.input) (s d.output) amount)) :
    DSL.Examples.V1.admits d.swap {args := [amount,limit],sender,read := s,static} []
      {result := .failure .empty} s := by
  apply rejected pre user d.swap_lookup
  apply Method.reject (accepted (by cases d <;> rfl) wire tolerance)
  exact Bool.eq_false_iff.mpr (fun h => bad ((swap_pass d).mp h))

theorem swap_static (d : Direction)
    (pre : DSL.Examples.V1.invariant s) (user : sender < 2^160)
    (wire : amount < 2^256) (tolerance : limit < 2^256)
    (ok : sender ≠ 256 ∧ 0 < s d.input ∧ 0 < limit ∧
      limit ≤ exactIn (s d.input) (s d.output) amount) :
    DSL.Examples.V1.admits d.swap {args := [amount,limit],sender,read := s,static := true} []
      {result := .failure .staticViolation} s := by
  apply rejected pre user d.swap_lookup
  apply Method.static_reject (rs := d.swapMethod.rest.tail) _ _ (by cases d <;> rfl) rfl
  · exact accepted (by cases d <;> rfl) wire tolerance
  · exact (swap_pass d).mpr ok

theorem buy_reject (d : Direction)
    (pre : DSL.Examples.V1.invariant s) (user : sender < 2^160)
    (wire : amount < 2^256) (tolerance : limit < 2^256)
    (bad : ¬ (sender ≠ 256 ∧ 0 < s d.input ∧ 0 < amount ∧ amount < s d.output ∧
      exactOut (s d.input) (s d.output) amount ≤ limit)) :
    DSL.Examples.V1.admits d.buy {args := [amount,limit],sender,read := s,static} []
      {result := .failure .empty} s := by
  apply rejected pre user d.buy_lookup
  apply Method.reject (accepted (by cases d <;> rfl) wire tolerance)
  exact Bool.eq_false_iff.mpr (fun h => bad ((buy_pass d).mp h))

theorem buy_static (d : Direction)
    (pre : DSL.Examples.V1.invariant s) (user : sender < 2^160)
    (wire : amount < 2^256) (tolerance : limit < 2^256)
    (ok : sender ≠ 256 ∧ 0 < s d.input ∧ 0 < amount ∧ amount < s d.output ∧
      exactOut (s d.input) (s d.output) amount ≤ limit) :
    DSL.Examples.V1.admits d.buy {args := [amount,limit],sender,read := s,static := true} []
      {result := .failure .staticViolation} s := by
  apply rejected pre user d.buy_lookup
  apply Method.static_reject (rs := d.buyMethod.rest.tail) _ _ (by cases d <;> rfl) rfl
  · exact accepted (by cases d <;> rfl) wire tolerance
  · exact (buy_pass d).mpr ok

theorem seed_reject
    (pre : DSL.Examples.V1.invariant s) (user : sender < 2^160)
    (wire : amount < 2^256) (tolerance : limit < 2^256)
    (bad : ¬ (sender ≠ 256 ∧ s (.scalar "shares") = 0 ∧ 0 < amount ∧ 0 < limit)) :
    DSL.Examples.V1.admits "seed" {args := [amount,limit],sender,read := s,static} []
      {result := .failure .empty} s := by
  apply rejected pre user seed_lookup
  apply Method.reject (accepted rfl wire tolerance)
  exact Bool.eq_false_iff.mpr (fun h => bad ((seed_pass).mp h))

theorem seed_static
    (pre : DSL.Examples.V1.invariant s) (user : sender < 2^160)
    (wire : amount < 2^256) (tolerance : limit < 2^256)
    (ok : sender ≠ 256 ∧ s (.scalar "shares") = 0 ∧ 0 < amount ∧ 0 < limit) :
    DSL.Examples.V1.admits "seed" {args := [amount,limit],sender,read := s,static := true} []
      {result := .failure .staticViolation} s := by
  apply rejected pre user seed_lookup
  apply Method.static_reject (rs := seedMethod.rest.tail) _ _ rfl rfl
  · exact accepted rfl wire tolerance
  · exact (seed_pass).mpr ok

end FormalEVM.V1
