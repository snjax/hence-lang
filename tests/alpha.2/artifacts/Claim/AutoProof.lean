import Hence.IR.Auto.Power
import Hence.IR.Auto.Events
import Hence.IR.Auto.Leaf
import Hence.IR.Auto.Instruction
import Hence.IR.Auto.Deploy
import Hence.IR.Auto.Footprint
import Hence.IR.Auto.Extension
import Hence.IR.Auto.Compact
import Hence.IR.Auto.Arguments

namespace Hence.Generated
open EVM IR IR.Auto DSL
attribute [local irreducible] Refines Meets
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
def source : List Nat := [99, 111, 110, 116, 114, 97, 99, 116, 32, 67, 108, 97, 105, 109, 32, 123, 10, 32, 32, 115, 116, 97, 116, 101, 32, 114, 101, 115, 101, 114, 118, 101, 58, 32, 85, 73, 110, 116, 10, 32, 32, 101, 118, 101, 110, 116, 32, 83, 101, 110, 116, 40, 85, 73, 110, 116, 41, 10, 32, 32, 101, 114, 114, 111, 114, 32, 73, 110, 115, 117, 102, 102, 105, 99, 105, 101, 110, 116, 40, 85, 73, 110, 116, 41, 10, 32, 32, 99, 111, 110, 115, 116, 114, 117, 99, 116, 111, 114, 40, 41, 32, 123, 32, 114, 101, 115, 101, 114, 118, 101, 32, 61, 32, 49, 48, 48, 48, 48, 32, 125, 10, 32, 32, 101, 120, 116, 101, 114, 110, 97, 108, 32, 114, 101, 100, 101, 101, 109, 40, 97, 109, 111, 117, 110, 116, 58, 32, 85, 73, 110, 116, 44, 32, 112, 97, 121, 58, 32, 98, 111, 111, 108, 41, 32, 123, 10, 32, 32, 32, 32, 105, 102, 32, 97, 109, 111, 117, 110, 116, 32, 33, 61, 32, 48, 32, 123, 10, 32, 32, 32, 32, 32, 32, 105, 102, 32, 112, 97, 121, 32, 61, 61, 32, 116, 114, 117, 101, 32, 123, 10, 32, 32, 32, 32, 32, 32, 32, 32, 114, 101, 113, 117, 105, 114, 101, 32, 97, 109, 111, 117, 110, 116, 32, 60, 61, 32, 114, 101, 115, 101, 114, 118, 101, 32, 101, 108, 115, 101, 32, 73, 110, 115, 117, 102, 102, 105, 99, 105, 101, 110, 116, 40, 97, 109, 111, 117, 110, 116, 41, 10, 32, 32, 32, 32, 32, 32, 32, 32, 114, 101, 115, 101, 114, 118, 101, 32, 45, 61, 32, 97, 109, 111, 117, 110, 116, 10, 32, 32, 32, 32, 32, 32, 32, 32, 101, 109, 105, 116, 32, 83, 101, 110, 116, 40, 97, 109, 111, 117, 110, 116, 41, 10, 32, 32, 32, 32, 32, 32, 125, 10, 32, 32, 32, 32, 125, 10, 32, 32, 125, 10, 125, 10]
def code : Bytes := [95, 53, 96, 224, 28, 99, 214, 90, 6, 176, 24, 96, 68, 54, 16, 23, 52, 23, 96, 99, 87, 96, 36, 53, 96, 1, 28, 96, 99, 87, 96, 4, 53, 128, 96, 38, 87, 0, 91, 96, 36, 53, 96, 46, 87, 0, 91, 128, 95, 84, 128, 130, 17, 96, 103, 87, 3, 95, 85, 89, 82, 127, 255, 158, 185, 210, 108, 79, 3, 156, 119, 251, 105, 247, 44, 220, 214, 47, 41, 66, 175, 228, 217, 92, 123, 0, 145, 156, 155, 106, 107, 240, 3, 241, 96, 32, 95, 161, 0, 91, 95, 95, 253, 91, 129, 99, 145, 188, 197, 100, 89, 82, 89, 82, 96, 36, 96, 28, 253]
def layout : Layout := [("reserve", .direct 0)]
def m0 : Method :=
  {name := "redeem", inputs := [.uint, .bool], output := .unit,
   mutability := .nonpayable, body := [⟨[(.ne (.arg 0) (.lit 0)), (.eq (.arg 1) (.boolean true))], .require (.le (.arg 0) (.scalar "reserve")) (some ⟨"Insufficient", [.uint], [(.arg 0)]⟩)⟩, ⟨[(.ne (.arg 0) (.lit 0)), (.eq (.arg 1) (.boolean true))], .write (.scalar "reserve") (.debit (.arg 0))⟩, ⟨[(.ne (.arg 0) (.lit 0)), (.eq (.arg 1) (.boolean true))], .emit ⟨"Sent", [.uint], [(.arg 0)]⟩⟩],
   result := (.lit 0)}
def spec : Contract :=
  {name := "Claim", scalars := ["reserve"], invariants := [],
   creation := [⟨[], .write (.scalar "reserve") (.assign (.lit 10000))⟩], methods := [m0], errors := [⟨"Insufficient", [.uint]⟩], events := [⟨"Sent", [.uint], [false]⟩]}

theorem parsed : Source.Translation source ⟨spec,[]⟩ := ⟨by decide +kernel⟩

inductive KeyId | k0 deriving DecidableEq
def rows : List KeyId := [.k0]
def entry : KeyId → Bucket.Method
  | .k0 => ⟨3596224176, 21⟩
def selected : KeyId → Method
  | .k0 => m0

def dispatch : Auto.Compact KeyId spec code where
  consume := fun k => decide (k = .k0)
  pay := true
  order := rows
  same := by intro k; rfl
  rows := rows
  entry := entry
  method := selected
  fail := 99
  header := by decide +kernel
  unique := uniqueTags entry rows (by intro k; cases k <;> decide +kernel)
  selectors := by intro k; cases k <;> decide +kernel
  checked := by decide +kernel
  bounded := by decide +kernel
  reject := by decide +kernel
  gates := by intro k; cases k <;> decide +kernel
  valid := by decide +kernel
  methods := rfl
  names := by intro k; cases k <;> decide +kernel

theorem jump : 99 ∈ jumpdests code := rejectDestination dispatch.reject

theorem storageMap : StorageMap spec layout := by
  refine ⟨by decide +kernel, ?_, ?_, by decide +kernel⟩
  · simp [Durable, layout] <;> repeat' first | constructor | (intro a b same; rw [same])
  · intro k mem
    simp [occupied, layout] at mem
    rcases mem with rfl
    · exact ⟨_, .direct "reserve" (by decide +kernel) (fun _ => rfl)⟩

theorem tailBody0 : TailCheck.check code 68 120 21 [] = true := by
  decide +kernel

theorem suffix0 (i : Input) (dec : StaticABI.Decodes m0 i) (bs : Bytes) :
    Extension.Sync code i bs {} {} := by
  have hit : Region.sig i = 3596224176 := dec.1.trans (dispatch.selectors .k0)
  have room : 68 ≤ i.data.length := dec.2.1.2
  refine Extension.selector rfl (by omega) hit ?_
  refine Extension.tick 5 10 3 [3596224176] [3596224176, 3596224176] (by decide +kernel) (Proof.Steps.push4 rfl (by decide +kernel)) ?_
  refine Extension.tick 10 11 3 [3596224176, 3596224176] [0] (by decide +kernel) rfl ?_
  refine Extension.tick 11 13 3 [0] [68, 0] (by decide +kernel) rfl ?_
  refine Extension.lengthTest (gt := false) rfl rfl (by simp only [Bool.toNat_true, Bool.toNat_false]; omega) ?_
  refine Extension.tick 15 16 3 [0, 0] [0] (by decide +kernel) rfl ?_
  refine Extension.value rfl dec.2.1.1 ?_
  refine Extension.tick 17 18 3 [0, 0] [0] (by decide +kernel) rfl ?_
  refine Extension.tick 18 20 3 [0] [99, 0] (by decide +kernel) rfl ?_
  refine Extension.tick 20 21 10 [99, 0] [] (by decide +kernel) rfl ?_
  exact Extension.checked room tailBody0

theorem transparent : Extension.Transparent spec code := by
  intro m mem i dec bs
  simp only [spec, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl
  · exact suffix0 i dec bs
theorem destinations : jumpdests code = [103, 99, 46, 38] := by decide +kernel
theorem encoder0 : errorBlock code 105 (errorTag ⟨"Insufficient", [.uint]⟩) 1 = true := by decide +kernel
theorem obligation0_2 (s : Storage.State) (e : Storage.Env) (param0 param1 : Nat)
    (good : Good spec layout s)
    (a0 : param0 < 2^256) (a1 : param1 < 2^1) (g36 : param0 ≠ 0) (g44 : param1 ≠ 0) (g55 : (flag (param0 > (s.current 0))) ≠ 0) (callerBound : e.caller < 2^160) :
    s.Valid ∧ Meets m0
      {args := [param0, param1], sender := e.caller, read := state layout s, static := e.static}
      spec (state layout s) (state layout s) (.failure (.typed "Insufficient" [param0])) := by
  have inv := good.2
  simp [spec, Contract.invariant, Invariant.holdsAt, Ty.fits, Expr.eval, state, layout, List.lookup, bind, Option.bind, pure] at inv
  have word : modulus = 115792089237316195423570985008687907853269984665640564039457584007913129639936 := rfl
  have v0 := good.1 0 (by decide)
  simp [flag] at g55
  try have bit1 : param1 = 1 := by omega
  constructor
  · repeat' first | exact good.1 | assumption | refine Storage.State.Valid.store ?_ _ _ ?_ | refine touchValid ?_ | omega | exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
  simp [-Nat.add_eq_zero_iff, wireArgs, logOne, Meets, m0, Method.execute, Signature.accepts, Ty.fits, DSL.Frame.step, DSL.Frame.apply,
    DSL.Frame.fail, enabled, Change.update, Expr.key, Expr.eval, Failure.fromNotice, DSL.Frame.close,
    underfunded, Equation.underfunded, equation, Update.target, Method.outputValue, Expr.output,
    List.foldlM, List.zip, List.lookup, state, layout, bind, Option.bind, pure,
    Plan.realizes, Good, spec, Contract.invariant, Invariant.holdsAt, Storage.State.store,
    Storage.State.touch, *]
  all_goals try simp (disch := omega) [-Nat.add_eq_zero_iff, leYes, leNo, ltYes, ltNo]
  all_goals try (exfalso; omega)
  all_goals try simp (disch := omega) [ite_eq_left, ite_eq_right]
  all_goals try simp [equation, Update.target, List.lookup, wireArgs, Ty.fits, Expr.output, Expr.eval, state, bind, Option.bind, pure, *]
  all_goals try simp (disch := omega) [-Nat.add_eq_zero_iff, leYes, leNo, ltYes, ltNo]
theorem obligation0_22 (s : Storage.State) (e : Storage.Env) (param0 param1 : Nat)
    (good : Good spec layout s)
    (a0 : param0 < 2^256) (a1 : param1 < 2^1) (g36 : param0 ≠ 0) (g44 : param1 ≠ 0) (g55 : (flag (param0 > (s.current 0))) = 0) (callerBound : e.caller < 2^160) (hs : e.static = true) :
    s.Valid ∧ Meets m0
      {args := [param0, param1], sender := e.caller, read := state layout s, static := e.static}
      spec (state layout s) (state layout s) (.failure .staticViolation) := by
  have inv := good.2
  simp [spec, Contract.invariant, Invariant.holdsAt, Ty.fits, Expr.eval, state, layout, List.lookup, bind, Option.bind, pure] at inv
  have word : modulus = 115792089237316195423570985008687907853269984665640564039457584007913129639936 := rfl
  have v0 := good.1 0 (by decide)
  simp [flag] at g55
  try have bit1 : param1 = 1 := by omega
  constructor
  · repeat' first | exact good.1 | assumption | refine Storage.State.Valid.store ?_ _ _ ?_ | refine touchValid ?_ | omega | exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
  simp [-Nat.add_eq_zero_iff, wireArgs, logOne, Meets, m0, Method.execute, Signature.accepts, Ty.fits, DSL.Frame.step, DSL.Frame.apply,
    DSL.Frame.fail, enabled, Change.update, Expr.key, Expr.eval, Failure.fromNotice, DSL.Frame.close,
    underfunded, Equation.underfunded, equation, Update.target, Method.outputValue, Expr.output,
    List.foldlM, List.zip, List.lookup, state, layout, bind, Option.bind, pure,
    Plan.realizes, Good, spec, Contract.invariant, Invariant.holdsAt, Storage.State.store,
    Storage.State.touch, *]
  all_goals try simp (disch := omega) [-Nat.add_eq_zero_iff, leYes, leNo, ltYes, ltNo]
  all_goals try (exfalso; omega)
  all_goals try simp [equation, Update.target, List.lookup, wireArgs, Ty.fits, Expr.output, Expr.eval, state, bind, Option.bind, pure, *]
  all_goals try simp (disch := omega) [-Nat.add_eq_zero_iff, leYes, leNo, ltYes, ltNo]
theorem obligation0_41 (s : Storage.State) (e : Storage.Env) (param0 param1 : Nat)
    (good : Good spec layout s)
    (a0 : param0 < 2^256) (a1 : param1 < 2^1) (g36 : param0 ≠ 0) (g44 : param1 ≠ 0) (g55 : (flag (param0 > (s.current 0))) = 0) (callerBound : e.caller < 2^160) (hs : e.static = false) :
    ((s.touch 0).store e 0 ((s.current 0)-param0)).Valid ∧ Meets m0
      {args := [param0, param1], sender := e.caller, read := state layout s, static := e.static}
      spec (state layout s) (state layout (logOne ((s.touch 0).store e 0 ((s.current 0)-param0)) e ⟨⟨"Sent", [.uint], [false]⟩, [param0]⟩)) (.success 0) [⟨⟨"Sent", [.uint], [false]⟩, [param0]⟩] := by
  have inv := good.2
  simp [spec, Contract.invariant, Invariant.holdsAt, Ty.fits, Expr.eval, state, layout, List.lookup, bind, Option.bind, pure] at inv
  have word : modulus = 115792089237316195423570985008687907853269984665640564039457584007913129639936 := rfl
  have v0 := good.1 0 (by decide)
  simp [flag] at g55
  try have bit1 : param1 = 1 := by omega
  constructor
  · repeat' first | exact good.1 | assumption | refine Storage.State.Valid.store ?_ _ _ ?_ | refine touchValid ?_ | omega | exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
  simp [-Nat.add_eq_zero_iff, wireArgs, logOne, Meets, m0, Method.execute, Signature.accepts, Ty.fits, DSL.Frame.step, DSL.Frame.apply,
    DSL.Frame.fail, enabled, Change.update, Expr.key, Expr.eval, Failure.fromNotice, DSL.Frame.close,
    underfunded, Equation.underfunded, equation, Update.target, Method.outputValue, Expr.output,
    List.foldlM, List.zip, List.lookup, state, layout, bind, Option.bind, pure,
    Plan.realizes, Good, spec, Contract.invariant, Invariant.holdsAt, Storage.State.store,
    Storage.State.touch, *]
  all_goals try simp (disch := omega) [-Nat.add_eq_zero_iff, leYes, leNo, ltYes, ltNo]
  all_goals try simp [equation, Update.target, List.lookup, wireArgs, Ty.fits, Expr.output, Expr.eval, state, bind, Option.bind, pure, *]
  all_goals try simp (disch := omega) [-Nat.add_eq_zero_iff, leYes, leNo, ltYes, ltNo]
  all_goals repeat' apply And.intro
  all_goals
    first
    | apply namedEquations (l := layout) rfl
    | (simp [equation, Update.target]; done)
    | omega
  all_goals first | exact absentState (l := layout) rfl | simp [layout, state, List.lookup, Update.target, equation, Equation.holds, Storage.State.store, Storage.State.touch]
  all_goals omega
theorem arithmetic0_56 (s : Storage.State) (e : Storage.Env) (param0 param1 : Nat)
    (good : Good spec layout s)
    (a0 : param0 < 2^256) (a1 : param1 < 2^1) (g36 : param0 ≠ 0) (g44 : param1 ≠ 0) (g55 : (flag (param0 > (s.current 0))) = 0) :
    (((s.current 0)+modulus-param0)%modulus = (s.current 0)-param0) := by
  have inv := good.2
  simp [spec, Contract.invariant, Invariant.holdsAt, Ty.fits, Expr.eval, state, layout, List.lookup, bind, Option.bind, pure] at inv
  have word : modulus = 115792089237316195423570985008687907853269984665640564039457584007913129639936 := rfl
  have v0 := good.1 0 (by decide)
  simp [flag] at g55
  have exact56 : ((s.current 0)+modulus-param0)%modulus = (s.current 0)-param0 := subWord (by omega) (by omega)
  exact exact56
theorem obligation0_78 (s : Storage.State) (e : Storage.Env) (param0 param1 : Nat)
    (good : Good spec layout s)
    (a0 : param0 < 2^256) (a1 : param1 < 2^1) (g36 : param0 ≠ 0) (g44 : param1 = 0) (callerBound : e.caller < 2^160) :
    s.Valid ∧ Meets m0
      {args := [param0, param1], sender := e.caller, read := state layout s, static := e.static}
      spec (state layout s) (state layout s) (.success 0) := by
  have inv := good.2
  simp [spec, Contract.invariant, Invariant.holdsAt, Ty.fits, Expr.eval, state, layout, List.lookup, bind, Option.bind, pure] at inv
  have word : modulus = 115792089237316195423570985008687907853269984665640564039457584007913129639936 := rfl
  have v0 := good.1 0 (by decide)
  try have bit1 : param1 = 1 := by omega
  constructor
  · repeat' first | exact good.1 | assumption | refine Storage.State.Valid.store ?_ _ _ ?_ | refine touchValid ?_ | omega | exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
  simp [-Nat.add_eq_zero_iff, wireArgs, Meets, m0, Method.execute, Signature.accepts, Ty.fits, DSL.Frame.step, DSL.Frame.apply,
    DSL.Frame.fail, enabled, Change.update, Expr.key, Expr.eval, Failure.fromNotice, DSL.Frame.close,
    underfunded, Equation.underfunded, equation, Update.target, Method.outputValue, Expr.output,
    List.foldlM, List.zip, List.lookup, state, layout, bind, Option.bind, pure,
    Plan.realizes, Good, spec, Contract.invariant, Invariant.holdsAt, Storage.State.store,
    Storage.State.touch, *]
  all_goals try simp (disch := omega) [-Nat.add_eq_zero_iff, leYes, leNo, ltYes, ltNo]
  all_goals try simp [equation, Update.target, List.lookup, wireArgs, Ty.fits, Expr.output, Expr.eval, state, bind, Option.bind, pure, *]
  all_goals try simp (disch := omega) [-Nat.add_eq_zero_iff, leYes, leNo, ltYes, ltNo]
  all_goals repeat' apply And.intro
  all_goals
    first
    | apply namedEquations (l := layout) rfl
    | (simp [equation, Update.target]; done)
    | omega
  all_goals first | exact absentState (l := layout) rfl | simp [layout, state, List.lookup, Update.target, equation, Equation.holds, Storage.State.store, Storage.State.touch]
  all_goals omega
theorem obligation0_103 (s : Storage.State) (e : Storage.Env) (param0 param1 : Nat)
    (good : Good spec layout s)
    (a0 : param0 < 2^256) (a1 : param1 < 2^1) (g36 : param0 = 0) (callerBound : e.caller < 2^160) :
    s.Valid ∧ Meets m0
      {args := [param0, param1], sender := e.caller, read := state layout s, static := e.static}
      spec (state layout s) (state layout s) (.success 0) := by
  have inv := good.2
  simp [spec, Contract.invariant, Invariant.holdsAt, Ty.fits, Expr.eval, state, layout, List.lookup, bind, Option.bind, pure] at inv
  have word : modulus = 115792089237316195423570985008687907853269984665640564039457584007913129639936 := rfl
  have v0 := good.1 0 (by decide)
  constructor
  · repeat' first | exact good.1 | assumption | refine Storage.State.Valid.store ?_ _ _ ?_ | refine touchValid ?_ | omega | exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
  simp [-Nat.add_eq_zero_iff, wireArgs, Meets, m0, Method.execute, Signature.accepts, Ty.fits, DSL.Frame.step, DSL.Frame.apply,
    DSL.Frame.fail, enabled, Change.update, Expr.key, Expr.eval, Failure.fromNotice, DSL.Frame.close,
    underfunded, Equation.underfunded, equation, Update.target, Method.outputValue, Expr.output,
    List.foldlM, List.zip, List.lookup, state, layout, bind, Option.bind, pure,
    Plan.realizes, Good, spec, Contract.invariant, Invariant.holdsAt, Storage.State.store,
    Storage.State.touch, *]
  all_goals try simp (disch := omega) [-Nat.add_eq_zero_iff, leYes, leNo, ltYes, ltNo]
  all_goals try simp [equation, Update.target, List.lookup, wireArgs, Ty.fits, Expr.output, Expr.eval, state, bind, Option.bind, pure, *]
  all_goals try simp (disch := omega) [-Nat.add_eq_zero_iff, leYes, leNo, ltYes, ltNo]
  all_goals repeat' apply And.intro
  all_goals
    first
    | apply namedEquations (l := layout) rfl
    | (simp [equation, Update.target]; done)
    | omega
  all_goals first | exact absentState (l := layout) rfl | simp [layout, state, List.lookup, Update.target, equation, Equation.holds, Storage.State.store, Storage.State.touch]
  all_goals omega
theorem screen0 : Screen code m0 21 99 [(36, 1)] where
  complete := by
    intro i
    change m0.toSignature.accepts [(read 32 (i.data.drop 4)), (read 32 (i.data.drop 36))] = true ↔ _
    simp [m0, Signature.accepts, List.zip, Ty.fits, Fits, uintArg, -Nat.reducePow]
  code := by decide +kernel
  exit := dispatch.reject
  budget := by decide +kernel

theorem arm0 : Handler spec code layout m0 21 := by
  intro i e s env good accepted start
  change Reached code i e s 235 ⟨21,[],[]⟩ s at start
  change ∃ t r, Refines spec layout code m0 i e s t r
  have inputs : StaticABI.args m0 i = [(read 32 (i.data.drop 4)), (read 32 (i.data.drop 36))] := rfl
  obtain ⟨ranges,start⟩ := screen0.clean accepted start (by simp)
  change Reached code i e s 260 ⟨30,[],[]⟩ s at start
  have a0 := uintArg i 4
  generalize arg0 : (read 32 (i.data.drop 4)) = param0 at a0 inputs
  have a1 : (read 32 (i.data.drop 36)) < 2^1 := ranges.1
  generalize arg1 : (read 32 (i.data.drop 36)) = param1 at a1 inputs
  have p30 := instruction start 32 [4] (Storage.step_next (Proof.Steps.push1 (a := 4) (by rfl) (by rfl))) (of_decide_eq_true rfl)
  have p32 := instruction p30 33 [(read 32 (i.data.drop 4))] (Region.op35 (by rfl)) (of_decide_eq_true rfl)
  rw [arg0] at p32
  have p33 := instruction p32 34 [param0, param0] (Region.op80 (by rfl)) (of_decide_eq_true rfl)
  have p34 := instruction p33 36 [38, param0, param0] (Storage.step_next (Proof.Steps.push1 (a := 38) (by rfl) (by rfl))) (of_decide_eq_true rfl)
  rcases branch p34 (by rfl) (by rw [destinations]; decide +kernel) (by simp) with ⟨g36,p36⟩ | ⟨g36,q⟩
  case inr =>
    have d36 := instruction q 39 [param0] (Region.op5b (by rfl)) (of_decide_eq_true rfl)
    have p39 := instruction d36 41 [36, param0] (Storage.step_next (Proof.Steps.push1 (a := 36) (by rfl) (by rfl))) (of_decide_eq_true rfl)
    have p41 := instruction p39 42 [(read 32 (i.data.drop 36)), param0] (Region.op35 (by rfl)) (of_decide_eq_true rfl)
    rw [arg1] at p41
    have p42 := instruction p41 44 [46, param1, param0] (Storage.step_next (Proof.Steps.push1 (a := 46) (by rfl) (by rfl))) (of_decide_eq_true rfl)
    rcases branch p42 (by rfl) (by rw [destinations]; decide +kernel) (by simp) with ⟨g44,p44⟩ | ⟨g44,q⟩
    case inr =>
      have d44 := instruction q 47 [param0] (Region.op5b (by rfl)) (of_decide_eq_true rfl)
      have p47 := instruction d44 48 [param0, param0] (Region.op80 (by rfl)) (of_decide_eq_true rfl)
      have p48 := instruction p47 49 [0, param0, param0] (Region.op5f (by rfl)) (of_decide_eq_true rfl)
      have p49 := p48.load (by rfl) (by simp)
      have p50 := instruction p49 51 [(s.current 0), (s.current 0), param0, param0] (Region.op80 (by rfl)) (of_decide_eq_true rfl)
      have p51 := instruction p50 52 [param0, (s.current 0), (s.current 0), param0, param0] (Region.op82 (by rfl)) (of_decide_eq_true rfl)
      have p52 := instruction p51 53 [(flag (param0 > (s.current 0))), (s.current 0), param0, param0] (Region.op11 (by rfl)) (of_decide_eq_true rfl)
      have p53 := instruction p52 55 [103, (flag (param0 > (s.current 0))), (s.current 0), param0, param0] (Storage.step_next (Proof.Steps.push1 (a := 103) (by rfl) (by rfl))) (of_decide_eq_true rfl)
      rcases branch p53 (by rfl) (by rw [destinations]; decide +kernel) (by simp) with ⟨g55,p55⟩ | ⟨g55,q⟩
      case inr =>
        have d0 := instruction q 104 [(s.current 0), param0, param0] (Region.op5b (by rfl)) (of_decide_eq_true rfl)
        have p104 := instruction d0 105 [param0, (s.current 0), param0, param0] (Region.op81 (by rfl)) (of_decide_eq_true rfl)
        have failed := Auto.typed (m := m0) (errors := spec.errors) ⟨"Insufficient", [.uint]⟩ [param0] [(s.current 0), param0, param0] p104 encoder0 (by decide +kernel) rfl (by simp)
        have receipt : Settles code i e s m0 (.failure (.typed "Insufficient" [param0])) s spec.errors := failed
        refine combine good receipt inputs (obligation0_2 s e param0 param1 good a0 a1 g36 g44 g55 env.1) ?_
        repeat' first | exact Preserves.refl | apply Preserves.touch | apply Preserves.store <;> try decide +kernel
      have exact56 := arithmetic0_56 s e param0 param1 good a0 a1 g36 g44 g55
      have p56 := instruction p55 57 [(((s.current 0)+modulus-param0)%modulus), param0] (Region.op03 (by rfl)) (of_decide_eq_true rfl)
      rw [exact56] at p56
      have p57 := instruction p56 58 [0, ((s.current 0)-param0), param0] (Region.op5f (by rfl)) (of_decide_eq_true rfl)
      by_cases hs : e.static = true
      · have failed := p57.staticWrite (by rfl) hs
        have receipt : Settles code i e s m0 (.failure .staticViolation) s spec.errors := ⟨hs,rfl,failed⟩
        refine combine good receipt inputs (obligation0_22 s e param0 param1 good a0 a1 g36 g44 g55 env.1 hs) ?_
        repeat' first | exact Preserves.refl | apply Preserves.touch | apply Preserves.store <;> try decide +kernel
      have writable : e.static = false := by simpa using hs
      have p58 := p57.store (by rfl) writable (by simp)
      have log0 := Auto.record (pc := 59) (off := 0) ⟨⟨"Sent", [.uint], [false]⟩, [param0]⟩ [] p58 (by change eventBlock code 59 0 (eventTag ⟨"Sent", [.uint], [false]⟩) 1 0 = true; decide +kernel) (by simp only [List.length_nil, List.length_append, sizeWords] <;> rfl) (by decide) (by simp [fields]) (by simp [fields])
      obtain ⟨_,logged0⟩ := log0.2 writable
      have paid := logged0.halt (rev := false) (data := []) (by rfl) (Nat.le_refl _)
      have receipt : Settles code i e s m0 (.success 0) (logOne ((s.touch 0).store e 0 ((s.current 0)-param0)) e ⟨⟨"Sent", [.uint], [false]⟩, [param0]⟩) spec.errors [⟨⟨"Sent", [.uint], [false]⟩, [param0]⟩] := ⟨rfl,fun h => (hs h).elim,_,paid⟩
      refine combine good receipt inputs (obligation0_41 s e param0 param1 good a0 a1 g36 g44 g55 env.1 writable) ?_
      apply Preserves.log
      apply Preserves.store
      · decide +kernel
      exact Preserves.refl
    have paid := p44.halt (rev := false) (data := []) (by rfl) (Nat.le_refl _)
    have receipt : Settles code i e s m0 (.success 0) s spec.errors := ⟨rfl,fun _ => rfl,_,paid⟩
    refine combine good receipt inputs (obligation0_78 s e param0 param1 good a0 a1 g36 g44 env.1) ?_
    repeat' first | exact Preserves.refl | apply Preserves.touch | apply Preserves.store <;> try decide +kernel
  have paid := p36.halt (rev := false) (data := []) (by rfl) (Nat.le_refl _)
  have receipt : Settles code i e s m0 (.success 0) s spec.errors := ⟨rfl,fun _ => rfl,_,paid⟩
  refine combine good receipt inputs (obligation0_103 s e param0 param1 good a0 a1 g36 env.1) ?_
  repeat' first | exact Preserves.refl | apply Preserves.touch | apply Preserves.store <;> try decide +kernel

theorem runtime : Runtime spec layout code := by
  apply dispatch.runtime
  · intro k
    cases k
    · exact arm0
  · intro k
    cases k
    · exact screen0.dirty (keep := false)

def creation : Bytes := [52, 96, 117, 87, 97, 39, 16, 95, 85, 96, 119, 128, 96, 18, 95, 57, 95, 243, 95, 53, 96, 224, 28, 99, 214, 90, 6, 176, 24, 96, 68, 54, 16, 23, 52, 23, 96, 99, 87, 96, 36, 53, 96, 1, 28, 96, 99, 87, 96, 4, 53, 128, 96, 38, 87, 0, 91, 96, 36, 53, 96, 46, 87, 0, 91, 128, 95, 84, 128, 130, 17, 96, 103, 87, 3, 95, 85, 89, 82, 127, 255, 158, 185, 210, 108, 79, 3, 156, 119, 251, 105, 247, 44, 220, 214, 47, 41, 66, 175, 228, 217, 92, 123, 0, 145, 156, 155, 106, 107, 240, 3, 241, 96, 32, 95, 161, 0, 91, 95, 95, 253, 91, 129, 99, 145, 188, 197, 100, 89, 82, 89, 82, 96, 36, 96, 28, 253]
def assignments : Genesis := ⟨[], [("reserve", 10000)], []⟩

theorem verified : Verified source spec layout assignments creation code := by
  refine ⟨parsed, Genesis.run (by decide +kernel) (by decide +kernel), ?_, runtime, by decide +kernel, by decide +kernel⟩
  intro sender addr access valid
  dsimp only
  have good : Good spec layout
      (Genesis.apply (slot layout) assignments sender (Deployment.initial addr access)) := by
    constructor
    · simp [Genesis.apply, Genesis.Endow.apply, Genesis.scalars, Genesis.stamp, Proof.Inventory.Boot.applyAll, assignments, Storage.State.Valid, Storage.State.store,
        Deployment.initial, Storage.State.touch, slot, layout, List.lookup, modulus]
      all_goals intro k _ <;> repeat' first | split | decide | omega
    · simp [Genesis.apply, Genesis.Endow.apply, Genesis.scalars, Genesis.stamp, Proof.Inventory.Boot.applyAll, assignments, spec, Contract.invariant, Ty.fits,
        Invariant.holdsAt, Expr.eval, state, layout, slot, List.lookup, Storage.State.store,
        Storage.State.touch, Deployment.initial, bind, Option.bind, pure, valid, *]
      all_goals try simp (disch := omega) only [ite_eq_right, ite_eq_left]
      all_goals omega
  refine ⟨⟨dispatch.valid,decide_eq_true valid,{result := .success 0, updates := [.assign (.scalar "reserve") 10000]},
    ?_,rfl,?_,good.2⟩,good⟩
  · rfl
  · apply namedEquations (l := layout) rfl
    · simp [layout, Update.target]
    · intros; rfl
    · simp [layout, state, List.lookup, equation, Equation.holds, Update.target, empty,
        Genesis.apply, Genesis.Endow.apply, Genesis.scalars, Genesis.stamp, Proof.Inventory.Boot.applyAll, assignments, Storage.State.store, slot, Deployment.initial,
        Storage.State.touch]

#print axioms verified
end Hence.Generated
