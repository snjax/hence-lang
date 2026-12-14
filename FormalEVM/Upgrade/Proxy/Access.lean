import FormalEVM.Upgrade.Proxy.Execute
import FormalEVM.Upgrade.Rights

namespace FormalEVM.Upgrade.Proxy
open World World.Calls World.Execution
set_option maxRecDepth 5000

variable {d : Addresses} {j : State} {f : Frame} {creator : Address} {s : DSL.State}
  {m : Method} {a : Outcome}

theorem Ready.profile (h : Ready d j f creator s) (hit : Matches m (Pure.input f)) :
    Profile (implementation s) creator s (Pure.input f) (Execution.context j f)
      (localState j f) m := by
  obtain ⟨_,_,call,cert⟩ := h.matches hit
  exact Upgrade.profile h.reach hit call cert

theorem Ready.refuel (h : Ready d j f creator s) (gas : Nat) :
    Ready d j {f with gas} creator s :=
  ⟨h.toLinked,h.active,h.originals,h.reach,h.represents⟩

theorem Ready.result (h : Ready d j f creator s) (trace : Execution.run j f = some a) :
    a = expected d j f s :=
  Option.some.inj (trace.symm.trans (run h))

private theorem declinedResult (j : State) (n : Nat) (seen : List Observation) :
    (denied j n seen).exit.success = false ∧ (denied j n seen).pending = j := by
  unfold denied
  split <;> exact ⟨rfl,rfl⟩

private theorem done_iff (data : Bytes) (left reserve : Nat) :
    (∃ bs gas, EVM.Result.done false data left = .done false bs gas ∧ 20 ≤ reserve + gas) ↔
      20 ≤ reserve + left := by
  constructor
  · rintro ⟨_,_,h,ok⟩; cases h; exact ok
  · exact fun ok => ⟨data,left,rfl,ok⟩

private theorem committedResult (d : Addresses) (j : State) (f : Frame)
    (post : EVM.Storage.State) (r : EVM.Result) :
    (settled d j f post r).exit.success = true ↔
      ∃ bs left, r = .done false bs left ∧ 20 ≤ reserve d j f + left := by
  cases r with
  | exception | unsupported => simp [settled,(declinedResult _ _ _).1]
  | done reverted bs left =>
    cases reverted
    · simp only [settled,accepted,done_iff]
      split <;> simp [Exit.success] <;> omega
    · simp [settled,(declinedResult _ _ _).1]

theorem successCode (d : Addresses) (j : State) (f : Frame) (image : Bytes) :
    (expectedCode d j f image).exit.success = true ↔
      prepareFee j f + fee d j f ≤ f.gas ∧ j.depth < 1024 ∧
      ∃ bs left, (executeCode d j f image).1 = .done false bs left ∧
        20 ≤ reserve d j f + left := by
  unfold expectedCode
  split
  next low => simp [Exit.success,Nat.not_le.mpr low]
  next paid =>
    split
    next deep => simp [(declinedResult _ _ _).1,Nat.not_lt.mpr deep]
    next shallow =>
      exact (committedResult _ _ _ _ _).trans
        (by simp [Nat.le_of_not_lt paid,Nat.lt_of_not_le shallow])

theorem success (d : Addresses) (j : State) (f : Frame) (s : DSL.State) :
    (expected d j f s).exit.success = true ↔
      prepareFee j f + fee d j f ≤ f.gas ∧ j.depth < 1024 ∧
      ∃ bs left, (execute d j f s).1 = .done false bs left ∧
        20 ≤ reserve d j f + left :=
  successCode d j f (implementation s)

private theorem rollback (d : Addresses) (j : State) (f : Frame)
    (post : EVM.Storage.State) (r : EVM.Result)
    (failed : (settled d j f post r).exit.success = false) :
    (settled d j f post r).pending = j := by
  cases r with
  | exception | unsupported => exact (declinedResult _ _ _).2
  | done reverted bs left =>
    cases reverted
    · simp only [settled,accepted] at failed ⊢
      split <;> simp_all [Exit.success]
    · exact (declinedResult _ _ _).2

theorem rollbackCode {image : Bytes}
    (failed : (expectedCode d j f image).exit.success = false) :
    (expectedCode d j f image).pending = j := by
  unfold expectedCode at failed ⊢
  split
  · rfl
  next paid =>
    split
    · exact (declinedResult _ _ _).2
    next shallow =>
      rw [ite_eq_right paid,ite_eq_right shallow] at failed
      exact Proxy.rollback _ _ _ _ _ failed

theorem Ready.rollback (h : Ready d j f creator s) (trace : Execution.run j f = some a)
    (failed : a.exit.success = false) : a.pending = j := by
  rw [h.result trace] at failed ⊢
  exact rollbackCode failed

/-- Exact inverse of the EIP-150 cap and the cost of the parent return.
    Even when a child has succeeded it can still lose all its effects. -/
def threshold (overhead need cost : Nat) :=
  overhead + max (need + (need-1)/63) (20+cost)

private theorem threshold_iff (overhead gas need cost : Nat) (enough : cost ≤ need) :
    let b := gas-overhead
    let g := b-b/64
    threshold overhead need cost ≤ gas ↔
      overhead ≤ gas ∧ need ≤ g ∧ 20 ≤ b - g + (g-cost) := by
  simp only [threshold]
  omega

private theorem budget_iff (d : Addresses) (j : State) (f : Frame) (need cost : Nat)
    (enough : cost ≤ need) :
    threshold (prepareFee j f + fee d j f) need cost ≤ f.gas ↔
      prepareFee j f + fee d j f ≤ f.gas ∧ need ≤ grant d j f ∧
      20 ≤ reserve d j f + (grant d j f-cost) := by
  unfold reserve grant budget
  rw [Nat.sub_sub f.gas (prepareFee j f) (fee d j f)]
  exact threshold_iff _ _ _ _ enough

def Permitted (s : DSL.State) (j : State) (f : Frame) (m : Method) : Prop :=
  Allowed s (Execution.context j f) (Pure.input f) m

private theorem fee_eq (d : Addresses) (j : State) (f : Frame) (gas : Nat) :
    fee d j {f with gas} = fee d j f := by
  simp only [fee,overhead,Message.memorySize,before,message,Message.transfer,localState,↓reduceIte]
  rfl

private theorem ran (d : Addresses) (j : State) (f : Frame) (image : Bytes) (gas : Nat) :
    executeCode d j {f with gas} image =
      EVM.Storage.run image (Pure.input f) (Execution.context j f)
        (grant d j {f with gas}) (localState j f) := by rfl

/-- The implementation supplies an independent proof of its success threshold.
    The proxy transformer then accounts for depth, gas capping and final return. -/
inductive AccessPlan (image : Bytes) (j : State) (f : Frame) (allowed : Prop) : Prop where
  | allow {need cost : Nat} {data : Bytes} {post : EVM.Storage.State}
      (enough : cost ≤ need) (ok : allowed)
      (run : ∀ gas, EVM.Storage.run image (Pure.input f) (Execution.context j f) gas
        (localState j f) = if gas < need then (.exception,localState j f)
          else (.done false data (gas-cost),post))
  | deny (forbidden : ¬allowed)
      (run : ∀ gas, ¬Succeeds (EVM.Storage.run image (Pure.input f) (Execution.context j f)
        gas (localState j f)))

theorem availableCode {image : Bytes} {allowed : Prop}
    (exec : ∀ gas, Execution.run j {f with gas} = some (expectedCode d j {f with gas} image))
    (plan : AccessPlan image j f allowed) :
    ∃ need, ∀ gas, (∃ a, Execution.run j {f with gas} = some a ∧ a.exit.success = true) ↔
      allowed ∧ j.depth < 1024 ∧ need ≤ gas := by
  cases plan with
  | deny forbidden no =>
    refine ⟨0,fun gas => ?_⟩
    rw [exec gas]
    simp only [Option.some.injEq,exists_eq_left',successCode,forbidden,
      false_and,iff_false]
    rintro ⟨_,_,bs,left,exit,_⟩
    rw [ran] at exit
    exact no _ ⟨bs,left,exit⟩
  | @allow need cost data post enough ok body =>
    refine ⟨threshold (prepareFee j f + fee d j f) need cost,fun gas => ?_⟩
    rw [exec gas]
    simp only [Option.some.injEq,exists_eq_left',successCode,ran,body,
      ok,true_and]
    have valid := budget_iff d j {f with gas} need cost enough
    rw [fee_eq] at valid ⊢
    change threshold (prepareFee j f + fee d j f) need cost ≤ gas ↔
      prepareFee j f + fee d j f ≤ gas ∧ _ at valid
    rw [valid]
    have prep : prepareFee j {f with gas} = prepareFee j f := rfl
    rw [prep]
    split
    · simp; omega
    · simp only [done_iff]; omega

/-- Gas-independent rights with an exact minimum gas for every successful
    request. Forbidden methods and calls at depth 1024 can never succeed. -/
theorem Ready.available (h : Ready d j f creator s) (hit : Matches m (Pure.input f)) :
    ∃ need, ∀ gas, (∃ a, Execution.run j {f with gas} = some a ∧ a.exit.success = true) ↔
      Permitted s j f m ∧ j.depth < 1024 ∧ need ≤ gas := by
  apply availableCode (image := implementation s) (fun gas => run (h.refuel gas))
  cases h.profile hit with
  | deny forbidden no => exact .deny forbidden (fun gas => (no gas).1)
  | allow enough done body => exact .allow enough done.allowed body

end FormalEVM.Upgrade.Proxy
