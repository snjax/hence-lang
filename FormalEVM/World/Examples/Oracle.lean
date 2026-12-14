import FormalEVM.World

namespace FormalEVM.World.Examples.Oracle

/-- A constant function as an external code fragment. Its fallback is the
    same function. This intentionally makes no selector rejection claim. -/
def code : Bytes := [0x60, 42, 0x5f, 0x52, 0x60, 32, 0x5f, 0xf3]

def quote (_ : EVM.Input) : EVM.Bill := ⟨16, false, EVM.write 32 42⟩

theorem body (i : EVM.Input) (gas : Nat) : EVM.run code i gas = (quote i).settle gas := by
  exact EVM.verified (n := 6) rfl gas

def target : Address := ⟨1024, by decide⟩

def lookup (_ : Nat) (a : Address) : Bytes := if a = target then code else []

def machine : Machine Nat Phase.Event := Pure.machine lookup

def scope : Domain Nat := fun _ f => f.codeAt = target

def registry : Registry Nat Phase.Event :=
  ⟨fun _ => Pure.spec quote, fun _ => code, fun _ => Pure.spec quote⟩

def interaction (d : DSL.Dependency) : DSL.Interaction :=
  ⟨.addr target.val, ⟨"read", [], .uint, .view⟩, [], d, .closed⟩

def child (ids : Wire.Selectors) (p : Frame) (gas : Nat) : Frame :=
  ⟨target, target, p.owner, 0, Wire.pack 4 (ids "read()").val, gas, true⟩

theorem prepared (d : DSL.Dependency) (ids : Wire.Selectors) (p : Frame) (gas : Nat) :
    Wire.frame ids (interaction d) {} p gas = some (child ids p gas) := by rfl

theorem oracle : Certified machine scope code (Pure.spec quote) :=
  Pure.atTarget (atCode := lookup) (target := target) body (by simp [lookup])

/-- ABI-only callers cannot infer a return value. Here even malformed or
    failed returns are covered. A boolean false does not count as consent. -/
def accept (e : Exit) : Bool := Wire.decode .bool e == .value 1

theorem abi (m : Machine Nat Phase.Event) (tot : Total scope m.step) :
    Total scope m.step ∧ Covers scope m.step
      (fun w _ a => (accept a.exit = true → a.exit.success = true) ∧
        (a.exit.success = false → a.finish w = w)) := by
  apply compose m scope registry .abi tot trivial
  intro w _ a _ _
  exact ⟨by cases a.exit <;> simp [accept, Wire.decode, Exit.success], a.rollback w⟩

/-- This result remains conditional on the external promise. -/
theorem assumed (m : Machine Nat Phase.Event) (tot : Total scope m.step)
    (promise : Covers scope m.step (Pure.spec quote)) :
    Total scope m.step ∧ Covers scope m.step
      (fun w _ a => a.finish w = w ∧ a.observed = []) :=
  compose m scope registry (.assumed "constant") tot promise (fun _ _ _ _ => Pure.unchanged)

def boundary (w : Nat) : Boundary Nat Nat Nat :=
  ⟨id, w, fun snap _ => some snap, fun _ _ _ => none⟩

def answer (gas : Nat) : Wire.Decoded := if gas < 16 then .exception else .value 42

/-- The certified caller needs no external promise. The domain checks the
    address; it imposes no precondition on gas or the parent frame. -/
theorem certified (ids : Wire.Selectors) (p : Frame) (gas w : Nat) :
    (∃ a, machine.step w (child ids p gas) a) ∧
    ∀ a, machine.step w (child ids p gas) a →
      a.finish w = w ∧ Wire.decode .uint a.exit = answer gas ∧
      a.gasLeft = gas - 16 ∧ a.observed = [] := by
  let f := child ids p gas
  have actual := (Certified.actual _ _ oracle).2 w f
  have call := (boundary w).handoff (prepared (.certified "constant") ids p gas)
    (m := machine) (domain := scope) (r := registry) oracle trivial (w := w) rfl
    (valid := fun n => n = w) rfl
    (Phase.preserves_closed rfl _)
    (fun a step => Pure.models _ _ (actual a rfl step))
    (post := fun s n => s = w ∧ n = answer gas) (by
      intro a summary
      refine ⟨(Pure.unchanged (quote := quote) summary).1, ?_⟩
      change a = Pure.expected (quote _) w gas at summary
      subst a
      simp only [Pure.expected, answer, quote]
      by_cases low : gas < 16 <;> simp only [low, ↓reduceIte] <;> rfl)
  refine ⟨call.2.1, ?_⟩
  intro a step
  obtain ⟨same, n⟩ := (call.2.2 a step).1
  have exactBill := actual a rfl step
  refine ⟨same, n, ?_, (Pure.unchanged exactBill).2⟩
  unfold Pure.spec at exactBill
  subst a
  simp only [Pure.expected, quote, f, child]
  split <;> simp <;> omega

example : accept (.returned (EVM.write 32 0)) = false := by decide
example : accept (.returned (EVM.write 32 2)) = false := by decide
example : accept (.returned [1]) = false := by decide
example : accept (.returned []) = false := by decide
example : accept (.returned (EVM.write 32 1)) = true := by decide
example : accept (.reverted (EVM.write 32 1)) = false := by decide
example : accept .exception = false := by decide
example : accept .refused = false := by decide

end FormalEVM.World.Examples.Oracle
