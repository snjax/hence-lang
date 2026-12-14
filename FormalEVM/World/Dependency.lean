import FormalEVM.World.Frame
import FormalEVM.DSL.Core

namespace FormalEVM.World

/-- Part of the approved problem. An assumed rule and a bytecode certificate
    live in disjoint namespaces, even when their display names agree. -/
structure Registry (S O : Type) where
  assumption : String → Rule S O
  artifact : String → Bytes
  specification : String → Rule S O

variable {S O : Type} (m : Machine S O) (domain : Domain S)

/-- Include every execution, even failed or malformed ones. -/
def Covers (real spec : Rule S O) : Prop :=
  ∀ s f a, domain s f → real s f a → spec s f a

/-- Totality is separate so that an interpreter's missing branch cannot
    disappear through an implication. This is not a success guarantee. -/
def Total (real : Rule S O) : Prop :=
  ∀ s f, domain s f → ∃ a, real s f a

/-- One contract image at this call site. For an upgradeable dependency the
    body proof must also cover every implementation the proxy may select. -/
structure Certified (image : Bytes) (spec : Rule S O) : Prop where
  installed : ∀ s f, domain s f → m.code s f.codeAt = image
  total : Total domain (m.run image)
  conforms : Covers domain (m.run image) spec

theorem Certified.actual {image : Bytes} {spec : Rule S O}
    (h : Certified m domain image spec) :
    Total domain m.step ∧ Covers domain m.step spec := by
  constructor
  · intro s f d
    unfold Machine.step
    rw [h.installed s f d]
    exact h.total s f d
  · intro s f a d step
    unfold Machine.step at step
    rw [h.installed s f d] at step
    exact h.conforms s f a d step

variable (r : Registry S O)

/-- The ABI determines how to ask and parse. It alone implies no remote
    effect, no success, and no restriction on callback histories. -/
def summary : DSL.Dependency → Rule S O
  | .abi => fun _ _ _ => True
  | .assumed name => r.assumption name
  | .certified name => r.specification name

/-- This predicate must be exposed as a premise of every conditional result. -/
def Assumptions : DSL.Dependency → Prop
  | .assumed name => Covers domain m.step (r.assumption name)
  | _ => True

/-- These are proof obligations, never network assumptions. -/
def Evidence : DSL.Dependency → Prop
  | .certified name => Certified m domain (r.artifact name) (r.specification name)
  | _ => Total domain m.step

theorem discharge (d : DSL.Dependency)
    (checked : Evidence m domain r d) (env : Assumptions m domain r d) :
    Total domain m.step ∧ Covers domain m.step (summary r d) := by
  cases d with
  | abi => exact ⟨checked, fun _ _ _ _ _ => trivial⟩
  | assumed _ => exact ⟨checked, env⟩
  | certified _ => exact Certified.actual m domain checked

/-- Continuations are monotone in their input relation. Prove the continuation
    on the advertised (possibly wider) relation, use it on real executions. -/
theorem compose (d : DSL.Dependency)
    (checked : Evidence m domain r d) (env : Assumptions m domain r d)
    {post : Rule S O} (cont : Covers domain (summary r d) post) :
    Total domain m.step ∧ Covers domain m.step post := by
  obtain ⟨total, cover⟩ := discharge m domain r d checked env
  exact ⟨total, fun s f a h step => cont s f a h (cover s f a h step)⟩

/-- The caller resumes with the child's committed journal. The continuation
    can inspect both the raw outcome and the complete observation history. -/
def Then (a : Rule S O) (k : S → Frame → Attempt S O → Attempt S O → Prop) : Rule S O :=
  fun s f result => ∃ child, a s f child ∧ k (child.finish s) f child result

theorem liftContinuation {a b : Rule S O} (sub : Covers domain a b)
    (k : S → Frame → Attempt S O → Attempt S O → Prop) :
    Covers domain (Then a k) (Then b k) := by
  rintro s f result h ⟨child, step, rest⟩
  exact ⟨child, sub s f child h step, rest⟩

/-- Existence of a child result and all continuation branches are separate
    obligations. Neither proof implies that the call succeeds. -/
theorem continuationTotal {a : Rule S O} (ha : Total domain a)
    {k : S → Frame → Attempt S O → Attempt S O → Prop}
    (hk : ∀ s f child, domain s f → a s f child →
      ∃ result, k (child.finish s) f child result) :
    Total domain (Then a k) := by
  intro s f h
  obtain ⟨child, run⟩ := ha s f h
  obtain ⟨result, rest⟩ := hk s f child h run
  exact ⟨result, child, run, rest⟩

end FormalEVM.World
