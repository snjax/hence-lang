import FormalEVM.World
import FormalEVM.DSL.Examples.Quota

namespace FormalEVM.World.Examples.Quota

open DSL

abbrev protocol := DSL.Examples.Quota
abbrev admin := Key.scalar "admin"
abbrev version := Key.scalar "version"
abbrev used (n : Nat) := Key.field "used" n
abbrev limit (n : Nat) := Key.field "limit" n

private def configure := protocol.methods[0]'(by decide)
private def upgrade := protocol.methods[1]'(by decide)
private def consume := protocol.methods[2]'(by decide)
private def available := protocol.methods[3]'(by decide)

def switched (s : State) : State := fun k => if k = version then 2 else s k
def accepted : Plan := {result := .success 0, updates := [.assign version 2]}
def denied : Plan := {result := .failure .empty}
def blocked : Plan := {result := .failure .staticViolation}

def plan (c : Context) : Plan :=
  if c.args = [] ∧ c.sender = c.read admin ∧ c.read version = 1 then
    if c.static then blocked else accepted
  else denied

theorem execute (c : Context) (rs : List Reply) :
    upgrade.execute c rs = if rs.isEmpty then some (plan c) else none := by
  cases h : c.args with
  | cons => cases rs <;> simp [Method.execute, upgrade, protocol, DSL.Examples.Quota,
      Signature.accepts, h, plan, denied]
  | nil =>
    simp [Method.execute, upgrade, protocol, DSL.Examples.Quota, Signature.accepts, h,
      DSL.Frame.step, enabled, DSL.Frame.apply, Expr.eval, plan, admin, version]

    by_cases who : c.sender = c.read (.scalar "admin")
    · by_cases tag : c.read (.scalar "version") = 1
      · cases c.static <;> cases rs <;> simp only [who, tag, ↓reduceIte] <;> rfl
      · cases rs <;> simp only [who, tag, ↓reduceIte] <;> rfl
    · cases rs <;> simp only [who, ↓reduceIte] <;> rfl


theorem switched_invariant {s : State} (valid : protocol.invariant s) :
    protocol.invariant (switched s) := by
  simp [Contract.invariant, protocol, DSL.Examples.Quota, Invariant.holdsAt, Expr.eval,
    switched, version] at valid ⊢
  exact ⟨valid.1, valid.2.1, valid.2.2.1⟩

theorem transition {s t : State} (valid : protocol.invariant s) :
    accepted.realizes protocol s t ↔ t = switched s := by
  constructor
  · intro h
    have eq : Equations [.assign version 2] s t := h.1
    funext k
    by_cases v : k = version
    · subst k
      exact (eq version).2
    · rw [eq.frame (by simp [Update.target, Ne.symm v])]
      simp [switched, v]
  · rintro rfl
    refine ⟨?_, switched_invariant valid⟩
    intro k
    by_cases v : k = version
    · subst k; exact ⟨by decide, rfl⟩
    · simp [accepted, equation, Equation.holds, Update.target, v, Ne.symm v, switched]

theorem upgrade_exact {c : Context} (valid : protocol.invariant c.read)
    (sender : Ty.address.fits c.sender = true) (rs : List Reply) (out : Outcome) (t : State) :
    protocol.admits "upgrade" c rs out t ↔
      rs = [] ∧ out = (plan c).toOutcome ∧
      t = (if c.args = [] ∧ c.sender = c.read admin ∧ c.read version = 1 ∧ c.static = false
           then switched c.read else c.read) := by
  have found : protocol.method "upgrade" = some upgrade := by rfl
  simp only [Contract.admits, show protocol.valid = true from DSL.Examples.Quota.checked, sender,
    valid, found, true_and, execute]
  cases rs with
  | cons => simp
  | nil =>
    simp [plan]
    by_cases authorized : c.args = [] ∧ c.sender = c.read admin ∧ c.read version = 1
    · obtain ⟨args, who, tag⟩ := authorized
      cases mode : c.static
      · simp [args, who, tag, transition valid]
      · simp [args, who, tag, blocked, Plan.realizes, eq_comm]
    · simp only [authorized, ↓reduceIte]
      simp [denied, Plan.realizes]
      grind

private theorem consume_first {c : Context} (one : c.read version = 1) (rs : List Reply) :
    consume.execute c rs = if rs.isEmpty then some denied else none := by
  unfold Method.execute
  split
  · cases rs <;> rfl
  · change c.read (.scalar "version") = 1 at one
    simp [consume, protocol, DSL.Examples.Quota, DSL.Frame.step, enabled,
      DSL.Frame.apply, Expr.eval, one]
    cases rs <;> rfl

def Stable (s t : State) : Prop :=
  t admin = s admin ∧ (t version = 1 → s version = 1 ∧ ∀ n, t (used n) = s (used n))

private theorem stable_id (s : State) : Stable s s :=
  ⟨rfl, fun h => ⟨h, fun _ => rfl⟩⟩

private theorem untouched {m : Method} {c rs p t}
    (done : m.execute c rs = some p) (ok : p.realizes protocol c.read t)
    (who : ∀ r ∈ m.body, Footprint.Skips admin r)
    (tag : ∀ r ∈ m.body, Footprint.Skips version r)
    (fresh : c.read version = 1 → ∀ n, t (used n) = c.read (used n)) :
    Stable c.read t := by
  refine ⟨Footprint.unchanged who done ok, fun h => ?_⟩
  have one := (Footprint.unchanged tag done ok).symm.trans h
  exact ⟨one, fresh one⟩


/-- No public method can replace the admin, reactivate V1, or write a
    reserved counter while staying in V1. This includes malformed requests. -/
theorem stable_step {name c rs out t} (call : protocol.admits name c rs out t) :
    Stable c.read t ∧ protocol.invariant t := by
  obtain ⟨_, _, valid, dispatch⟩ := call
  cases found : protocol.method name with
  | none =>
    rw [found] at dispatch
    obtain ⟨_, _, rfl⟩ := dispatch
    exact ⟨stable_id _, valid⟩
  | some m =>
    rw [found] at dispatch
    obtain ⟨p, done, _, ok⟩ := dispatch
    refine ⟨?_, ?_⟩
    · have known : m ∈ [configure, upgrade, consume, available] :=
        List.mem_of_find?_eq_some found
      simp only [List.mem_cons, List.not_mem_nil, or_false] at known
      rcases known with rfl | rfl | rfl | rfl
      · refine untouched done ok ?_ ?_ (fun _ n => Footprint.unchanged ?_ done ok)
        all_goals simp [configure, protocol, DSL.Examples.Quota, Footprint.Skips, Expr.key,
          admin, version, used, Option.bind_eq_some_iff]
      · rw [execute] at done
        split at done
        · cases done
          unfold plan at ok
          split at ok
          · split at ok
            · change c.read = t at ok
              subst t; exact stable_id _
            · rw [(transition valid).mp ok]
              exact ⟨rfl, by simp [switched]⟩
          · change c.read = t at ok
            subst t; exact stable_id _
        · contradiction
      · refine untouched done ok ?_ ?_ ?_
        · simp [consume, protocol, DSL.Examples.Quota, Footprint.Skips, Expr.key, Expr.eval, admin]
        · simp [consume, protocol, DSL.Examples.Quota, Footprint.Skips, Expr.key, Expr.eval, version]
        · intro one n
          rw [consume_first one] at done
          split at done
          · cases done
            change c.read = t at ok
            rw [ok]
          · contradiction
      · refine untouched done ok ?_ ?_ (fun _ n => Footprint.unchanged ?_ done ok)
        all_goals simp [available, protocol, DSL.Examples.Quota]
    · unfold Plan.realizes at ok
      split at ok
      · rw [← ok]; exact valid
      · exact ok.2

inductive Reachable (creator : Address) : State → Prop
  | initial {rs out s} (init : protocol.initializes creator.val rs out s) : Reachable creator s
  | step {name c rs out t} (history : Reachable creator c.read)
      (call : protocol.admits name c rs out t) : Reachable creator t

theorem history {creator s} (h : Reachable creator s) :
    protocol.invariant s ∧ s admin = creator.val ∧
    (s version = 1 → ∀ n, s (used n) = 0) := by
  induction h with
  | @initial rs out s init =>
    obtain ⟨_, _, p, run, _, ok⟩ := init
    have executes : protocol.initializer.execute {sender := creator.val} rs =
        if rs.isEmpty then some { result := .success 0, updates :=
          [.assign admin creator.val, .assign version 1] } else none := by cases rs <;> rfl
    rw [executes] at run
    split at run
    · cases run
      refine ⟨ok.2, (ok.1 admin).2, ?_⟩
      intro _ n
      exact Plan.initial_zero ok (by simp [Update.target, admin, version, used])
    · contradiction
  | step _ call ih =>
    obtain ⟨⟨who, reserve⟩, valid⟩ := stable_step call
    refine ⟨valid, who.trans ih.2.1, ?_⟩
    intro one n
    obtain ⟨first, preserve⟩ := reserve one
    exact (preserve n).trans (ih.2.2 first n)


/-- A concrete witness that the history theorem has inhabited V1 states. -/
def genesis (creator : Address) : State := fun k =>
  if k = version then 1 else if k = admin then creator.val else 0

theorem created (creator : Address) : Reachable creator (genesis creator) := by
  apply Reachable.initial (rs := []) (out := {result := .success 0})
  refine ⟨DSL.Examples.Quota.checked, by simp [Ty.fits, creator.isLt],
    { result := .success 0, updates := [.assign admin creator.val, .assign version 1] },
    rfl, rfl, ?_, ?_⟩
  · intro k
    by_cases tag : k = version
    · subst k; exact ⟨Nat.zero_le _, rfl⟩
    by_cases who : k = admin
    · subst k; exact ⟨Nat.zero_le _, rfl⟩
    simp [equation, Update.target, Ne.symm who, Ne.symm tag, Equation.holds,
      genesis, tag, who, DSL.empty]
  · simp [protocol, DSL.Examples.Quota, Contract.invariant, Invariant.holdsAt,
      Expr.eval, genesis, version, admin, Ty.fits, creator.isLt]

def Carry (s t : State) : Prop :=
  t version = 2 ∧ (∀ k, k ≠ version → t k = s k) ∧ ∀ n, t (used n) = 0

theorem unique {s t} (carry : Carry s t) : t = switched s := by
  funext k
  by_cases tag : k = version
  · subst k; exact carry.1
  · rw [carry.2.1 k tag]
    simp [switched, tag]

def request (s : State) (a : Address) : Context := {sender := a.val, read := s}

theorem migrate {creator s} (reach : Reachable creator s) (v1 : s version = 1) :
    let t := switched s
    protocol.admits "upgrade" (request s creator) [] accepted.toOutcome t ∧
    Carry s t ∧ Reachable creator t ∧ protocol.invariant t ∧
    (∀ caller, protocol.admits "upgrade" (request t caller) [] denied.toOutcome t) ∧
    (∀ other, other ≠ creator →
      protocol.admits "upgrade" (request s other) [] denied.toOutcome s) := by
  obtain ⟨valid, who, fresh⟩ := history reach
  have commit : protocol.admits "upgrade" (request s creator) [] accepted.toOutcome (switched s) := by
    apply (upgrade_exact valid (by simp [request, Ty.fits, creator.isLt]) _ _ _).mpr
    simp [request, plan, who, v1]
  refine ⟨commit, ⟨rfl, fun k ne => by simp [switched, ne], ?_⟩,
    .step reach commit, switched_invariant valid, ?_, ?_⟩
  · intro n; exact fresh v1 n
  · intro caller
    apply (upgrade_exact (switched_invariant valid)
      (by simp [request, Ty.fits, caller.isLt]) _ _ _).mpr
    simp [request, plan, switched]
  · intro other diff
    have neq : other.val ≠ creator.val := fun eq => diff (Fin.ext eq)
    apply (upgrade_exact valid (by simp [request, Ty.fits, other.isLt]) _ _ _).mpr
    simp [request, plan, who, neq]


/- An executable layout. Version and admin occupy 0 and 1. For each
   address the limit and the reserved counter occupy adjacent words. -/
inductive Cell where
  | tag | administrator | ceiling (a : Address) | spent (a : Address)
  deriving DecidableEq

def Cell.key : Cell → Key
  | .tag => version
  | .administrator => admin
  | .ceiling a => limit a.val
  | .spent a => used a.val

def slot : Cell → Word
  | .tag => 0
  | .administrator => 1
  | .ceiling a => ⟨2 + 2 * a.val, by have := a.isLt; omega⟩
  | .spent a => ⟨3 + 2 * a.val, by have := a.isLt; omega⟩

def locate (k : Word) : Option Cell :=
  if k.val = 0 then some .tag
  else if k.val = 1 then some .administrator
  else
    let i := (k.val - 2) / 2
    if h : i < 2^160 then
      if k.val % 2 = 0 then some (.ceiling ⟨i,h⟩) else some (.spent ⟨i,h⟩)
    else none

theorem inverse (k : Cell) : locate (slot k) = some k := by
  cases k with
  | tag | administrator => rfl
  | ceiling a =>
    have bound := a.isLt
    have parity : (2 + 2 * a.val) % 2 = 0 := by omega
    have pos : 2 + 2 * a.val ≠ 1 := by omega
    simp [locate, slot, parity, pos, bound]
  | spent a =>
    have bound := a.isLt
    have idx : (3 + 2 * a.val - 2) / 2 = a.val := by omega
    have pos : 3 + 2 * a.val ≠ 1 := by omega
    simp [locate, slot, idx, pos, bound]

def layout : Layout Cell := ⟨slot, fun {i j} e =>
  Option.some.inj ((inverse i).symm.trans ((congrArg locate e).trans (inverse j)))⟩

def encode (s : State) : Store := fun w =>
  match locate w with
  | some k => Fin.ofNat _ (s k.key)
  | none => 0

def Rep (w : Store) (s : State) := layout.Stores w (fun k => s k.key)

theorem bound {s} (valid : protocol.invariant s) (k : Cell) : s k.key < 2^256 := by
  simp [protocol, DSL.Examples.Quota, Contract.invariant, Invariant.holdsAt,
    Expr.eval, Ty.fits] at valid
  obtain ⟨adminOk, limits, spent, _, tag⟩ := valid
  cases k with
  | tag | administrator => simp [Cell.key, version, admin]; omega
  | ceiling a | spent a =>
    have low := spent _ a.isLt
    have high := limits _ a.isLt
    simp [Cell.key, limit, used]
    omega

theorem represents {s} (valid : protocol.invariant s) : Rep (encode s) s := by
  intro k
  change (encode s (slot k)).val = s k.key
  simp [encode, inverse, Nat.mod_eq_of_lt (bound valid k)]

/-- Installed V1 storage changes at precisely the version slot. Every
    reachable state has a representation, and every representation works. -/
theorem switchStorage {creator s w} (reach : Reachable creator s) (v1 : s version = 1)
    (rep : Rep w s) :
    let after := layout.write w .tag 2
    Rep after (switched s) ∧ Carry s (switched s) ∧
    protocol.invariant (switched s) ∧
    (∀ k, k ≠ 0 → after k = w k) ∧
    (∀ a, after (slot (.spent a)) = 0) := by
  obtain ⟨_, carry, _, valid, _⟩ := migrate reach v1
  refine ⟨?_, carry, valid, fun k h => layout.frame w .tag 2 h, ?_⟩
  · intro k
    have changed := layout.update rep .tag 2 k
    cases k <;> exact changed
  · intro a
    exact layout.reserved rep (i := .tag) (j := .spent a) (by simp) 2
      ((history reach).2.2 v1 _)

end FormalEVM.World.Examples.Quota
