import Hence.Core.Spec.Explained
import Hence.Core.Exec.Build
import Hence.Core.Exec.Commit

/-! Which of the listed reasons to revert can occur.

`Spec.enter_listed` shows that the list of a specification is complete. It is
made from types alone, so it also names reasons that the invariants or the size
of a storage word exclude. A row may be dropped when no failure of any run
satisfies it, and the rows that are left still explain every failure. -/
namespace Hence.Core
open EVM
namespace Spec
variable {p : Core.Spec} {first : Bool} {c : Ctx} {h : Here} {t : Track} {Q : Point → Prop}

/-- Every failure of this run blames only points in `Q`. -/
def Trace.Avoids (p : Core.Spec) (Q : Point → Prop) (r : Trace) : Prop :=
  ∀ why points, r.Reaches p why points → ∀ pt ∈ points, Q pt

@[core_trace] theorem avoids_done (r : Outcome) : (Trace.done r).Avoids p Q ↔ True :=
  iff_true_intro fun _ _ h => nomatch h
@[core_trace] theorem avoids_stuck : Trace.stuck.Avoids p Q ↔ True :=
  iff_true_intro fun _ _ h => nomatch h
@[core_trace] theorem avoids_fail (why : Failure) (pts : List Point) :
    (Trace.fail why pts).Avoids p Q ↔ ∀ pt ∈ pts, Q pt :=
  ⟨fun a => a _ _ .now,fun a _ _ h => by cases h; exact a⟩
@[core_trace] theorem avoids_ite (q : Prop) [Decidable q] (a b : Trace) :
    (if q then a else b).Avoids p Q ↔ (q → a.Avoids p Q) ∧ (¬ q → b.Avoids p Q) := by
  split <;> simp_all

def ended (vs : List Nat) (t : Track) : Commit → Trace
  | .ok u => .done ⟨u,vs,t.logs⟩
  | .fail => .fail .empty t.blame
  | .stuck => .stuck

/-- Why the commit failed is not used. -/
theorem avoids_ended {vs : List Nat} {k : Commit} (a : ∀ pt ∈ t.blame, Q pt) :
    (ended vs t k).Avoids p Q := by
  cases k with
  | ok => exact (avoids_done _).mpr trivial
  | fail => exact (avoids_fail _ _).mpr a
  | stuck => exact avoids_stuck.mpr trivial

@[core_trace] theorem trace_stop (back : Point → List Nat → Track → Trace) (next : Track → Trace) :
    Body.stop.trace p first c h t back next = next t := rfl
@[core_trace] theorem trace_ret (es : List Expr) (back : Point → List Nat → Track → Trace) (next : Track → Trace) :
    (Body.ret es).trace p first c h t back next =
      given (t.toFrame.evalAll c es) (.fail .empty [h.point t.toFrame]) (back (h.point t.toFrame) · t) := by
  rw [Body.trace]; cases t.toFrame.evalAll c es <;> rfl
@[core_trace] theorem trace_step (n : Nat) (names : List String) (st : Step) (rest : Body)
    (back : Point → List Nat → Track → Trace) (next : Track → Trace) :
    (Body.step n names st rest).trace p first c h t back next =
      st.trace p first c {h with line := n} t fun g => rest.trace p first c {h with line := n} g back next := rfl
@[core_trace] theorem trace_branch (n : Nat) (test : Expr) (yes no rest : Body)
    (back : Point → List Nat → Track → Trace) (next : Track → Trace) :
    (Body.branch n test yes no rest).trace p first c h t back next =
      pick (t.toFrame.eval c test) (.fail .empty [(Here.mk n h.path).point t.toFrame])
        (no.trace p first c ⟨n,h.path ++ [⟨t.toFrame,test,false⟩]⟩ t back
          fun g => rest.trace p first c {h with line := n} {g with env := t.env} back next)
        (yes.trace p first c ⟨n,h.path ++ [⟨t.toFrame,test,true⟩]⟩ t back
          fun g => rest.trace p first c {h with line := n} {g with env := t.env} back next) := by
  rw [Body.trace]; cases t.toFrame.eval c test with
  | none => rfl
  | some v => cases v <;> rfl
@[core_trace] theorem trace_inline (n : Nat) (name : String) (names : List String) (args : List Expr)
    (body rest : Body) (back : Point → List Nat → Track → Trace) (next : Track → Trace) :
    (Body.inline n name names args body rest).trace p first c h t back next =
      given (t.toFrame.evalAll c args) (.fail .empty [(Here.mk n h.path).point t.toFrame]) fun vs =>
        body.trace p first c {h with line := n} {t with env := vs}
          (fun _ vs g => rest.trace p first c {h with line := n} {g with env := t.env ++ vs} back next)
          (fun g => rest.trace p first c {h with line := n} {g with env := t.env ++ []} back next) := by
  rw [Body.trace]; cases t.toFrame.evalAll c args <;> rfl

variable {next : Track → Trace}

@[core_trace] theorem trace_bind (e : Expr) : (Step.bind e).trace p first c h t next =
    given (t.toFrame.eval c e) (.fail .empty [h.point t.toFrame]) fun v => next (t.bind [v]) := by
  unfold Step.trace; dsimp only; cases t.toFrame.eval c e <;> rfl
@[core_trace] theorem trace_require (e : Expr) (why : Reason) :
    (Step.require e why).trace p first c h t next =
      pick (t.toFrame.eval c e) (.fail .empty [h.point t.toFrame])
        (.fail (why.eval p t.toFrame c) [h.point t.toFrame]) (next t) := by
  unfold Step.trace; dsimp only; cases t.toFrame.eval c e with
  | none => rfl
  | some v => cases v <;> rfl
@[core_trace] theorem trace_write (T : String) (ks : List Expr) (ch : Change) :
    (Step.write T ks ch).trace p first c h t next =
      given (t.toFrame.evalAll c ks) (.fail .empty [h.point t.toFrame]) fun ks =>
        given (ch.eval t.toFrame c) (.fail .empty [h.point t.toFrame]) fun d =>
          next {t with updates := t.updates ++ [⟨T,ks,d⟩], writes := t.writes ++ [h.point t.toFrame]} := by
  unfold Step.trace; dsimp only
  cases t.toFrame.evalAll c ks <;> cases ch.eval t.toFrame c <;> rfl
@[core_trace] theorem trace_emit (e : String) (es : List Expr) :
    (Step.emit e es).trace p first c h t next =
      given (t.toFrame.evalAll c es) (.fail .empty [h.point t.toFrame]) fun vs =>
        given (p.events.find? (·.name == e)) (.fail .empty [h.point t.toFrame]) fun d =>
          if accepts (d.inputs.map Prod.fst) vs then next {t with logs := t.logs ++ [⟨e,vs⟩]}
          else .fail .empty [h.point t.toFrame] := by
  unfold Step.trace; dsimp only
  cases t.toFrame.evalAll c es <;> cases p.events.find? (·.name == e) <;> rfl
@[core_trace] theorem ending_eq (outs : List Slot) (at' : List Point) (vs : List Nat) :
    ending p first outs at' vs t =
      if accepts outs vs then ended vs t (commit p first t.state t.updates) else .fail .empty at' := by
  unfold ending
  by_cases k : accepts outs vs = true
  · rw [ite_eq_right (by simp [k]),ite_eq_left k]
    cases commit p first t.state t.updates <;> rfl
  · rw [ite_eq_left k,ite_eq_right k]

/-- A choice goes on with every value that it can pick, and fails where there is none. -/
@[core_trace] theorem avoids_choose (k : Choice) (test : Expr) :
    ((Step.choose k test).trace p first c h t next).Avoids p Q ↔
      (∀ n, k.Picks (fun n => test.eval t.state c (t.env ++ [n]) = some 1) n → (next (t.bind [n])).Avoids p Q) ∧
      ((¬ ∃ n, k.Picks (fun n => test.eval t.state c (t.env ++ [n]) = some 1) n) →
        ¬ (k = .only ∧ ∃ n, test.eval t.state c (t.env ++ [n]) = some 1) → Q (h.point t.toFrame)) := by
  unfold Step.trace Expr.True; dsimp only
  split
  · next e =>
    refine ⟨fun a => ⟨fun n picks => ?_,fun no => absurd e no⟩,fun a => a.1 _ e.choose_spec⟩
    rw [picks.unique e.choose_spec]; exact a
  · next e =>
    refine ⟨fun a => ⟨fun n picks => absurd ⟨n,picks⟩ e,fun _ many => ?_⟩,fun a => ?_⟩
    · rw [ite_eq_right many] at a
      exact (avoids_fail _ _).mp a _ (List.mem_singleton.mpr rfl)
    · split
      · exact avoids_stuck.mpr trivial
      · next many =>
        exact (avoids_fail _ _).mpr fun pt mem => List.mem_singleton.mp mem ▸ a.2 e many

/-! The value of a choice with a linear constraint. -/

@[core_trace] theorem picks_max (b n : Nat) : Choice.greatest.Picks (fun n => n ≤ b) n ↔ n = b :=
  ⟨fun h => h.unique ⟨Nat.le_refl _,fun _ h => h⟩,fun h => h ▸ ⟨Nat.le_refl _,fun _ h => h⟩⟩
@[core_trace] theorem picks_min (b n : Nat) : Choice.least.Picks (fun n => b ≤ n) n ↔ n = b :=
  ⟨fun h => h.unique ⟨Nat.le_refl _,fun _ h => h⟩,fun h => h ▸ ⟨Nat.le_refl _,fun _ h => h⟩⟩
@[core_trace] theorem picks_max_mul (a b n : Nat) :
    Choice.greatest.Picks (fun n => n * a ≤ b) n ↔ a ≠ 0 ∧ n = b / a := by
  by_cases z : a = 0
  · subst z
    exact ⟨fun h => by have := h.2 (n+1) (by simp); omega,fun h => absurd rfl h.1⟩
  · have picks : Choice.greatest.Picks (fun n => n * a ≤ b) (b / a) :=
      ⟨Nat.div_mul_le_self _ _,fun m k => (Nat.le_div_iff_mul_le (by omega)).mpr k⟩
    exact ⟨fun h => ⟨z,h.unique picks⟩,fun h => h.2 ▸ picks⟩
@[core_trace] theorem picks_max_mul' (a b n : Nat) :
    Choice.greatest.Picks (fun n => a * n ≤ b) n ↔ a ≠ 0 ∧ n = b / a := by
  simp only [Nat.mul_comm a,picks_max_mul]
@[core_trace] theorem picks_min_mul (a b n : Nat) :
    Choice.least.Picks (fun n => b ≤ n * a) n ↔ (b ≠ 0 → a ≠ 0) ∧ n = if b = 0 then 0 else 1 + (b - 1) / a := by
  by_cases e : b = 0
  · rw [ite_eq_left e]
    have picks : Choice.least.Picks (fun n => b ≤ n * a) 0 := ⟨by simp [e],fun _ _ => Nat.zero_le _⟩
    exact ⟨fun h => ⟨fun x => absurd e x,h.unique picks⟩,fun h => h.2 ▸ picks⟩
  · rw [ite_eq_right e]
    by_cases z : a = 0
    · subst z
      exact ⟨fun h => by have := h.1; simp at this; omega,fun h => absurd rfl (h.1 e)⟩
    · have picks : Choice.least.Picks (fun n => b ≤ n * a) (1 + (b - 1) / a) := by
        rw [← ceil_pred z e]
        exact ⟨(Math.Rounding.ceil_le (by omega)).mp (Nat.le_refl _),fun m k => (Math.Rounding.ceil_le (by omega)).mpr k⟩
      exact ⟨fun h => ⟨fun _ => z,h.unique picks⟩,fun h => h.2 ▸ picks⟩
@[core_trace] theorem picks_min_mul' (a b n : Nat) :
    Choice.least.Picks (fun n => b ≤ a * n) n ↔ (b ≠ 0 → a ≠ 0) ∧ n = if b = 0 then 0 else 1 + (b - 1) / a := by
  simp only [Nat.mul_comm a,picks_min_mul]

/-- `Q` for every list of `n` numbers, one variable each. -/
def Spread : Nat → (List Nat → Prop) → Prop
  | 0, Q => Q []
  | n+1, Q => ∀ a, Spread n fun as => Q (a :: as)

theorem Spread.at {n : Nat} {Q : List Nat → Prop} (h : Spread n Q) (as : List Nat) (len : as.length = n) : Q as := by
  induction n generalizing Q as with
  | zero => rw [List.length_eq_zero_iff.mp len]; exact h
  | succ n ih =>
    cases as with
    | nil => cases len
    | cons a as => exact ih (h a) as (Nat.succ.inj len)

/-- One solution, for reasons that the specification allows several of. -/
theorem solution_is {us : List Update} {s t : State} (xs : List (String × List Nat))
    (cover : ∀ x ∈ touched us, x ∈ xs) (same : ∀ T k, (T,k) ∉ xs → t T k = s T k)
    (reach : ∀ x ∈ xs, Reaches us s t x) (valid : Valid p t)
    (keeps : first = true ∨ ∀ i ∈ p.invariants, i.rule.Keeps s t) : Solution p first us s t :=
  ⟨(changes_iff xs cover same).mpr reach,valid,keeps⟩

end Spec

open Spec

/-- Every entry fits its storage word. This holds in every state that a storage
represents, see `Package.Stands.stored`. -/
def Package.Stored (P : Package) (s : Spec.State) : Prop :=
  ∀ c, P.layout.Valid c → P.cells s c < modulus

theorem Package.Stands.stored {P : Package} [Hash] {asked : List EVM.Bytes} {a : World.Address}
    {j : World.Execution.State} {s : Spec.State} (wf : P.layout.WellFormed) (h : P.Stands asked a j s)
    (words : ∀ k, k < modulus → j.ledger.state.current a k < modulus) : P.Stored s := by
  intro c valid
  by_cases known : P.layout.Asked asked c
  · rw [← h.read valid known]
    exact words _ (Storage.Layout.slot_lt wf valid)
  · rw [h.fresh valid known]; exact Nat.two_pow_pos 256

/-- One entry fits its word if its keys have the declared widths. -/
theorem Package.Stored.entry {P : Package} {s : Spec.State} (h : P.Stored s) (t : String) (e f : Nat)
    (E : Storage.Entry) (ks : List Nat) (place : Exec.tableAt P ⟨e,[],f⟩ = some t)
    (at_ : P.layout.entries[e]? = some E) : E.Admits ks f → s t ks < modulus := by
  intro ok
  have := h ⟨e,ks,f⟩ ⟨E,at_,ok⟩
  unfold Exec.tableAt at place
  simp only [Option.map_eq_some_iff] at place
  obtain ⟨q,find,rfl⟩ := place
  unfold Package.cells at this
  dsimp only at this
  rw [find] at this
  exact this

/-- What is known before an entry: empty tables, or a valid state within the limits. -/
def Package.Begin (P : Package) (first : Bool) (s : Spec.State) : Prop :=
  if first then s.Blank else P.Stored s ∧ Spec.Valid P.spec s ∧ ∀ l ∈ P.limits, l.Holds s

theorem Package.Begin.blank {P : Package} {s : Spec.State} (h : P.Begin true s) : s.Blank := h
theorem Package.Begin.stored {P : Package} {s : Spec.State} (h : P.Begin false s) : P.Stored s := h.1
theorem Package.Begin.valid {P : Package} {s : Spec.State} (h : P.Begin false s) : Spec.Valid P.spec s := h.2.1
theorem Package.Begin.limits {P : Package} {s : Spec.State} (h : P.Begin false s) : ∀ l ∈ P.limits, l.Holds s := h.2.2

/-- No failure of this method satisfies the row. -/
def Package.Never (P : Package) (first : Bool) (m : Spec.Method) (r : Spec.Revert) : Prop :=
  ∀ s c args, P.Begin first s → c.Real → (m.trace P.spec first s c args).Avoids P.spec fun pt =>
    r.line = pt.line → ¬ r.cause.Holds P.spec first c m args pt

theorem Package.never_intro {P : Package} {first : Bool} {m : Spec.Method} {r : Spec.Revert} (n : Nat)
    (len : (Spec.flat m.inputs).length = n) (line : r.line ≠ 0)
    (all : ∀ s c, P.Begin first s → c.Real → Spread n fun args => accepts m.inputs args = true →
      (c.value ≠ 0 → m.payable = true) →
      (m.body.trace P.spec first c ⟨m.line,[]⟩ {state := s, env := args}
        (fun pt => ending P.spec first m.outputs [pt]) (ending P.spec first m.outputs [] [])).Avoids P.spec
        fun pt => r.line = pt.line → ¬ r.cause.Holds P.spec first c m args pt) : P.Never first m r := by
  intro s c args start real
  have zero : (Trace.fail .empty [(Here.mk 0 []).point {state := s, env := args}]).Avoids P.spec
      fun pt => r.line = pt.line → ¬ r.cause.Holds P.spec first c m args pt :=
    (avoids_fail _ _).mpr fun pt mem e => absurd (by rw [e,List.mem_singleton.mp mem]; rfl) line
  unfold Method.trace
  dsimp only
  split
  · exact zero
  · next ok =>
    have ok := Classical.not_not.mp ok
    split
    · exact zero
    · next free =>
      refine (all s c start real).at args ?_ ok fun v => ?_
      · unfold accepts at ok
        rw [Bool.and_eq_true,beq_iff_eq] at ok
        exact ok.1.symm.trans len
      · cases pay : m.payable with
        | true => rfl
        | false => exact absurd ⟨v,pay⟩ free

/-- The rows without the dropped ones. -/
def keep (skip : List Nat) (rows : List Spec.Revert) : List Spec.Revert :=
  (rows.zipIdx.filter fun x => !skip.contains x.2).map (·.1)

/-- The rows that are left explain every failure of the method. -/
def Package.Refuses (P : Package) (first : Bool) (m : Spec.Method) (rows : List Spec.Revert) : Prop :=
  ∀ s c args why, P.Begin first s → c.Real → (m.flow P.spec first s c args).CanFail P.spec.tables why →
    ∃ r ∈ rows, ∃ points, (m.trace P.spec first s c args).Reaches P.spec why points ∧
      ∃ pt ∈ points, r.Holds P.spec first c m args pt why

theorem Package.refuses {P : Package} {first : Bool} {m : Spec.Method} (skip : List Nat)
    (formed : m.formed P.spec = true) (zero : ∀ t ∈ P.spec.tables, t.value.has 0 = true)
    (never : ∀ i ∈ skip, ∀ r, (m.reverts P.spec)[i]? = some r → P.Never first m r) :
    P.Refuses first m (keep skip (m.reverts P.spec)) := by
  intro s c args why start real fails
  have typed : Typed P.spec.tables s := by
    unfold Begin at start
    split at start
    · exact start.typed zero
    · exact start.2.1.1
  obtain ⟨r,mem,points,reach,pt,at_,holds⟩ := Method.failure_listed real typed formed fails
  obtain ⟨i,lt,e⟩ := List.mem_iff_getElem.mp mem
  have here : (m.reverts P.spec)[i]? = some r := by rw [List.getElem?_eq_getElem lt,e]
  refine ⟨r,?_,points,reach,pt,at_,holds⟩
  refine List.mem_map.mpr ⟨(r,i),List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr here,?_⟩,rfl⟩
  cases k : skip.contains i with
  | false => rfl
  | true =>
    exact absurd holds.cause (never i (List.contains_iff_mem.mp k) r here s c args start real why points reach pt at_ holds.line)

deriving instance DecidableEq for Spec.Revert

/-- The constructor, the methods and `receive`, each with its list of reasons to revert. -/
def Package.entries (P : Package) : List (Bool × Spec.Method) :=
  (true,P.spec.creation) :: (P.spec.methods ++ P.spec.receive.toList).map (false,·)

/-- For the constructor and every method the reasons without `skip` are still
all there are. `skip` holds positions in `Spec.Method.reverts`. -/
structure Package.Reasons (P : Package) (skip : List (List Nat)) : Prop where
  length : skip.length = P.entries.length
  refuses : ∀ x ∈ P.entries.zip skip, P.Refuses x.1.1 x.1.2 (keep x.2 (x.1.2.reverts P.spec))

/-- `rows` are the reasons at the positions `skip`. -/
def Package.rows (P : Package) (skip : List (List Nat)) (rows : List (List Spec.Revert)) : Bool :=
  P.spec.formed && decide (skip.length = P.entries.length) &&
    decide (((P.entries.zip skip).map fun x => x.2.map fun i => (x.1.2.reverts P.spec)[i]?) =
      rows.map (·.map some))

theorem Package.reasons {P : Package} {skip : List (List Nat)} {rows : List (List Spec.Revert)}
    (ok : P.rows skip rows = true)
    (never : ∀ x ∈ P.entries.zip rows, ∀ r ∈ x.2, P.Never x.1.1 x.1.2 r) : P.Reasons skip := by
  simp only [Package.rows,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨formed,len⟩,same⟩ := ok
  simp only [Spec.formed,Bool.and_eq_true,List.all_eq_true] at formed
  obtain ⟨⟨⟨zero,creation⟩,methods⟩,bare⟩ := formed
  refine ⟨len,fun x mem => ?_⟩
  obtain ⟨n,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  have size : rows.length = skip.length := by
    have := congrArg List.length same
    simp only [List.length_map,List.length_zip] at this
    omega
  rw [List.length_zip] at lt
  have entry : P.entries[n] ∈ P.entries := List.getElem_mem _
  rw [List.getElem_zip]
  dsimp only
  refine P.refuses _ ?_ zero fun i mi r here => ?_
  · generalize P.entries[n] = e at entry
    rcases List.mem_cons.mp entry with rfl | m
    · exact creation
    · obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
      rcases List.mem_append.mp mu with mu | mu
      · exact methods u mu
      · exact (bare u mu).1
  · have at_ := congrArg (·[n]?) same
    simp only [List.getElem?_map] at at_
    rw [List.getElem?_eq_getElem (by rw [List.length_zip]; omega),
      List.getElem?_eq_getElem (by omega : n < rows.length),List.getElem_zip] at at_
    simp only [Option.map_some,Option.some.injEq] at at_
    have inside : some r ∈ (rows[n]'(by omega)).map some := by
      rw [← at_]; exact List.mem_map.mpr ⟨i,mi,here⟩
    obtain ⟨r',mr,e⟩ := List.mem_map.mp inside
    cases e
    refine never (P.entries[n],rows[n]'(by omega)) (List.mem_iff_getElem.mpr
      ⟨n,by rw [List.length_zip]; omega,by rw [List.getElem_zip]⟩) r mr

end Hence.Core
