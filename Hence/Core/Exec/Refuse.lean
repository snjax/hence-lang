import Hence.Core.Spec.Stamps
import Hence.Core.Spec.Explained
import Hence.Core.Exec.Build
import Hence.Core.Exec.Commit
import Hence.Core.Exec.Lock

/-! Which of the listed reasons to revert can occur.

`Spec.enter_listed` shows that the list of a specification is complete. It is
made from types alone, so it also names reasons that the invariants or the size
of a storage word exclude. A row may be dropped when no failure of any run
satisfies it, and the rows that are left still explain every failure. -/
namespace Hence.Core
open EVM
namespace Spec

/-! The simplifier evaluates the condition of an `if` and leaves the instance that decides it as it was, with
the state before the evaluation inside. No rule can match this `if` unless the two states are the same
at sight, so what makes the one from the other has to be unfolded there. -/
set_option allowUnsafeReducibility true in
attribute [reducible] Track.bind Frame.bind

variable {p : Core.Spec} {first : Bool} {c : Ctx} {h : Here} {t : Track} {G : State → Prop} {Q : Point → Prop}

/-- Every failure of this run blames only points in `Q`, if calls with an open window leave
the contract in states from `G`. -/
def Trace.Avoids (G : State → Prop) (Q : Point → Prop) (r : Trace) : Prop :=
  ∀ why points, r.ReachesIn G why points → ∀ pt ∈ points, Q pt

@[core_trace] theorem avoids_done (r : Outcome) : (Trace.done r).Avoids G Q ↔ True :=
  iff_true_intro fun _ _ h => nomatch h
@[core_trace] theorem avoids_stuck : Trace.stuck.Avoids G Q ↔ True :=
  iff_true_intro fun _ _ h => nomatch h
@[core_trace] theorem avoids_fail (why : Failure) (pts : List Point) :
    (Trace.fail why pts).Avoids G Q ↔ ∀ pt ∈ pts, Q pt :=
  ⟨fun a => a _ _ .now,fun a _ _ h => by cases h; exact a⟩
@[core_trace] theorem avoids_ite (q : Prop) [Decidable q] (a b : Trace) :
    (if q then a else b).Avoids G Q ↔ (q → a.Avoids G Q) ∧ (¬ q → b.Avoids G Q) := by
  split <;> simp_all

def ended (vs : List Nat) (t : Track) : Commit → Trace
  | .ok u => .done ⟨u,vs,t.logs⟩
  | .fail => .fail .empty t.blame
  | .stuck => .stuck

/-- `q` holds if the changes cannot be booked. -/
def Commit.Fails (k : Commit) (q : Prop) : Prop := k = .fail → q
/-- `q` holds if the changes can be booked. -/
def Commit.Runs (k : Commit) (q : Prop) : Prop := (∃ u, k = .ok u) → q
@[core_trace] theorem fails_true (k : Commit) : k.Fails True ↔ True := iff_true_intro fun _ => trivial
@[core_trace] theorem runs_true (k : Commit) : k.Runs True ↔ True := iff_true_intro fun _ => trivial
/-- Whether the changes can be booked is not used. -/
theorem fails_intro {k : Commit} {q : Prop} (h : q) : k.Fails q := fun _ => h
theorem runs_intro {k : Commit} {q : Prop} (h : q) : k.Runs q := fun _ => h

@[core_trace] theorem avoids_ended {vs : List Nat} {k : Commit} :
    (ended vs t k).Avoids G Q ↔ k.Fails (∀ pt ∈ t.blame, Q pt) := by
  cases k with
  | ok => exact ⟨fun _ => nofun,fun _ => (avoids_done _).mpr trivial⟩
  | fail => exact ⟨fun a _ => (avoids_fail _ _).mp a,fun a => (avoids_fail _ _).mpr (a rfl)⟩
  | stuck => exact ⟨fun _ => nofun,fun _ => avoids_stuck.mpr trivial⟩

/-- `q` holds unless the changes cannot be booked. -/
def Commit.Stands (k : Commit) (q : Prop) : Prop := k ≠ .fail → q
@[core_trace] theorem stands_true (k : Commit) : k.Stands True ↔ True := iff_true_intro fun _ => trivial

/-- Then every debit is covered. -/
theorem stands_intro {s : State} {us : List Update} {q : Prop}
    (h : (us.any (fun u => clash (deltas us u.table u.keys)) = false →
      ∀ u ∈ us, debits (deltas us u.table u.keys) ≤ s u.table u.keys) → q) : (commit p first s us).Stands q := by
  refine fun stands => h fun plain u mem => ?_
  unfold commit at stands
  split at stands
  · next none_ => rw [none_.1] at mem; cases mem
  · rw [ite_eq_right (by simp [plain])] at stands
    split at stands
    · exact absurd rfl stands
    · next covered => simpa [funded] using List.all_eq_true.mp (Classical.not_not.mp covered) u mem

/-- What a run after a named value avoids is asked behind the name, so one pass over the run decides it for
all its failures. -/
@[core_trace] theorem avoids_named {v : Nat} {k : Nat → Trace} :
    (named v k).Avoids G Q ↔ named v fun x => (k x).Avoids G Q := Iff.rfl
@[core_trace] theorem named_true (v : Nat) : (named v fun _ => True) ↔ True := Iff.rfl

/-- A named value is an unknown with an equation. -/
theorem named_intro {v : Nat} {k : Nat → Prop} (a : ∀ x, x = v → k x) : named v k := a v rfl

/-- `x = v`, which the simplifier does not use to put `v` in the place of `x`. -/
def Means (x v : Nat) : Prop := x = v

theorem avoids_means {v : Nat} {k : Nat → Trace} : (named v k).Avoids G Q ↔ ∀ x, Means x v → (k x).Avoids G Q :=
  ⟨fun a _ e => e ▸ a,fun a => a v rfl⟩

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
        (.fail (why.eval p t.toFrame c []) [h.point t.toFrame]) (next t) := by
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
/-- The debits are blamed first, so nothing about the results is known there. -/
@[core_trace] theorem avoids_ending {outs : List Slot} {at' : List Point} {vs : List Nat} :
    (ending p first outs at' vs t).Avoids G Q ↔
      (ended vs t (commit p first t.state t.updates)).Avoids G Q ∧
        (¬ accepts outs vs = true → (commit p first t.state t.updates).Stands (∀ pt ∈ at', Q pt)) := by
  unfold ending
  by_cases k : accepts outs vs = true
  · rw [ite_eq_right (by simp [k])]
    refine Iff.trans ?_ (and_iff_left fun no => absurd k no).symm
    cases commit p first t.state t.updates <;> rfl
  · rw [ite_eq_left k]
    cases commit p first t.state t.updates with
    | fail => exact ⟨fun a => ⟨a,fun _ no => absurd rfl no⟩,fun a => a.1⟩
    | ok u =>
      exact ⟨fun a => ⟨(avoids_done _).mpr trivial,fun _ _ => (avoids_fail _ _).mp a⟩,
        fun a => (avoids_fail _ _).mpr (a.2 k nofun)⟩
    | stuck =>
      exact ⟨fun a => ⟨avoids_stuck.mpr trivial,fun _ _ => (avoids_fail _ _).mp a⟩,
        fun a => (avoids_fail _ _).mpr (a.2 k nofun)⟩

/-- A choice goes on with every value that it can pick, and fails where there is none. -/
@[core_trace] theorem avoids_choose (k : Choice) (test : Expr) :
    ((Step.choose k test).trace p first c h t next).Avoids G Q ↔
      (∀ n, k.Picks (fun n => test.eval t.state c (t.env ++ [n]) = some 1) n → (next (t.bind [n])).Avoids G Q) ∧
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

/-! The simplifier visits the arguments of a function before it applies a rule to it. What follows a
statement is a function of the state, so it would write out the whole rest of the method for a state that it
does not know, once for every statement. The rule below goes along the run from its beginning instead: only
what decides about the next step is simplified first. -/

open Lean Meta in
/-- Goes one step along the run of `(…).Avoids G Q`. -/
simproc_decl avoids_first (Trace.Avoids _ _ _) := fun e => do
  let #[G,Q,r] := e.getAppArgs | return .continue
  let r := (← instantiateMVars r).headBeta
  let args := r.getAppArgs
  let goal := mkApp2 (e.getAppFn) G Q
  -- `r = r'` for the run gives the same for the statement
  let visit (q : Simp.Result) : SimpM Simp.Step := return .visit (← Simp.mkCongrArg goal q)
  let rule (q : Simp.Result) : SimpM Simp.Step := do
    match ← Simp.rewritePost false q.expr with
    | .visit r' | .done r' | .continue (some r') => visit (← q.mkEqTrans r')
    | .continue none =>
      -- a choice or a test that stays has a rule about the whole statement
      let s ← Simp.mkCongrArg goal q
      match ← Simp.rewritePost false s.expr with
      | .visit r' | .done r' | .continue (some r') => return .visit (← s.mkEqTrans r')
      | .continue none => return .continue
  let some head := r.getAppFn.constName? | return .continue
  if head == ``ite then
    let c ← Simp.simp args[1]!
    if c.expr.isTrue then visit {expr := args[3]!, proof? := some (← mkAppOptM ``ite_cond_eq_true #[none,none,args[2]!,args[3]!,args[4]!,← c.getProof])}
    else if c.expr.isFalse then visit {expr := args[4]!, proof? := some (← mkAppOptM ``ite_cond_eq_false #[none,none,args[2]!,args[3]!,args[4]!,← c.getProof])}
    else rule {expr := r}
  else
    let i := if head == ``Step.trace then 4 else if head == ``Body.trace then 5 else if head == ``given then 2
      else if head == ``pick || head == ``namedAll || head == ``named then 1 else if head == ``ending then 4 else args.size
    let some x := args[i]? | return ← rule {expr := r}
    -- the statements may still hide behind the name of the method
    let place := if head == ``Step.trace then some 6 else if head == ``Body.trace then some 3 else none
    let args ← match place with
      | some j => pure (args.set! j (← withDefault <| whnf args[j]!))
      | none => pure args
    let mut q ← Simp.mkCongrArg (mkAppN r.getAppFn args[:i]) (← Simp.simp x)
    for a in args[i+1:] do q ← Simp.mkCongrFun q a
    if head == ``named then
      let #[_,v,k] := q.expr.getAppArgs | return .continue
      if brief v then visit (← q.mkEqTrans {expr := (mkApp k v).headBeta, proof? := some (← mkAppM ``named_eq #[v,k])})
      else
        let s ← Simp.mkCongrArg goal q
        let all := mkAppN (mkConst ``avoids_means) #[G,Q,v,k]
        let some (_,to) := (← instantiateMVars (← inferType all)).iff? | return .continue
        return .visit (← s.mkEqTrans {expr := to, proof? := some (← mkPropExt all)})
    else rule q

/-! The value of a choice with a linear constraint. Any other optimum is left to arithmetic. -/

@[core_trace low] theorem picks_greatest (q : Nat → Prop) (n : Nat) : Choice.greatest.Picks q n ↔ Math.IsMax q n := Iff.rfl
@[core_trace low] theorem picks_least (q : Nat → Prop) (n : Nat) : Choice.least.Picks q n ↔ Math.IsMin q n := Iff.rfl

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

open Lean Meta in
/-- Gives every number its variable before anything visits the statement about the list. -/
simproc_decl spread_first (Spread _ _) := fun e => do
  let #[n,Q] := e.getAppArgs | return .continue
  let r ← Simp.simp n
  let some k := r.expr.nat? <|> r.expr.rawNatLit? | return .continue
  let rec go (k : Nat) (vs : Array Lean.Expr) : MetaM Lean.Expr := match k with
    | 0 => do mkForallFVars vs (Q.beta #[← mkListLit (mkConst ``Nat) vs.toList])
    | k+1 => withLocalDeclD `a (mkConst ``Nat) fun v => go k (vs.push v)
  let to ← go k #[]
  let all ← mkExpectedTypeHint (← mkEqRefl to) (← mkEq (mkApp2 (mkConst ``Spread) (mkNatLit k) Q) to)
  let first ← Simp.mkCongrFun (← Simp.mkCongrArg (mkConst ``Spread) r) Q
  return .visit (← first.mkEqTrans {expr := to, proof? := some all})

theorem Spread.at {n : Nat} {Q : List Nat → Prop} (h : Spread n Q) (as : List Nat) (len : as.length = n) : Q as := by
  induction n generalizing Q as with
  | zero => rw [List.length_eq_zero_iff.mp len]; exact h
  | succ n ih =>
    cases as with
    | nil => cases len
    | cons a as => exact ih (h a) as (Nat.succ.inj len)

theorem Spread.all {n : Nat} {Q : List Nat → Prop} (h : ∀ as, Q as) : Spread n Q := by
  induction n generalizing Q with
  | zero => exact h []
  | succ n ih => exact fun a => ih fun as => h (a :: as)

/-! ### Calls

After any answer that the declaration allows the run goes on. Every other answer
is a failure of this statement. -/

theorem avoids_call {q : Request} {w : Option Window} {k : State → Reply → Trace} :
    (Trace.call q w k).Avoids G Q ↔ ∀ s r, (w ≠ none → G s) → (k s r).Avoids G Q :=
  ⟨fun a s r good _ _ h => a _ _ (.later s r good h),fun a _ _ h => by
    cases h with | later s r good rest => exact a s r good _ _ rest⟩

/-- `why` is what the method says if the call fails, also with the bytes of the other contract. -/
def answered (why : List UInt8 → Failure) (outs : List Slot) (pt : Point) (next : List Nat → Trace) : Reply → Trace
  | .returned rs => if accepts outs rs then next rs else .fail (why []) [{pt with reply := some (.returned rs)}]
  | .failed said => .fail (why said) [{pt with reply := some (.failed said)}]

/-- A call during which every method is closed. -/
def asked (why : List UInt8 → Failure) (q : Request) (outs : List Slot) (pt : Point) (next : List Nat → Trace) : Trace :=
  .call q none fun _ => answered why outs pt next

/-- A call that leaves the methods `ms` open. The changes so far are committed before. -/
def paused (why : List UInt8 → Failure) (k : Commit) (blame : List Point) (ms : List String) (q : Request) (outs : List Slot) (pt : Point)
    (next : State → List Nat → Trace) : Trace :=
  match k with
  | .ok u => .call q (some ⟨u,ms⟩) fun s => answered why outs pt (next s)
  | .fail => .fail .empty blame
  | .stuck => .stuck

def paid (why : List UInt8 → Failure) (q : Request) (pt : Point) (next : Trace) : Trace :=
  .call q none fun _ r => match r with
    | .returned _ => next
    | .failed said => .fail (why said) [{pt with reply := some (.failed said)}]

/-- A payment that leaves the methods `ms` open. -/
def parted (why : List UInt8 → Failure) (k : Commit) (blame : List Point) (ms : List String) (q : Request) (pt : Point)
    (next : State → Trace) : Trace :=
  match k with
  | .ok u => .call q (some ⟨u,ms⟩) fun s r => match r with
    | .returned _ => next s
    | .failed said => .fail (why said) [{pt with reply := some (.failed said)}]
  | .fail => .fail .empty blame
  | .stuck => .stuck

def born (why : List UInt8 → Failure) (q : Request) (pt : Point) (next : Nat → Trace) : Trace :=
  .call q none fun _ r => match r with
    | .returned [a] => if a ≠ 0 ∧ a < 2^160 then next a else .fail (why r.said) [{pt with reply := some r}]
    | _ => .fail (why r.said) [{pt with reply := some r}]

/-- An answer blames the call or fits the declaration. -/
theorem avoids_answered {why : List UInt8 → Failure} {outs : List Slot} {pt : Point} {next : List Nat → Trace} :
    (∀ r, (answered why outs pt next r).Avoids G Q) ↔ (∀ said, Q {pt with reply := some (.failed said)}) ∧
      (∀ rs, ¬ accepts outs rs = true → Q {pt with reply := some (.returned rs)}) ∧
      Spread (flat outs).length fun rs => accepts outs rs = true → (next rs).Avoids G Q := by
  constructor
  · intro a
    refine ⟨fun said => (avoids_fail _ _).mp (a (.failed said)) _ List.mem_cons_self,fun rs bad => ?_,?_⟩
    · have := a (.returned rs)
      unfold answered at this; dsimp only at this
      rw [ite_eq_right bad] at this
      exact (avoids_fail _ _).mp this _ List.mem_cons_self
    · refine Spread.all fun rs ok => ?_
      have := a (.returned rs)
      unfold answered at this; dsimp only at this
      rw [ite_eq_left ok] at this
      exact this
  · rintro ⟨failed,bad,good⟩ r
    unfold answered
    cases r with
    | failed said => exact (avoids_fail _ _).mpr fun pt mem => List.mem_singleton.mp mem ▸ failed said
    | returned rs =>
      dsimp only
      split
      · next ok =>
        have ok' := ok
        unfold accepts at ok'
        rw [Bool.and_eq_true,beq_iff_eq] at ok'
        exact good.at rs ok'.1.symm ok
      · next no => exact (avoids_fail _ _).mpr fun pt mem => List.mem_singleton.mp mem ▸ bad rs no

@[core_trace] theorem avoids_asked {why : List UInt8 → Failure} {q : Request} {outs : List Slot} {pt : Point} {next : List Nat → Trace} :
    (asked why q outs pt next).Avoids G Q ↔ (∀ said, Q {pt with reply := some (.failed said)}) ∧
      (∀ rs, ¬ accepts outs rs = true → Q {pt with reply := some (.returned rs)}) ∧
      Spread (flat outs).length fun rs => accepts outs rs = true → (next rs).Avoids G Q :=
  avoids_call.trans <| ⟨fun a => avoids_answered.mp fun r => a State.empty r nofun,fun a _ r _ => avoids_answered.mpr a r⟩

/-- The run goes on in any state that the open methods can leave. -/
def Trace.Later (G : State → Prop) (q : State → Prop) : Prop := ∀ s, G s → q s
@[core_trace] theorem later_true (G : State → Prop) : (Trace.Later G fun _ => True) ↔ True :=
  iff_true_intro fun _ _ => trivial

@[core_trace] theorem avoids_paused {why : List UInt8 → Failure} {k : Commit} {blame : List Point} {ms : List String} {q : Request} {outs : List Slot}
    {pt : Point} {next : State → List Nat → Trace} : (paused why k blame ms q outs pt next).Avoids G Q ↔
      k.Fails (∀ pt ∈ blame, Q pt) ∧ k.Runs (Trace.Later G fun s => (∀ said, Q {pt with reply := some (.failed said)}) ∧
        (∀ rs, ¬ accepts outs rs = true → Q {pt with reply := some (.returned rs)}) ∧
        Spread (flat outs).length fun rs => accepts outs rs = true → (next s rs).Avoids G Q) := by
  cases k with
  | ok u =>
    exact ⟨fun a => ⟨nofun,fun _ s here => avoids_answered.mp fun r => avoids_call.mp a s r fun _ => here⟩,
      fun a => avoids_call.mpr fun s r here => avoids_answered.mpr (a.2 ⟨u,rfl⟩ s (here nofun)) r⟩
  | fail => exact ⟨fun a => ⟨fun _ => (avoids_fail _ _).mp a,nofun⟩,fun a => (avoids_fail _ _).mpr (a.1 rfl)⟩
  | stuck => exact ⟨fun _ => ⟨nofun,nofun⟩,fun _ => avoids_stuck.mpr trivial⟩

@[core_trace] theorem avoids_paid {why : List UInt8 → Failure} {q : Request} {pt : Point} {next : Trace} :
    (paid why q pt next).Avoids G Q ↔ (∀ said, Q {pt with reply := some (.failed said)}) ∧ next.Avoids G Q := by
  refine avoids_call.trans ⟨fun a => ⟨fun said => (avoids_fail _ _).mp (a State.empty (.failed said) nofun) _ List.mem_cons_self,
    a State.empty (.returned []) nofun⟩,fun a _ r _ => ?_⟩
  cases r with
  | failed said => exact (avoids_fail _ _).mpr fun pt mem => List.mem_singleton.mp mem ▸ a.1 said
  | returned _ => exact a.2

@[core_trace] theorem avoids_parted {why : List UInt8 → Failure} {k : Commit} {blame : List Point} {ms : List String} {q : Request}
    {pt : Point} {next : State → Trace} : (parted why k blame ms q pt next).Avoids G Q ↔
      k.Fails (∀ pt ∈ blame, Q pt) ∧
        k.Runs (Trace.Later G fun s => (∀ said, Q {pt with reply := some (.failed said)}) ∧ (next s).Avoids G Q) := by
  cases k with
  | ok u =>
    refine ⟨fun a => ⟨nofun,fun _ s here => ?_⟩,fun a => avoids_call.mpr fun s r here => ?_⟩
    · exact ⟨fun said => (avoids_fail _ _).mp (avoids_call.mp a s (.failed said) fun _ => here) _ List.mem_cons_self,
        avoids_call.mp a s (.returned []) fun _ => here⟩
    · have := a.2 ⟨u,rfl⟩ s (here nofun)
      cases r with
      | failed said => exact (avoids_fail _ _).mpr fun pt mem => List.mem_singleton.mp mem ▸ this.1 said
      | returned _ => exact this.2
  | fail => exact ⟨fun a => ⟨fun _ => (avoids_fail _ _).mp a,nofun⟩,fun a => (avoids_fail _ _).mpr (a.1 rfl)⟩
  | stuck => exact ⟨fun _ => ⟨nofun,nofun⟩,fun _ => avoids_stuck.mpr trivial⟩

@[core_trace] theorem avoids_born {why : List UInt8 → Failure} {q : Request} {pt : Point} {next : Nat → Trace} :
    (born why q pt next).Avoids G Q ↔ (∀ r, (∀ a, a ≠ 0 ∧ a < 2^160 → r ≠ .returned [a]) → Q {pt with reply := some r}) ∧
      ∀ a, a ≠ 0 ∧ a < 2^160 → (next a).Avoids G Q := by
  refine avoids_call.trans ⟨fun h => ⟨fun r bad => ?_,fun a ok => ?_⟩,fun h _ r _ => ?_⟩
  · have := h State.empty r nofun
    split at this
    · next a =>
      rw [ite_eq_right fun ok => bad a ok rfl] at this
      exact (avoids_fail _ _).mp this _ List.mem_cons_self
    · exact (avoids_fail _ _).mp this _ List.mem_cons_self
  · have := h State.empty (.returned [a]) nofun
    dsimp only at this
    rwa [ite_eq_left ok] at this
  · split
    · next a =>
      split
      · next ok => exact h.2 a ok
      · next no =>
        exact (avoids_fail _ _).mpr fun pt mem => List.mem_singleton.mp mem ▸ h.1 _ fun b ok e => by cases e; exact no ok
    · next other =>
      exact (avoids_fail _ _).mpr fun pt mem => List.mem_singleton.mp mem ▸ h.1 _ fun b _ e => other b e

@[core_trace] theorem trace_call (target : Expr) (sig : Signature) (es : List Expr) (value : Expr) (trust : Trust)
    (during : List String) (why : Reason) : (Step.call target sig es value trust during why).trace p first c h t next =
      given (t.toFrame.eval c target) (.fail .empty [h.point t.toFrame]) fun a =>
        given (t.toFrame.evalAll c es) (.fail .empty [h.point t.toFrame]) fun vs =>
          given (t.toFrame.eval c value) (.fail .empty [h.point t.toFrame]) fun v =>
            if accepts sig.inputs vs ∧ v < 2^256 then
              if during = [] then asked (why.eval p t.toFrame c) (.call a v sig vs trust) sig.outputs (h.point t.toFrame) fun rs => next (t.bind rs)
              else paused (why.eval p t.toFrame c) (commit p first t.state t.updates) t.blame during (.call a v sig vs trust) sig.outputs
                (h.point t.toFrame) fun s rs => next (({t with state := s, updates := [], writes := []} : Track).bind rs)
            else .fail .empty [h.point t.toFrame] := by
  unfold Step.trace; dsimp only
  cases t.toFrame.eval c target <;> cases t.toFrame.evalAll c es <;> cases t.toFrame.eval c value <;> try rfl
  next a vs v =>
  dsimp only [given]
  by_cases ok : accepts sig.inputs vs = true ∧ v < 2^256
  · rw [ite_eq_right (not_not_intro ok),ite_eq_left ok]
    by_cases none_ : during = []
    · rw [ite_eq_left none_,ite_eq_left none_]
      unfold asked; congr 1
    · rw [ite_eq_right none_,ite_eq_right none_]
      unfold paused
      cases commit p first t.state t.updates <;> rfl
  · rw [ite_eq_left ok,ite_eq_right ok]

@[core_trace] theorem trace_send (target value : Expr) (gas : Option Nat) (during : List String) (why : Reason) :
    (Step.send target value gas during why).trace p first c h t next =
    given (t.toFrame.eval c target) (.fail .empty [h.point t.toFrame]) fun a =>
      given (t.toFrame.eval c value) (.fail .empty [h.point t.toFrame]) fun v =>
        if 2^256 ≤ v then .fail .empty [h.point t.toFrame] else
          if during = [] then paid (why.eval p t.toFrame c) (.send a v gas) (h.point t.toFrame) (next t)
          else parted (why.eval p t.toFrame c) (commit p first t.state t.updates) t.blame during (.send a v gas)
            (h.point t.toFrame) fun s => next {t with state := s, updates := [], writes := []} := by
  unfold Step.trace; dsimp only
  cases t.toFrame.eval c target <;> cases t.toFrame.eval c value <;> rfl

@[core_trace] theorem trace_create (name : String) (inputs : List Slot) (es : List Expr) (value : Expr) (why : Reason) :
    (Step.create name inputs es value why).trace p first c h t next =
      given (t.toFrame.evalAll c es) (.fail .empty [h.point t.toFrame]) fun vs =>
        given (t.toFrame.eval c value) (.fail .empty [h.point t.toFrame]) fun v =>
          if accepts inputs vs ∧ v < 2^256 then
            born (why.eval p t.toFrame c) (.create name inputs vs v) (h.point t.toFrame) fun a => next (t.bind [a])
          else .fail .empty [h.point t.toFrame] := by
  unfold Step.trace; dsimp only
  cases t.toFrame.evalAll c es <;> cases t.toFrame.eval c value <;> try rfl
  next vs v =>
  dsimp only [given]
  by_cases ok : accepts inputs vs = true ∧ v < 2^256
  · rw [ite_eq_right (not_not_intro ok),ite_eq_left ok]; rfl
  · rw [ite_eq_left ok,ite_eq_right ok]

/-- One solution, for reasons that the specification allows several of. -/
theorem solution_is {us : List Update} {s t : State} (xs : List (String × List Nat))
    (cover : ∀ x ∈ touched us, x ∈ xs) (same : ∀ T k, (T,k) ∉ xs → t T k = s T k)
    (reach : ∀ x ∈ xs, Reaches us s t x) (valid : Valid p t)
    (keeps : first = true ∨ ∀ i ∈ p.invariants, i.rule.Keeps s t) : Solution p first us s t :=
  ⟨(changes_iff xs cover same).mpr reach,valid,keeps⟩

end Spec

open Spec

/-- Every entry fits its storage word or its bytes in the code. This holds in every state that a storage
and a code represent, see `Package.Stands.stored`. -/
def Package.Stored (P : Package) (s : Spec.State) : Prop :=
  (∀ c, P.layout.Valid c → P.cells s c < modulus) ∧ ∀ h ∈ P.holes, h.part.of (s h.field h.keys) < 256^h.bytes

theorem Package.Fixed.small {P : Package} {code : EVM.Bytes} {s : Spec.State} (fixed : P.Fixed code s) :
    ∀ h ∈ P.holes, h.part.of (s h.field h.keys) < 256^h.bytes := fun h m => fixed h m ▸ read_lt _ _

theorem Package.Stands.stored {P : Package} [Hash] {asked : List EVM.Bytes} {a : World.Address}
    {j : World.Execution.State} {s : Spec.State} {left : Nat → Nat} (wf : P.layout.WellFormed) (h : P.Stands asked a j s left)
    (words : ∀ k, k < modulus → j.ledger.state.current a k < modulus) {code : EVM.Bytes} (fixed : P.Fixed code s) : P.Stored s := by
  refine ⟨fun c valid => ?_,fixed.small⟩
  by_cases known : P.layout.Asked asked c
  · rw [← h.read valid known]
    exact words _ (Storage.Layout.slot_lt wf valid)
  · rw [h.fresh valid known]; exact Nat.two_pow_pos 256

/-- If this piece fits a word, so does the original value. A spill keeps the
entire value from the escape threshold onwards, including the threshold. -/
def Piece.boundsWord (part : Piece) : Bool := part == .whole || part == .spill

/-- One entry fits its word if its keys have the declared widths. -/
theorem Package.Stored.entry {P : Package} {s : Spec.State} (h : P.Stored s) (x : String × Place) (i : Nat)
    (E : Storage.Entry) (ks : List Nat) (place : (P.among x.2.entry x.2.field)[i]? = some x) (whole : x.2.part.boundsWord = true)
    (at_ : P.layout.entries[x.2.entry]? = some E) : E.Admits ks x.2.field → s x.1 ks < modulus := by
  intro ok
  have := h.1 ⟨x.2.entry,ks,x.2.field⟩ ⟨E,at_,ok⟩
  have hpart := P.hold_part (w := Exec.spread s) (c := ⟨x.2.entry,ks,x.2.field⟩) (List.mem_of_getElem? place)
  rw [← hold_spread] at this
  have small := Nat.lt_of_le_of_lt hpart this
  dsimp only at small
  unfold Exec.spread at small
  rw [Nat.shiftLeft_eq] at small
  have fits := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) small
  simp only [Piece.boundsWord,Bool.or_eq_true,beq_iff_eq] at whole
  rcases whole with full | spill
  · rw [full] at fits; exact fits
  · rw [spill] at fits
    change (if s x.1 ks < Piece.escape then 0 else s x.1 ks) < modulus at fits
    split at fits
    · next short => exact Nat.lt_trans short (by decide)
    · exact fits

/-- These numbers are keys of a table whose keys have these bounds. -/
def Spec.Inside : List Nat → List (Option Nat) → Prop
  | [], [] => True
  | k :: ks, b :: bs => k < b.getD modulus ∧ Inside ks bs
  | _, _ => False

theorem Spec.Inside.keys : ∀ {ks : List Nat} {ts : List Spec.Ty}, Inside ks (ts.map (·.bound)) →
    ks.length = ts.length ∧ ∀ x ∈ ks.zip ts, x.1 < x.2.bound.getD modulus
  | [], [], _ => ⟨rfl,by simp⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim
  | k :: ks, t :: ts, h => by
    have ⟨len,small⟩ := Inside.keys h.2
    refine ⟨congrArg (·+1) len,?_⟩
    rw [List.zip_cons_cons,List.forall_mem_cons]
    exact ⟨h.1,small⟩

/-- An entry that stands in the code fits a word. -/
theorem Package.Stored.grave {P : Package} {s : Spec.State} (h : P.Stored s) (t : Spec.Table) (bs : List (Option Nat)) (ks : List Nat)
    (ok : (P.oneInCode t && P.holes.all fun h => decide (h.bytes ≤ 32)) = true) (is : t.keys.map (·.bound) = bs) :
    Spec.Inside ks bs → s t.name ks < modulus := by
  intro inside
  subst is
  simp only [Package.oneInCode,Bool.and_eq_true,List.all_eq_true (l := P.holes),decide_eq_true_eq] at ok
  have ⟨len,small⟩ := inside.keys
  obtain ⟨g,m,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok.1.2 ks (Spec.keyLists_mem len small))
  simp only [Bool.and_eq_true,beq_iff_eq] at e
  have := h.2 g m
  rw [e.1.1,e.1.2,e.2] at this
  exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (ok.2 g m) : 256^g.bytes ≤ 256^32)

/-- What is known before an entry: empty tables, or a valid state. It is within the limits if the method runs
only while the contract rests. Nothing is said about the limits if a call can leave the method open. -/
def Package.Begin (P : Package) (first : Bool) (m : Spec.Method) (s : Spec.State) : Prop :=
  if first then s.Blank else
    P.Stored s ∧ Spec.Valid P.spec s ∧ ((Exec.Way.method m).doors P = [0] → ∀ l ∈ P.limits, l.Holds s)

section
variable {P : Package} {m : Spec.Method} {s : Spec.State}
theorem Package.Begin.blank (h : P.Begin true m s) : s.Blank := h
theorem Package.Begin.stored (h : P.Begin false m s) : P.Stored s := h.1
theorem Package.Begin.valid (h : P.Begin false m s) : Spec.Valid P.spec s := h.2.1
theorem Package.Begin.limits (h : P.Begin false m s) (rests : (Exec.Way.method m).doors P = [0]) :
    ∀ l ∈ P.limits, l.Holds s := h.2.2 rests
end

/-- What is known about the state when a call returns that left methods open. A
constructor makes no calls. -/
def Package.Between (P : Package) (first : Bool) (s : Spec.State) : Prop :=
  Typed P.spec.tables s ∧ (first = false → P.Stored s ∧ Spec.Valid P.spec s)

theorem Package.Between.stored {P : Package} {s : Spec.State} (h : P.Between false s) : P.Stored s := (h.2 rfl).1
theorem Package.Between.valid {P : Package} {s : Spec.State} (h : P.Between false s) : Spec.Valid P.spec s := (h.2 rfl).2

/-- No failure of this method at a block time that the package is certified for satisfies the row. -/
def Package.Never (P : Package) (first : Bool) (m : Spec.Method) (r : Spec.Revert) : Prop :=
  ∀ s c args, P.Begin first m s → c.Real → P.Ticks c.time → (m.trace P.spec first s c args).Avoids (P.Between first) fun pt =>
    r.line = pt.line → ¬ r.cause.Holds P.spec first c m args pt

/-- The same if no field that remembers a moment is later than the block when the call begins. Nothing is said about
the state that other contracts leave behind while methods are open. -/
def Package.NeverOnTime (P : Package) (first : Bool) (m : Spec.Method) (r : Spec.Revert) : Prop :=
  ∀ s c args, P.Begin first m s → c.Real → P.Ticks c.time → Spec.Past P.spec.stamps c.time s →
    (m.trace P.spec first s c args).Avoids (P.Between first) fun pt => r.line = pt.line → ¬ r.cause.Holds P.spec first c m args pt

private theorem Package.avoids {P : Package} {first : Bool} {m : Spec.Method} {r : Spec.Revert} {n : Nat}
    (len : (Spec.flat m.inputs).length = n) (line : r.line ≠ 0) {s : Spec.State} {c : Spec.Ctx}
    (all : Spread n fun args => accepts m.inputs args = true → (c.value ≠ 0 → m.payable = true) →
      (m.body.trace P.spec first c ⟨m.line,[]⟩ {state := s, env := args}
        (fun pt => ending P.spec first m.outputs [pt]) (ending P.spec first m.outputs [] [])).Avoids (P.Between first)
        fun pt => r.line = pt.line → ¬ r.cause.Holds P.spec first c m args pt) (args : List Nat) :
    (m.trace P.spec first s c args).Avoids (P.Between first) fun pt =>
      r.line = pt.line → ¬ r.cause.Holds P.spec first c m args pt := by
  have zero : (Trace.fail .empty [(Here.mk 0 []).point {state := s, env := args}]).Avoids (P.Between first)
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
      refine all.at args ?_ ok fun v => ?_
      · unfold accepts at ok
        rw [Bool.and_eq_true,beq_iff_eq] at ok
        exact ok.1.symm.trans len
      · cases pay : m.payable with
        | true => rfl
        | false => exact absurd ⟨v,pay⟩ free

/-- What `Q` has to say about the failures of one run, whose arguments it gets as a list. -/
def Package.Blames (P : Package) (first : Bool) (m : Spec.Method) (n : Nat) (Q : List Nat → Spec.Point → Prop)
    (s : Spec.State) (c : Spec.Ctx) : Prop :=
  Spread n fun args => accepts m.inputs args = true → (c.value ≠ 0 → m.payable = true) →
    (m.body.trace P.spec first c ⟨m.line,[]⟩ {state := s, env := args}
      (fun pt => ending P.spec first m.outputs [pt]) (ending P.spec first m.outputs [] [])).Avoids (P.Between first) (Q args)

/-- The cases of a method, written out once for all reasons. -/
def Package.Cases (P : Package) (first : Bool) (m : Spec.Method) (n : Nat)
    (X : (List Nat → Spec.Point → Prop) → Spec.State → Spec.Ctx → Prop) : Prop := ∀ Q s c, X Q s c → P.Blames first m n Q s c

section
variable {P : Package} {first : Bool} {m : Spec.Method} {n : Nat}
  {X : (List Nat → Spec.Point → Prop) → Spec.State → Spec.Ctx → Prop}

theorem Package.never_intro {r : Spec.Revert} (n : Nat) (len : (Spec.flat m.inputs).length = n) (line : r.line ≠ 0)
    (all : ∀ s c, P.Begin first m s → c.Real → P.Ticks c.time →
      P.Blames first m n (fun args pt => r.line = pt.line → ¬ r.cause.Holds P.spec first c m args pt) s c) : P.Never first m r :=
  fun s c args start real ticks => avoids len line (all s c start real ticks) args

theorem Package.onTime_intro {r : Spec.Revert} (n : Nat) (len : (Spec.flat m.inputs).length = n) (line : r.line ≠ 0)
    (all : ∀ s c, P.Begin first m s → c.Real → P.Ticks c.time → Spec.Past P.spec.stamps c.time s →
      P.Blames first m n (fun args pt => r.line = pt.line → ¬ r.cause.Holds P.spec first c m args pt) s c) :
    P.NeverOnTime first m r :=
  fun s c args start real ticks past => avoids len line (all s c start real ticks past) args

theorem Package.Cases.never (cases : P.Cases first m n X) {r : Spec.Revert} (len : (Spec.flat m.inputs).length = n) (line : r.line ≠ 0)
    (all : ∀ s c, P.Begin first m s → c.Real → P.Ticks c.time →
      X (fun args pt => r.line = pt.line → ¬ r.cause.Holds P.spec first c m args pt) s c) : P.Never first m r :=
  never_intro n len line fun s c start real ticks => cases _ s c (all s c start real ticks)

theorem Package.Cases.onTime (cases : P.Cases first m n X) {r : Spec.Revert} (len : (Spec.flat m.inputs).length = n) (line : r.line ≠ 0)
    (all : ∀ s c, P.Begin first m s → c.Real → P.Ticks c.time → Spec.Past P.spec.stamps c.time s →
      X (fun args pt => r.line = pt.line → ¬ r.cause.Holds P.spec first c m args pt) s c) : P.NeverOnTime first m r :=
  onTime_intro n len line fun s c start real ticks past => cases _ s c (all s c start real ticks past)
end

/-- A proof may exclude such a cause. The others come from outside the contract: from the call or from
another contract. -/
def Spec.Cause.inner : Spec.Cause → Bool
  | .arguments _ | .ether | .static | .reentry _ | .call .. | .send .. | .create _ => false
  | _ => true

/-- The rows without the dropped ones. -/
def keep (skip : List Nat) (rows : List Spec.Revert) : List Spec.Revert :=
  (rows.zipIdx.filter fun x => !skip.contains x.2).map (·.1)

/-- The rows that are left explain every failure of the method, whatever other contracts
answer and whichever open methods they enter meanwhile. Like the guarantee this speaks only of block
times that the package is certified for. -/
def Package.Refuses (P : Package) (first : Bool) (m : Spec.Method) (rows : List Spec.Revert) : Prop :=
  ∀ s c args why, P.Begin first m s → c.Real → P.Ticks c.time → (m.flow P.spec first s c args).CanFailIn (P.Between first) why →
    ∃ r ∈ rows, ∃ points, (m.trace P.spec first s c args).ReachesIn (P.Between first) why points ∧
      ∃ pt ∈ points, r.Holds P.spec first c m args pt why

/-- The same if no field that remembers a moment is later than the block when the call begins. -/
def Package.RefusesOnTime (P : Package) (first : Bool) (m : Spec.Method) (rows : List Spec.Revert) : Prop :=
  ∀ s c args why, P.Begin first m s → c.Real → P.Ticks c.time → Spec.Past P.spec.stamps c.time s →
    (m.flow P.spec first s c args).CanFailIn (P.Between first) why →
    ∃ r ∈ rows, ∃ points, (m.trace P.spec first s c args).ReachesIn (P.Between first) why points ∧
      ∃ pt ∈ points, r.Holds P.spec first c m args pt why

private theorem Package.left {P : Package} {first : Bool} {m : Spec.Method} (skip : List Nat)
    (formed : m.formed P.spec = true) (zero : ∀ t ∈ P.spec.tables, t.value.has 0 = true)
    {s : Spec.State} {c : Spec.Ctx} {args : List Nat} {why : Spec.Failure} (start : P.Begin first m s) (real : c.Real)
    (never : ∀ i ∈ skip, ∀ r, (m.reverts P.spec)[i]? = some r → (m.trace P.spec first s c args).Avoids (P.Between first)
      fun pt => r.line = pt.line → ¬ r.cause.Holds P.spec first c m args pt)
    (fails : (m.flow P.spec first s c args).CanFailIn (P.Between first) why) :
    ∃ r ∈ keep skip (m.reverts P.spec), ∃ points, (m.trace P.spec first s c args).ReachesIn (P.Between first) why points ∧
      ∃ pt ∈ points, r.Holds P.spec first c m args pt why := by
  have good : P.Between first s := by
    unfold Begin at start
    split at start
    · next yes => exact ⟨start.typed zero,fun no => absurd (yes.symm.trans no) nofun⟩
    · exact ⟨start.2.1.1,fun _ => ⟨start.1,start.2.1⟩⟩
  have fine : Fine P.spec first ⟨P.spec.declared,false⟩ (P.Between first) fun _ => True :=
    ⟨fun h => h.1,fun h => .declared h.1,nofun⟩
  obtain ⟨r,mem,points,reach,pt,at_,holds⟩ := Method.failure_known fine real (fun _ _ _ _ _ => trivial) good formed fails
  have mem : r ∈ m.reverts P.spec := mem
  obtain ⟨i,lt,e⟩ := List.mem_iff_getElem.mp mem
  have here : (m.reverts P.spec)[i]? = some r := by rw [List.getElem?_eq_getElem lt,e]
  refine ⟨r,?_,points,reach,pt,at_,holds⟩
  refine List.mem_map.mpr ⟨(r,i),List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr here,?_⟩,rfl⟩
  cases k : skip.contains i with
  | false => rfl
  | true => exact absurd holds.cause (never i (List.contains_iff_mem.mp k) r here why points reach pt at_ holds.line)

theorem Package.refuses {P : Package} {first : Bool} {m : Spec.Method} (skip : List Nat)
    (formed : m.formed P.spec = true) (zero : ∀ t ∈ P.spec.tables, t.value.has 0 = true)
    (never : ∀ i ∈ skip, ∀ r, (m.reverts P.spec)[i]? = some r → P.Never first m r) :
    P.Refuses first m (keep skip (m.reverts P.spec)) :=
  fun s c args _ start real ticks => left skip formed zero start real fun i mi r e => never i mi r e s c args start real ticks

theorem Package.refusesOnTime {P : Package} {first : Bool} {m : Spec.Method} (skip : List Nat)
    (formed : m.formed P.spec = true) (zero : ∀ t ∈ P.spec.tables, t.value.has 0 = true)
    (never : ∀ i ∈ skip, ∀ r, (m.reverts P.spec)[i]? = some r → P.NeverOnTime first m r) :
    P.RefusesOnTime first m (keep skip (m.reverts P.spec)) :=
  fun s c args _ start real ticks past =>
    left skip formed zero start real fun i mi r e => never i mi r e s c args start real ticks past

deriving instance DecidableEq for Spec.Revert

/-- The constructor, the methods and `receive`, each with its list of reasons to revert. -/
def Package.entries (P : Package) : List (Bool × Spec.Method) :=
  (true,P.spec.creation) :: (P.spec.methods ++ P.spec.receive.toList).map (false,·)

/-- For the constructor and every method the reasons without `skip` are still
all there are. `skip` holds positions in `Spec.Method.reverts`. -/
structure Package.Reasons (P : Package) (skip : List (List Nat)) : Prop where
  length : skip.length = P.entries.length
  refuses : ∀ x ∈ P.entries.zip skip, P.Refuses x.1.1 x.1.2 (keep x.2 (x.1.2.reverts P.spec))

/-- The same if no field that remembers a moment is later than the block when the call begins. -/
structure Package.ReasonsOnTime (P : Package) (skip : List (List Nat)) : Prop where
  length : skip.length = P.entries.length
  refuses : ∀ x ∈ P.entries.zip skip, P.RefusesOnTime x.1.1 x.1.2 (keep x.2 (x.1.2.reverts P.spec))

/-- `rows` are the reasons at the positions `skip`. -/
def Package.rows (P : Package) (skip : List (List Nat)) (rows : List (List Spec.Revert)) : Bool :=
  P.spec.formed && decide (skip.length = P.entries.length) &&
    decide (((P.entries.zip skip).map fun x => x.2.map fun i => (x.1.2.reverts P.spec)[i]?) =
      rows.map (·.map some))

private theorem Package.dropped {P : Package} {skip : List (List Nat)} {rows : List (List Spec.Revert)}
    (ok : P.rows skip rows = true) {Q : Bool → Spec.Method → Spec.Revert → Prop}
    (never : ∀ x ∈ P.entries.zip rows, ∀ r ∈ x.2, Q x.1.1 x.1.2 r) :
    skip.length = P.entries.length ∧ ∀ x ∈ P.entries.zip skip, x.1.2.formed P.spec = true ∧
      (∀ t ∈ P.spec.tables, t.value.has 0 = true) ∧
      ∀ i ∈ x.2, ∀ r, (x.1.2.reverts P.spec)[i]? = some r → Q x.1.1 x.1.2 r := by
  simp only [Package.rows,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨formed,len⟩,same⟩ := ok
  simp only [Spec.formed,Bool.and_eq_true,List.all_eq_true] at formed
  obtain ⟨⟨⟨⟨zero,_⟩,creation⟩,methods⟩,bare⟩ := formed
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
  refine ⟨?_,zero,fun i mi r here => ?_⟩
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

theorem Package.reasons {P : Package} {skip : List (List Nat)} {rows : List (List Spec.Revert)}
    (ok : P.rows skip rows = true)
    (never : ∀ x ∈ P.entries.zip rows, ∀ r ∈ x.2, P.Never x.1.1 x.1.2 r) : P.Reasons skip :=
  have ⟨len,each⟩ := dropped ok never
  ⟨len,fun x mem => have ⟨formed,zero,no⟩ := each x mem; P.refuses x.2 formed zero no⟩

theorem Package.Never.onTime {P : Package} {first : Bool} {m : Spec.Method} {r : Spec.Revert} (h : P.Never first m r) :
    P.NeverOnTime first m r := fun s c args start real ticks _ => h s c args start real ticks

theorem Package.reasonsOnTime {P : Package} {skip : List (List Nat)} {rows : List (List Spec.Revert)}
    (ok : P.rows skip rows = true)
    (never : ∀ x ∈ P.entries.zip rows, ∀ r ∈ x.2, P.NeverOnTime x.1.1 x.1.2 r) : P.ReasonsOnTime skip :=
  have ⟨len,each⟩ := dropped ok never
  ⟨len,fun x mem => have ⟨formed,zero,no⟩ := each x mem; P.refusesOnTime x.2 formed zero no⟩

end Hence.Core
