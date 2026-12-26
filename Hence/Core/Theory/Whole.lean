import Hence.Core.Theory.Unknown

/-!
What is true after every successful call of a contract, whichever method it
was. `enter_cases` splits a call into the methods, `enter_far` says that only
entries of the tables change, and `enter_valid` that the invariants hold again.
They need a check of the text of the methods, `Spec.closed`, that is computed.
-/
namespace Hence.Core.Spec

/-- The step writes only to places of the tables, and nobody can enter while it waits for an answer. -/
def Step.closed (ts : List Table) : Step → Bool
  | .write table keys _ => ts.any fun x => x.name == table && keys.length == x.keys.length
  | .call _ _ _ _ _ during => during.isEmpty
  | _ => true

def Body.closed (ts : List Table) : Body → Bool
  | .stop | .ret _ => true
  | .step _ _ s rest => s.closed ts && rest.closed ts
  | .branch _ _ yes no rest => yes.closed ts && no.closed ts && rest.closed ts
  | .inline _ _ _ _ body rest => body.closed ts && rest.closed ts

def _root_.Hence.Core.Spec.closed (p : Spec) : Bool :=
  (p.creation :: p.methods ++ p.receive.toList).all (·.body.closed p.tables) &&
    decide (p.tables.map (·.name)).Nodup && p.tables.all (·.value.has 0)

/-- In such a method the state stays the one at entry, and the updates are at places of the tables. -/
structure Frame.Kept (ts : List Table) (s : State) (f : Frame) : Prop where
  state : f.state = s
  updates : inside ts f.updates = true

variable {p : Core.Spec} {first : Bool} {c : Ctx} {s : State} {P : Prop}

theorem vals_length {s : State} {c : Ctx} {env : List Nat} : ∀ es : List Expr, (vals s c env es).length = es.length
  | [] => rfl
  | _ :: es => by simp [vals,vals_length es]

theorem Answered.elim {q : Request} {left : Option State} {xs : List Act} {next : Reply → State → List Act → Prop}
    (h : Answered q left xs next) (k : ∀ r s ys, next r s ys → P) : P := by
  obtain ⟨x,ys,_,_,h⟩ := h; exact k _ _ _ h

theorem step_ends {step : Step} {names : List String} {f : Frame} {xs : List Act} {next : Rest} (shut : step.closed p.tables = true)
    (kept : f.Kept p.tables s) (h : step.Reads p first c names f xs next)
    (go : ∀ g ys, g.Kept p.tables s → next g ys → P) : P := by
  have h := step_reads.mpr h
  have same {vs : List Nat} : (f.bind vs).Kept p.tables s := ⟨kept.state,kept.updates⟩
  cases step with
  | bind e => obtain ⟨v,_,h⟩ := h; exact go _ _ same h
  | choose k test => obtain ⟨n,_,h⟩ := h; exact go _ _ same h
  | require test why => exact go _ _ kept h.2
  | write table keys change =>
    obtain ⟨ks,e,d,_,h⟩ := h
    refine go _ _ ?_ h
    refine ⟨kept.state,?_⟩
    have len : ks.length = keys.length := by
      rw [Frame.evalAll,evalAll_vals] at e; rw [e.2,vals_length]
    have old := kept.updates
    simp only [Step.closed] at shut
    simp only [inside,List.all_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at old ⊢
    exact ⟨old,by rw [len]; exact shut⟩
  | emit event es => obtain ⟨vs,_,d,_,_,h⟩ := h; refine go _ _ ?_ h; exact ⟨kept.state,kept.updates⟩
  | call target sig es value trust during =>
    obtain ⟨a,_,vs,_,v,_,_,h⟩ := h
    rcases h with ⟨_,h⟩ | ⟨no,_⟩
    · exact h.elim fun _ _ ys ⟨rs,_,_,h⟩ => go _ _ same h
    · exact (no (List.isEmpty_iff.mp shut)).elim
  | send target value =>
    obtain ⟨a,_,v,_,_,h⟩ := h
    exact h.elim fun _ _ ys ⟨_,h⟩ => go _ _ kept h
  | create name inputs es value =>
    obtain ⟨vs,_,v,_,_,h⟩ := h
    exact h.elim fun _ _ ys ⟨a,_,_,h⟩ => go _ _ same h

theorem body_ends {body : Body} {f : Frame} {xs : List Act} {back : List Nat → Rest} {next : Rest}
    (shut : body.closed p.tables = true) (kept : f.Kept p.tables s) (h : body.Reads p first c f xs back next)
    (b : ∀ vs g ys, g.Kept p.tables s → back vs g ys → P) (n : ∀ g ys, g.Kept p.tables s → next g ys → P) : P := by
  induction body generalizing f xs back next with
  | stop => exact n _ _ kept h
  | ret es => exact b _ _ _ kept h.2
  | step line names st rest ih =>
    simp only [Body.closed,Bool.and_eq_true] at shut
    exact step_ends shut.1 kept h fun g ys k h => ih shut.2 k h b n
  | branch line test yes no rest iy inn ir =>
    simp only [Body.closed,Bool.and_eq_true] at shut
    have join : ∀ (g : Frame) ys, g.Kept p.tables s → rest.Reads p first c {g with env := f.env} ys back next → P :=
      fun g ys k h => by refine ir shut.2 ?_ h b n; exact ⟨k.state,k.updates⟩
    rcases h.2 with h | h
    · exact iy shut.1.1 kept h.2 b join
    · exact inn shut.1.2 kept h.2 b join
  | inline line name names args body rest ib ir =>
    simp only [Body.closed,Bool.and_eq_true] at shut
    have after : ∀ vs (g : Frame) ys, g.Kept p.tables s → rest.Reads p first c {g with env := f.env ++ vs} ys back next → P :=
      fun vs g ys k h => by refine ir shut.2 ?_ h b n; exact ⟨k.state,k.updates⟩
    have h := h.2
    cases e : body.shared names with
    | false =>
      simp only [e] at h
      refine ib shut.1 ?_ h after (after [])
      exact ⟨kept.state,kept.updates⟩
    | true =>
      simp only [e] at h
      obtain ⟨rs,_,_,h⟩ := names_iff.mp h
      exact after rs f _ kept h

/-- What a method leaves: results that fit, and a state that follows from updates of the tables. -/
theorem method_ends {m : Method} {args : List Nat} {xs : List Act} {o : Outcome} (shut : m.body.closed p.tables = true)
    (h : m.Reads p first s c args xs o) :
    Sized (flat m.outputs) o.values ∧ ∃ us, inside p.tables us = true ∧ commit p first s us = .ok o.state := by
  refine body_ends (s := s) shut ⟨rfl,rfl⟩ h.2.2 ?_ ?_
  · rintro vs g ys kept ⟨a,_,b,e,_⟩
    exact ⟨e ▸ a,g.updates,kept.updates,(show g.state = s from kept.state) ▸ commit_results.mpr b⟩
  · rintro g ys kept ⟨a,_,b,e,_⟩
    exact ⟨e ▸ a,g.updates,kept.updates,(show g.state = s from kept.state) ▸ commit_results.mpr b⟩

theorem commit_far {us : List Update} {t : State} (i : inside p.tables us = true) (h : commit p first s us = .ok t) :
    Beyond p.tables s t ∧ (first = true ∨ Valid p s → Valid p t) := by
  by_cases e : us = [] ∧ first = false
  · obtain ⟨rfl,rfl⟩ := e
    rw [commit_none] at h
    subst h
    exact ⟨.refl _ _,fun v => v.resolve_left (by simp)⟩
  · have some_ : us ≠ [] ∨ first = true := by
      by_cases u : us = []
      · exact .inr (by simpa [u] using e)
      · exact .inl u
    cases known : Plain us with
    | true =>
      have h := (commit_known known some_).mp h
      exact ⟨((becomes_entries i).mp h.2.2.1).2,fun _ => h.2.2.2.1⟩
    | false =>
      have h := (commit_best known).mp h
      exact ⟨((changes_entries i).mp h.2.2.1.1).2,fun _ => h.2.2.1.2.1⟩

/-- For all numbers, as many as there are slots. -/
def SpreadOver : List Slot → (List Nat → Prop) → Prop
  | [], q => q []
  | _ :: ss, q => ∀ v, SpreadOver ss fun vs => q (v :: vs)

theorem sized_spread : ∀ {ss : List Slot} {vs : List Nat} {q : List Nat → Prop}, Sized ss vs → SpreadOver ss q → q vs
  | [], [], _, _, h => h
  | [], _ :: _, _, f, _ => f.elim
  | _ :: _, [], _, f, _ => f.elim
  | _ :: _, v :: _, q, f, h => sized_spread (q := fun vs => q (v :: vs)) f.2 (h v)

theorem closed_method (ok : p.closed = true) {m : Method} (mem : m ∈ p.creation :: p.methods ++ p.receive.toList) :
    m.body.closed p.tables = true := by
  simp only [Spec.closed,Bool.and_eq_true] at ok
  exact List.all_eq_true.mp ok.1.1 m mem

/-- A successful call is one of a method, or a plain payment. -/
theorem enter_cases {i : Input} {xs : List Act} {o : Outcome} (h : (p.enter s c i).Goes xs o) (ok : p.closed = true)
    (each : ∀ m ∈ p.methods, ∀ args, m.Reads p false s c args xs o → Sized (flat m.inputs) args →
      Sized (flat m.outputs) o.values → P)
    (pay : ∀ m ∈ p.receive, m.Reads p false s c [] xs o → Sized (flat m.outputs) o.values → P) : P := by
  cases i with
  | invalid => exact (goes_fail.mp h).elim
  | plain =>
    unfold Spec.enter at h; dsimp only at h
    split at h
    · next m e =>
      have h := method_reads.mp h
      exact pay m e h (method_ends (closed_method ok (by simp [e])) h).1
    · exact (goes_fail.mp h).elim
  | method sig args =>
    unfold Spec.enter at h; dsimp only at h
    split at h
    · next m e =>
      have h := method_reads.mp h
      have mem := List.mem_of_find?_eq_some e
      exact each m mem args h h.1 (method_ends (closed_method ok (by simp [mem])) h).1
    · exact (goes_fail.mp h).elim

/-- Only entries of the tables change, and the invariants hold again. -/
theorem enter_far {i : Input} {xs : List Act} {o : Outcome} (h : (p.enter s c i).Goes xs o) (ok : p.closed = true) :
    Beyond p.tables s o.state ∧ (Valid p s → Valid p o.state) := by
  have one {m : Method} {args : List Nat} (mem : m ∈ p.creation :: p.methods ++ p.receive.toList)
      (h : m.Reads p false s c args xs o) : Beyond p.tables s o.state ∧ (Valid p s → Valid p o.state) := by
    obtain ⟨_,us,i,e⟩ := method_ends (closed_method ok mem) h
    have := commit_far i e
    exact ⟨this.1,fun v => this.2 (.inr v)⟩
  exact enter_cases h ok (fun m mem args h _ _ => one (by simp [mem]) h)
    fun m mem h _ => one (by simp [Option.mem_def.mp mem]) h

theorem create_far {args : List Nat} {xs : List Act} {o : Outcome} (h : (p.create c args).Goes xs o) (ok : p.closed = true) :
    (Beyond p.tables .empty o.state ∧ Valid p o.state) ∧ Sized (flat p.creation.inputs) args ∧
      Sized (flat p.creation.outputs) o.values := by
  have h := create_reads.mp h
  obtain ⟨v,us,i,e⟩ := method_ends (closed_method ok (by simp)) h
  have := commit_far i e
  exact ⟨⟨this.1,this.2 (.inl rfl)⟩,h.1,v⟩

theorem each_nil {Φ : Method → Prop} : ∀ m ∈ ([] : List Method), Φ m := by simp
theorem each_cons {Φ : Method → Prop} {m : Method} {ms : List Method} (h : Φ m) (rest : ∀ m ∈ ms, Φ m) : ∀ x ∈ m :: ms, Φ x :=
  List.forall_mem_cons.mpr ⟨h,rest⟩
theorem each_none {Φ : Method → Prop} : ∀ m ∈ (none : Option Method), Φ m := by simp
theorem each_some {Φ : Method → Prop} {m : Method} (h : Φ m) : ∀ x ∈ some m, Φ x := by simpa using h

theorem closed_tidy (ok : p.closed = true) : Tidy p.tables .empty := by
  simp only [Spec.closed,Bool.and_eq_true] at ok
  exact tidy_empty ok.2

end Hence.Core.Spec
