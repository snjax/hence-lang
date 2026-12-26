import Hence.Core.Theory.Clear

/-!
Methods for which the computed check of `clear` says no, since it does not know that two keys differ. Without the invariants such a
method can still only get stuck at a clash, and `hence_duties` writes this out as the duty `clear` of the method. Where that is shown,
the method is free as well. A method with a window or with a `?` is not covered.
-/
namespace Hence.Core.Spec

variable {p : Core.Spec} {first : Bool} {c : Ctx}

theorem step_plain {st : Step} {f : Frame} {xs : List Act} {n n' : Rest}
    (calm : (match st with | .choose .only _ => false | _ => st.during.isEmpty) = true) (k : st.known = true) (plain : Plain f.updates = true)
    (go : ∀ g ys, Plain g.updates = true → n g ys → n' g ys) (h : st.Does (loose p) first c f xs n) : st.Does p first c f xs n' := by
  cases st with
  | bind e => obtain ⟨v,e,h⟩ := h; exact ⟨v,e,go _ _ plain h⟩
  | choose best test => obtain ⟨v,e,h⟩ := h; exact ⟨v,e,go _ _ plain h⟩
  | require test why => exact ⟨h.1,go _ _ plain h.2⟩
  | write table keys change =>
    obtain ⟨ks,ek,d,ed,h⟩ := h
    refine ⟨ks,ek,d,ed,go _ _ ?_ h⟩
    have : d.known = true := by
      cases change with
      | solve => cases k
      | _ => simp only [Change.eval,Option.map_eq_map,Option.map_eq_some_iff] at ed; obtain ⟨_,_,rfl⟩ := ed; rfl
    simp only [Plain,List.all_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at plain ⊢
    exact ⟨plain,this⟩
  | emit event es => obtain ⟨vs,ev,d,ed,ok,h⟩ := h; exact ⟨vs,ev,d,ed,ok,go _ _ plain h⟩
  | call target sig es value trust during why =>
    obtain ⟨a,ea,vs,ev,v,hv,fit,⟨no,x,ys,e,q,rs,er,ok,h⟩ | ⟨no,_⟩⟩ := h
    · exact ⟨a,ea,vs,ev,v,hv,fit,.inl ⟨no,x,ys,e,q,rs,er,ok,go _ _ plain h⟩⟩
    · exact (no (List.isEmpty_iff.mp calm)).elim
  | send target value gas during why =>
    obtain ⟨a,ea,v,hv,lt,⟨no,x,ys,e,q,r,h⟩ | ⟨no,_⟩⟩ := h
    · exact ⟨a,ea,v,hv,lt,.inl ⟨no,x,ys,e,q,r,go _ _ plain h⟩⟩
    · exact (no (List.isEmpty_iff.mp calm)).elim
  | create name inputs es value why =>
    obtain ⟨vs,ev,v,hv,fit,x,ys,e,q,a,ea,ok,h⟩ := h
    exact ⟨vs,ev,v,hv,fit,x,ys,e,q,a,ea,ok,go _ _ plain h⟩

/-- What a body without a window does is the same with and without the invariants, and it never adds a `?`. -/
theorem body_plain {body : Body} {f : Frame} {xs : List Act} {e e' : List Nat → Rest} {n n' : Rest} (k : body.known = true)
    (calm : body.calm = true) (plain : Plain f.updates = true) (he : ∀ vs g ys, Plain g.updates = true → e vs g ys → e' vs g ys)
    (hn : ∀ g ys, Plain g.updates = true → n g ys → n' g ys) (h : body.Does (loose p) first c f xs e n) : body.Does p first c f xs e' n' := by
  induction body generalizing f xs e e' n n' with
  | stop => exact hn _ _ plain h
  | ret es => obtain ⟨vs,ev,h⟩ := h; exact ⟨vs,ev,he _ _ _ plain h⟩
  | step line names s rest ih =>
    simp only [Body.known,Bool.and_eq_true] at k
    simp only [Body.calm,Bool.and_eq_true] at calm
    exact step_plain calm.1 k.1 plain (fun g ys pg h => ih k.2 calm.2 pg he hn h) h
  | branch line test yes no rest iy inn ir =>
    simp only [Body.known,Bool.and_eq_true] at k
    simp only [Body.calm,Bool.and_eq_true] at calm
    obtain ⟨v,ev,h⟩ := h
    have join (g : Frame) (ys : List Act) (pg : Plain g.updates = true) (h : rest.Does (loose p) first c {g with env := f.env} ys e n) :=
      ir (f := {g with env := f.env}) k.2 calm.2 pg he hn h
    exact ⟨v,ev,h.imp (fun h => ⟨h.1,iy k.1.1 calm.1.1 plain he join h.2⟩) fun h => ⟨h.1,inn k.1.2 calm.1.2 plain he join h.2⟩⟩
  | inline line name names args body rest ib ir =>
    simp only [Body.known,Bool.and_eq_true] at k
    simp only [Body.calm,Bool.and_eq_true] at calm
    obtain ⟨vs,ev,h⟩ := h
    have after (ws : List Nat) (g : Frame) (ys : List Act) (pg : Plain g.updates = true)
        (h : rest.Does (loose p) first c {g with env := f.env ++ ws} ys e n) := ir (f := {g with env := f.env ++ ws}) k.2 calm.2 pg he hn h
    exact ⟨vs,ev,ib (f := {f with env := vs}) k.1 calm.1 plain after (after []) h⟩

/-- Where the flow without the invariants gets stuck, the updates clash. -/
theorem method_clash {m : Method} {s : State} {args : List Nat} {xs : List Act} (k : m.body.known = true) (calm : m.body.calm = true)
    (h : (m.flow (loose p) first s c args).Sticks xs) : accepts m.inputs args = true ∧ (c.value = 0 ∨ m.payable = true) ∧
      m.body.Does p first c {state := s, env := args} xs (Clash m.outputs) (Clash m.outputs []) := by
  obtain ⟨fits,pays,h⟩ := method_sticks h
  refine ⟨fits,pays,?_⟩
  have never {e : List Nat → Rest} (no : ∀ vs g ys, Plain g.updates = true → ¬ e vs g ys)
      (h : m.body.Does (loose p) first c {state := s, env := args} xs e (e [])) :
      m.body.Does p first c {state := s, env := args} xs (Clash m.outputs) (Clash m.outputs []) :=
    body_plain k calm rfl (fun vs g ys pg h => (no vs g ys pg h).elim) (fun g ys pg h => (no [] g ys pg h).elim) h
  rcases h with h | h | h | h
  · exact (calm_halts calm h).elim
  · exact body_plain k calm rfl (fun _ _ _ _ h => h) (fun _ _ _ h => h) h
  · refine never (fun vs g ys pg h => ?_) h
    have := h.2.2; rw [pg] at this; exact this
  · refine never (fun vs g ys pg h => ?_) h
    obtain ⟨t,tries,broken⟩ := h
    exact broken ⟨⟨tries.2.2.out.2,fun _ m => nomatch m⟩,.inr fun _ m => nomatch m⟩

private theorem free_apart {σ : Type} {view : State → σ} {m : Method} (ok : p.closed = true) (same : ∀ t t', Agree t t' p.tables ↔ view t' = view t)
    (closed : m.body.closed p.tables = true) (k : (m.body.known && m.body.calm) = true)
    (clash : ∀ s c args ds, Before p first s → c.Real → ¬ m.Meets view p first s c args ds (Clashes σ m.outputs)) : m.Free p first := by
  intro s c args xs before real fair h
  simp only [Bool.and_eq_true] at k
  obtain ⟨fits,pays,h⟩ := method_clash k.1 k.2 h
  have ok' := ok
  simp only [Spec.closed,Bool.and_eq_true] at ok'
  have w : Setting view p s := by
    cases first with
    | true => exact before ▸ closed_setting ok (tidy_empty ok'.2) same
    | false => exact closed_setting ok (Valid.tidy before) same
  have valid : first = true ∨ Valid p s := by cases first with | true => exact .inl rfl | false => exact .inr before
  exact clash s c args _ before real (meets_reads w closed valid fair (fun _ _ _ h => h.2.1)
    (fun vs g ys _ => by simp only [Clash,Clashes,accepts_sized,List.map_eq_nil_iff]) fits pays h)

/-- The theorem `apart` of a method, from its duty `clear`, makes the method free. -/
theorem free_method {σ : Type} {view : State → σ} {m : Method} (ok : p.closed = true) (same : ∀ t t', Agree t t' p.tables ↔ view t' = view t)
    (k : (m.body.known && m.body.calm && m.body.closed p.tables) = true)
    (clash : ∀ s c args ds, Valid p s → c.Real → ¬ m.Meets view p false s c args ds (Clashes σ m.outputs)) : m.Free p false :=
  have k := Bool.and_eq_true_iff.mp k
  free_apart ok same k.2 k.1 clash

theorem free_creation {σ : Type} {view : State → σ} (ok : p.closed = true) (same : ∀ t t', Agree t t' p.tables ↔ view t' = view t)
    (k : (p.creation.body.known && p.creation.body.calm && p.creation.body.closed p.tables) = true)
    (clash : ∀ c args ds, c.Real → ¬ p.creation.Meets view p true .empty c args ds (Clashes σ p.creation.outputs)) : p.creation.Free p true :=
  have k := Bool.and_eq_true_iff.mp k
  free_apart ok same k.2 k.1 fun _ c args ds (h : _ = _) real => h ▸ clash c args ds real

end Hence.Core.Spec
