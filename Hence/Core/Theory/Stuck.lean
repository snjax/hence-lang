import Hence.Core.Theory.Whole
import Hence.Core.Theory.Alone
import Hence.Core.Spec.Assume

/-!
Calls that a history would leave out. `Flow.Goes` knows only the calls that succeed. A call that reverts changes nothing, so nothing is
lost there. But a flow can also get stuck: the requires allow the call, and the result breaks an invariant, or the source does not say
which result is meant. A history over the source has no such call, and the bytecode may have it. So a theorem about histories says
something about the contract only if no allowed call gets stuck.

`method_sticks` finds the places where a call can get stuck. There are four:

* two updates of one entry of which one is an assignment (`Clash`),
* an invariant that the new state breaks (`Breaks`),
* a `?` in the state with several solutions of which none is the best (`Unsolved`),
* a place inside the method: a `?` for a number with several solutions, or a state that others would see during a call (`Halts`).

A value beyond its type, a debit without cover, a division by zero and a `?` without any solution are reverts and not stuck.
-/
namespace Hence.Core.Spec

/-- With these answers the flow comes to a place where the specification says nothing. -/
def Flow.Sticks : Flow → List Act → Prop
  | .stuck, [] => True
  | .call q w k, x :: xs => (x.request = q ∧ x.left = w.map (·.state)) ∧ (k x.state x.reply).Sticks xs
  | _, _ => False

variable {p : Core.Spec} {first : Bool} {c : Ctx}

theorem sticks_fail {why : Failure} {xs : List Act} : ¬ (Flow.fail why).Sticks xs := by cases xs <;> exact id
theorem sticks_done {o : Outcome} {xs : List Act} : ¬ (Flow.done o).Sticks xs := by cases xs <;> exact id
theorem sticks_stuck {xs : List Act} (h : Flow.stuck.Sticks xs) : xs = [] := by cases xs with | nil => rfl | cons => exact h.elim
theorem sticks_call {q : Request} {w : Option Window} {k : State → Reply → Flow} {xs : List Act} (h : (Flow.call q w k).Sticks xs) :
    Answered q (w.map (·.state)) xs fun r s ys => (k s r).Sticks ys := by
  cases xs with
  | nil => exact h.elim
  | cons x xs => exact ⟨x,xs,rfl,h.1,h.2⟩

/-- The step itself gets stuck. -/
def Step.Halts (p : Core.Spec) (first : Bool) (c : Ctx) (f : Frame) (xs : List Act) : Step → Prop
  | .choose k test => (k = .only ∧ (∃ n, test.True f.state c (f.env ++ [n])) ∧
      ¬ ∃ n, k.Picks (fun n => test.True f.state c (f.env ++ [n])) n) ∧ xs = []
  | .call _ _ _ _ _ during _ | .send _ _ _ during _ => (during ≠ [] ∧ commit p first f.state f.updates = .stuck) ∧ xs = []
  | _ => False

theorem step_sticks {step : Step} {f : Frame} {xs : List Act} {next : Frame → Flow} (h : (step.run p first c f next).Sticks xs) :
    step.Halts p first c f xs ∨ step.Does p first c f xs fun g ys => (next g).Sticks ys := by
  cases step with
  | bind e =>
    unfold Step.run at h; dsimp only at h
    split at h
    · next v e => exact .inr ⟨v,e,h⟩
    · exact (sticks_fail h).elim
  | choose k test =>
    unfold Step.run at h; dsimp only at h
    split at h
    · next e => exact .inr ⟨_,e.choose_spec,h⟩
    · next no =>
      split at h
      · next e => exact .inl ⟨⟨e.1,e.2,no⟩,sticks_stuck h⟩
      · exact (sticks_fail h).elim
  | require test why =>
    unfold Step.run at h; dsimp only at h
    split at h
    · exact (sticks_fail h).elim
    · exact (sticks_fail h).elim
    · next v no e => exact .inr ⟨⟨v,e,no⟩,h⟩
  | write table keys change =>
    unfold Step.run at h; dsimp only at h
    split at h
    · next a b => exact .inr ⟨_,a,_,b,h⟩
    · exact (sticks_fail h).elim
  | emit event es =>
    unfold Step.run at h; dsimp only at h
    split at h
    · next a b =>
      split at h
      · next fits => exact .inr ⟨_,a,_,b,fits,h⟩
      · exact (sticks_fail h).elim
    · exact (sticks_fail h).elim
  | call target sig es value trust during why =>
    have answer {g : Frame} {r : Reply} {ys : List Act} {bad : Failure} {said : List UInt8 → Failure} (h : (match r with
          | .returned rs => if accepts sig.outputs rs then next (g.bind rs) else .fail bad
          | .failed data => .fail (said data) : Flow).Sticks ys) :
        ∃ rs, r = .returned rs ∧ accepts sig.outputs rs = true ∧ (next (g.bind rs)).Sticks ys := by
      cases r with
      | failed => exact (sticks_fail h).elim
      | returned rs =>
        dsimp only at h
        split at h
        · next fits => exact ⟨rs,rfl,fits,h⟩
        · exact (sticks_fail h).elim
    unfold Step.run at h; dsimp only at h
    split at h
    · next a b d =>
      split at h
      · exact (sticks_fail h).elim
      · next fits =>
        have fits := Classical.not_not.mp fits
        split at h
        · next e =>
          obtain ⟨x,ys,q,l,h⟩ := sticks_call h
          exact .inr ⟨_,a,_,b,_,d,fits,.inl ⟨e,x,ys,q,l,answer h⟩⟩
        · next e =>
          split at h
          · next t now =>
            obtain ⟨x,ys,q,l,h⟩ := sticks_call h
            exact .inr ⟨_,a,_,b,_,d,fits,.inr ⟨e,t,now,x,ys,q,l,answer h⟩⟩
          · exact (sticks_fail h).elim
          · next now => exact .inl ⟨⟨e,now⟩,sticks_stuck h⟩
    · exact (sticks_fail h).elim
  | send target value gas during why =>
    have answer {g : Frame} {r : Reply} {ys : List Act} (h : (match r with
          | .returned _ => next g
          | .failed said => .fail (why.eval p f c said) : Flow).Sticks ys) : (∃ rs, r = .returned rs) ∧ (next g).Sticks ys := by
      cases r with
      | failed => exact (sticks_fail h).elim
      | returned rs => exact ⟨⟨rs,rfl⟩,h⟩
    unfold Step.run at h; dsimp only at h
    split at h
    · next a b =>
      split at h
      · exact (sticks_fail h).elim
      · next fits =>
        split at h
        · next e =>
          obtain ⟨x,ys,q,l,h⟩ := sticks_call h
          exact .inr ⟨_,a,_,b,Nat.not_le.mp fits,.inl ⟨e,x,ys,q,l,answer h⟩⟩
        · next e =>
          split at h
          · next t now =>
            obtain ⟨x,ys,q,l,h⟩ := sticks_call h
            exact .inr ⟨_,a,_,b,Nat.not_le.mp fits,.inr ⟨e,t,now,x,ys,q,l,answer h⟩⟩
          · exact (sticks_fail h).elim
          · next now => exact .inl ⟨⟨e,now⟩,sticks_stuck h⟩
    · exact (sticks_fail h).elim
  | create name inputs es value why =>
    unfold Step.run at h; dsimp only at h
    split at h
    · next a b =>
      split at h
      · exact (sticks_fail h).elim
      · next fits =>
        obtain ⟨x,ys,q,l,h⟩ := sticks_call h
        refine .inr ⟨_,a,_,b,Classical.not_not.mp fits,x,ys,q,l,?_⟩
        split at h
        · next n e =>
          split at h
          · next small => exact ⟨n,e,small,h⟩
          · exact (sticks_fail h).elim
        · exact (sticks_fail h).elim
    · exact (sticks_fail h).elim

/-! One way through a body. So it is enough to look at each ending for itself. -/

/-- What an ending chooses can be chosen before. -/
theorem Step.Does.pull {ι : Sort _} {step : Step} {f : Frame} {xs : List Act} {n : Rest} {a : ι → Rest} (split : ∀ g ys, n g ys → ∃ i, a i g ys)
    (h : step.Does p first c f xs n) : ∃ i, step.Does p first c f xs (a i) := by
  cases step with
  | bind e => obtain ⟨v,e,h⟩ := h; exact (split _ _ h).imp fun _ h => ⟨v,e,h⟩
  | choose k test => obtain ⟨v,e,h⟩ := h; exact (split _ _ h).imp fun _ h => ⟨v,e,h⟩
  | require test why => exact (split _ _ h.2).imp fun _ x => ⟨h.1,x⟩
  | write table keys change => obtain ⟨ks,k,d,e,h⟩ := h; exact (split _ _ h).imp fun _ h => ⟨ks,k,d,e,h⟩
  | emit event es => obtain ⟨vs,k,d,e,i,h⟩ := h; exact (split _ _ h).imp fun _ h => ⟨vs,k,d,e,i,h⟩
  | call target sig es value trust during why =>
    obtain ⟨x,hx,vs,hv,v,e,fits,h⟩ := h
    rcases h with ⟨none_,y,ys,k,l,rs,i,j,h⟩ | ⟨some_,t,now,y,ys,k,l,rs,i,j,h⟩
    · exact (split _ _ h).imp fun _ h => ⟨x,hx,vs,hv,v,e,fits,.inl ⟨none_,y,ys,k,l,rs,i,j,h⟩⟩
    · exact (split _ _ h).imp fun _ h => ⟨x,hx,vs,hv,v,e,fits,.inr ⟨some_,t,now,y,ys,k,l,rs,i,j,h⟩⟩
  | send target value gas during why =>
    obtain ⟨x,hx,v,e,fits,h⟩ := h
    rcases h with ⟨none_,y,ys,k,l,i,h⟩ | ⟨some_,t,now,y,ys,k,l,i,h⟩
    · exact (split _ _ h).imp fun _ h => ⟨x,hx,v,e,fits,.inl ⟨none_,y,ys,k,l,i,h⟩⟩
    · exact (split _ _ h).imp fun _ h => ⟨x,hx,v,e,fits,.inr ⟨some_,t,now,y,ys,k,l,i,h⟩⟩
  | create name inputs es value why =>
    obtain ⟨x,hx,v,e,fits,y,ys,k,l,n,i,j,h⟩ := h
    exact (split _ _ h).imp fun _ h => ⟨x,hx,v,e,fits,y,ys,k,l,n,i,j,h⟩

theorem Body.Does.pull {ι : Sort _} {body : Body} {f : Frame} {xs : List Act} {m : List Nat → Rest} {n : Rest} {a : ι → List Nat → Rest} {b : ι → Rest}
    (back : ∀ vs g ys, m vs g ys → ∃ i, a i vs g ys) (next : ∀ g ys, n g ys → ∃ i, b i g ys)
    (h : body.Does p first c f xs m n) : ∃ i, body.Does p first c f xs (a i) (b i) := by
  induction body generalizing f xs m n a b with
  | stop => exact next _ _ h
  | ret es => obtain ⟨vs,e,h⟩ := h; exact (back _ _ _ h).imp fun _ h => ⟨vs,e,h⟩
  | step line names s rest ih => exact Step.Does.pull (fun g ys h => ih back next h) h
  | branch line test yes no rest iy inn ir =>
    obtain ⟨v,e,⟨z,h⟩ | ⟨z,h⟩⟩ := h
    · exact (iy back (fun _ _ h => ir back next h) h).imp fun _ h => ⟨v,e,.inl ⟨z,h⟩⟩
    · exact (inn back (fun _ _ h => ir back next h) h).imp fun _ h => ⟨v,e,.inr ⟨z,h⟩⟩
  | inline line name names args body rest ib ir =>
    obtain ⟨vs,e,h⟩ := h
    exact (ib (fun _ _ _ h => ir back next h) (fun _ _ h => ir back next h) h).imp fun _ h => ⟨vs,e,h⟩

theorem Step.Does.or {step : Step} {f : Frame} {xs : List Act} {a b n : Rest} (split : ∀ g ys, n g ys → a g ys ∨ b g ys)
    (h : step.Does p first c f xs n) : step.Does p first c f xs a ∨ step.Does p first c f xs b := by
  obtain ⟨i,h⟩ := h.pull (a := fun i : Bool => if i then a else b) fun g ys h => (split g ys h).elim (⟨true,·⟩) (⟨false,·⟩)
  cases i
  · exact .inr h
  · exact .inl h

theorem Body.Does.or {body : Body} {f : Frame} {xs : List Act} {a b m : List Nat → Rest} {a' b' n : Rest}
    (back : ∀ vs g ys, m vs g ys → a vs g ys ∨ b vs g ys) (next : ∀ g ys, n g ys → a' g ys ∨ b' g ys)
    (h : body.Does p first c f xs m n) : body.Does p first c f xs a a' ∨ body.Does p first c f xs b b' := by
  obtain ⟨i,h⟩ := h.pull (a := fun i : Bool => if i then a else b) (b := fun i : Bool => if i then a' else b')
    (fun vs g ys h => (back vs g ys h).elim (⟨true,·⟩) (⟨false,·⟩)) fun g ys h => (next g ys h).elim (⟨true,·⟩) (⟨false,·⟩)
  cases i
  · exact .inr h
  · exact .inl h

/-- If nobody can come in while the body waits, its last updates count from the state at the beginning. -/
theorem Body.Does.same {P : Prop} {body : Body} {f : Frame} {xs : List Act} {m : List Nat → Rest} {n : Rest} (shut : body.shut = true)
    (back : ∀ vs (g : Frame) ys, g.state = f.state → m vs g ys → P) (next : ∀ (g : Frame) ys, g.state = f.state → n g ys → P)
    (h : body.Does p first c f xs m n) : P := by
  induction body generalizing f xs m n with
  | stop => exact next _ _ rfl h
  | ret es => obtain ⟨vs,_,h⟩ := h; exact back _ _ _ rfl h
  | step line names s rest ih =>
    simp only [Body.shut,Bool.and_eq_true] at shut
    have go (g : Frame) (ys : List Act) (e : g.state = f.state) (h : rest.Does p first c g ys m n) : P :=
      ih shut.2 (fun vs k zs x => back vs k zs (x.trans e)) (fun k zs x => next k zs (x.trans e)) h
    cases s with
    | bind e => obtain ⟨v,_,h⟩ := h; exact go _ _ (by rfl) h
    | choose k test => obtain ⟨v,_,h⟩ := h; exact go _ _ (by rfl) h
    | require test why => exact go _ _ (by rfl) h.2
    | write table keys change => obtain ⟨_,_,_,_,h⟩ := h; exact go _ _ (by rfl) h
    | emit event es => obtain ⟨_,_,_,_,_,h⟩ := h; exact go _ _ (by rfl) h
    | call target sig es value trust during why =>
      obtain ⟨_,_,_,_,_,_,_,h⟩ := h
      rcases h with ⟨_,_,_,_,_,_,_,_,h⟩ | ⟨some_,_⟩
      · exact go _ _ (by rfl) h
      · exact (some_ (List.isEmpty_iff.mp shut.1)).elim
    | send target value gas during why =>
      obtain ⟨_,_,_,_,_,⟨_,_,_,_,_,_,h⟩ | ⟨some_,_⟩⟩ := h
      · exact go _ _ (by rfl) h
      · exact (some_ (List.isEmpty_iff.mp shut.1)).elim
    | create name inputs es value => obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := h; exact go _ _ (by rfl) h
  | branch line test yes no rest iy inn ir =>
    simp only [Body.shut,Bool.and_eq_true] at shut
    have join : ∀ (g : Frame) ys, g.state = f.state → rest.Does p first c {g with env := f.env} ys m n → P := fun g ys e h =>
      ir (f := {g with env := f.env}) shut.2 (fun vs k zs x => back vs k zs (x.trans e)) (fun k zs x => next k zs (x.trans e)) h
    obtain ⟨v,_,⟨_,h⟩ | ⟨_,h⟩⟩ := h
    · exact iy shut.1.1 back join h
    · exact inn shut.1.2 back join h
  | inline line name names args body rest ib ir =>
    simp only [Body.shut,Bool.and_eq_true] at shut
    have after : ∀ vs (g : Frame) ys, g.state = f.state → rest.Does p first c {g with env := f.env ++ vs} ys m n → P := fun vs g ys e h =>
      ir (f := {g with env := f.env ++ vs}) shut.2 (fun vs k zs x => back vs k zs (x.trans e)) (fun k zs x => next k zs (x.trans e)) h
    obtain ⟨vs,_,h⟩ := h
    exact ib (f := {f with env := vs}) shut.1 after (after []) h

/-- A call gets to a step in this body and is stuck there. -/
def Body.Halts (p : Core.Spec) (first : Bool) (c : Ctx) : Body → Rest
  | .stop, _, _ | .ret _, _, _ => False
  | .step _ _ s rest, f, xs => s.Halts p first c f xs ∨ s.Does p first c f xs fun g ys => rest.Halts p first c g ys
  | .branch _ test yes no rest, f, xs =>
    let join : Rest := fun g ys => rest.Halts p first c {g with env := f.env} ys
    ∃ v, f.eval c test = some v ∧
      (v ≠ 0 ∧ (yes.Halts p first c f xs ∨ yes.Does p first c f xs (fun _ _ _ => False) join) ∨
        v = 0 ∧ (no.Halts p first c f xs ∨ no.Does p first c f xs (fun _ _ _ => False) join))
  | .inline _ _ _ args body rest, f, xs =>
    let after : List Nat → Rest := fun vs g ys => rest.Halts p first c {g with env := f.env ++ vs} ys
    ∃ vs, f.evalAll c args = some vs ∧
      (body.Halts p first c {f with env := vs} xs ∨ body.Does p first c {f with env := vs} xs after (after []))

theorem body_sticks {body : Body} {f : Frame} {xs : List Act} {back : List Nat → Frame → Flow} {next : Frame → Flow}
    (h : (body.run p first c f back next).Sticks xs) : body.Halts p first c f xs ∨
      body.Does p first c f xs (fun vs g ys => (back vs g).Sticks ys) fun g ys => (next g).Sticks ys := by
  induction body generalizing f xs back next with
  | stop => exact .inr h
  | ret es =>
    unfold Body.run at h
    split at h
    · next vs e => exact .inr ⟨vs,e,h⟩
    · exact (sticks_fail h).elim
  | step line names s rest ih =>
    unfold Body.run at h
    rcases step_sticks h with h | h
    · exact .inl (.inl h)
    · exact (Step.Does.or (fun g ys h => ih h) h).imp .inr id
  | branch line test yes no rest iy inn ir =>
    unfold Body.run at h; dsimp only at h
    have side {side : Body} {v : Nat} (e : f.eval c test = some v)
        (h : side.Halts p first c f xs ∨ side.Does p first c f xs (fun vs g ys => (back vs g).Sticks ys)
          fun g ys => (rest.run p first c {g with env := f.env} back next).Sticks ys) :
        (side.Halts p first c f xs ∨ side.Does p first c f xs (fun _ _ _ => False) fun g ys => rest.Halts p first c {g with env := f.env} ys) ∨
          side.Does p first c f xs (fun vs g ys => (back vs g).Sticks ys) fun g ys => rest.Does p first c {g with env := f.env} ys
            (fun vs g ys => (back vs g).Sticks ys) fun g ys => (next g).Sticks ys := by
      rcases h with h | h
      · exact .inl (.inl h)
      · exact (Body.Does.or (fun _ _ _ h => .inr h) (fun _ _ h => ir h) h).imp .inr id
    split at h
    · exact (sticks_fail h).elim
    · next e => exact (side e (inn h)).imp (⟨0,e,.inr ⟨rfl,·⟩⟩) (⟨0,e,.inr ⟨rfl,·⟩⟩)
    · next v no e => exact (side e (iy h)).imp (⟨v,e,.inl ⟨no,·⟩⟩) (⟨v,e,.inl ⟨no,·⟩⟩)
  | inline line name names args body rest ib ir =>
    unfold Body.run at h; dsimp only at h
    split at h
    · exact (sticks_fail h).elim
    · next vs e =>
      rcases ib h with h | h
      · exact .inl ⟨vs,e,.inl h⟩
      · exact (Body.Does.or (fun _ _ _ h => ir h) (fun _ _ h => ir h) h).imp (⟨vs,e,.inr ·⟩) (⟨vs,e,·⟩)

/-! ### At the end -/

/-- Two updates of one entry of which one is an assignment. -/
def Clash (outputs : List Slot) (vs : List Nat) : Rest := fun f xs =>
  accepts outputs vs = true ∧ xs = [] ∧ ¬ Clears f.updates

/-- There are updates, they do not clash, what they take away is there, and `q` says what they leave. A `?` among them has its own case. -/
def Passes (first : Bool) (s : State) (us : List Update) (q : Prop) : Prop := match us, first with
  | [], false => False
  | us, _ => Clears us ∧ Funded us s us ∧ (match Plain us with | true => q | false => False)

theorem Passes.out {first : Bool} {s : State} {us : List Update} {q : Prop} (h : Passes first s us q) : q := by
  unfold Passes at h
  split at h
  · exact h.elim
  · have h := h.2.2
    split at h
    · exact h
    · exact h.elim

/-- The updates of a call that its requires allow, whether or not the invariants hold for `t`. -/
def Tries (p : Core.Spec) (first : Bool) (outputs : List Slot) (t : State) (vs : List Nat) : Rest := fun f xs =>
  accepts outputs vs = true ∧ xs = [] ∧ Passes first f.state f.updates (Becomes f.updates f.state t ∧ Typed p.tables t)

/-- The `?` in the updates have solutions, and none of them is the best. -/
def Unsolved (p : Core.Spec) (first : Bool) (outputs : List Slot) (vs : List Nat) : Rest := fun f xs =>
  accepts outputs vs = true ∧ xs = [] ∧ (match Plain f.updates with
    | true => False
    | false => Clears f.updates ∧ Funded f.updates f.state f.updates ∧ (∃ t, Solution p first f.updates f.state t) ∧
      ¬ ∃ t, Best p first f.updates f.state t)

theorem commit_stuck {s : State} {us : List Update} (h : commit p first s us = .stuck) :
    (us ≠ [] ∨ first = true) ∧ (¬ Clears us ∨ Clears us ∧ Funded us s us ∧ (match Plain us with
      | true => Typed p.tables (s.update us) ∧ ¬ Solution p first us s (s.update us)
      | false => (∃ t, Solution p first us s t) ∧ ¬ ∃ t, Best p first us s t)) := by
  unfold commit at h
  split at h
  · cases h
  next some_ =>
  refine ⟨?_,?_⟩
  · by_cases u : us = []
    · exact .inr (by simpa [u] using some_)
    · exact .inl u
  split at h
  · next bad =>
    refine .inl fun clear => ?_
    obtain ⟨u,m,e⟩ := List.any_eq_true.mp bad
    simp [apart_clears.mpr clear u m] at e
  next clear =>
  have clear : Clears us := apart_clears.mp fun u m => Bool.eq_false_iff.mpr fun e => clear (List.any_eq_true.mpr ⟨u,m,e⟩)
  split at h
  · cases h
  next funds =>
  refine .inr ⟨clear,funded_all.mp (Classical.not_not.mp funds),?_⟩
  split at h
  · next asked =>
    have : Plain us = false := by
      refine Bool.eq_false_iff.mpr fun plain => ?_
      obtain ⟨u,_,e⟩ := List.any_eq_true.mp asked
      rw [plain_none plain] at e; cases e
    rw [this]
    split at h
    · cases h
    next no =>
    split at h
    · next some_ => exact ⟨some_,no⟩
    · cases h
  · next asked =>
    have : Plain us = true := by
      refine List.all_eq_true.mpr fun u m => ?_
      cases d : u.delta with
      | solve k =>
        refine (asked (List.any_eq_true.mpr ⟨u,m,(solved_asked _ _ us).mpr ?_⟩)).elim
        have : ∀ {vs : List Update}, u ∈ vs → Sought u.table u.keys vs := by
          intro vs m
          induction vs with
          | nil => cases m
          | cons v vs ih =>
            rcases List.mem_cons.mp m with rfl | m
            · exact .inl ⟨by simp [d,Delta.known],rfl,rfl⟩
            · exact .inr (ih m)
        exact this m
      | _ => rfl
    rw [this]
    dsimp only at h
    split at h
    · cases h
    next typed =>
    split at h
    · cases h
    · next no => exact ⟨Classical.not_not.mp typed,no⟩

/-- The new state breaks an invariant. -/
def Breaks (p : Core.Spec) (first : Bool) (s t : State) : Prop := ¬ (Valid p t ∧ (first = true ∨ ∀ i ∈ p.invariants, i.rule.Keeps s t))

/-- A call that gets stuck does so at one of the four places. `u` is the state from which the last updates count. It is `s`, if no
    other method was open meanwhile. -/
theorem method_sticks {m : Method} {s : State} {args : List Nat} {xs : List Act} (h : (m.flow p first s c args).Sticks xs) :
    accepts m.inputs args = true ∧ (c.value = 0 ∨ m.payable = true) ∧ (m.body.Halts p first c {state := s, env := args} xs ∨
      m.body.Does p first c {state := s, env := args} xs (Clash m.outputs) (Clash m.outputs []) ∨
      m.body.Does p first c {state := s, env := args} xs (Unsolved p first m.outputs) (Unsolved p first m.outputs []) ∨
      let broken : List Nat → Rest := fun vs f ys => ∃ t, Tries p first m.outputs t vs f ys ∧ Breaks p first f.state t
      m.body.Does p first c {state := s, env := args} xs broken (broken [])) := by
  unfold Method.flow at h
  split at h
  · exact (sticks_fail h).elim
  next fits =>
  split at h
  · exact (sticks_fail h).elim
  next pays =>
  have pays : c.value = 0 ∨ m.payable = true := by
    by_cases z : c.value = 0
    · exact .inl z
    · exact .inr (by simpa [z] using pays)
  refine ⟨Classical.not_not.mp fits,pays,?_⟩
  have ends {vs : List Nat} {g : Frame} {ys : List Act} (h : (finish p first m.outputs vs g).Sticks ys) :
      Clash m.outputs vs g ys ∨ Unsolved p first m.outputs vs g ys ∨ ∃ t, Tries p first m.outputs t vs g ys ∧ Breaks p first g.state t := by
    unfold finish at h
    split at h
    · exact (sticks_fail h).elim
    next fits =>
    have fits := Classical.not_not.mp fits
    split at h
    · exact (sticks_done h).elim
    · exact (sticks_fail h).elim
    next e =>
    have none_ := sticks_stuck h
    obtain ⟨some_,clash | ⟨clear,funds,rest⟩⟩ := commit_stuck e
    · exact .inl ⟨fits,none_,clash⟩
    refine .inr ?_
    cases plain : Plain g.updates with
    | false => rw [plain] at rest; exact .inl ⟨fits,none_,by rw [plain]; exact ⟨clear,funds,rest⟩⟩
    | true =>
      rw [plain] at rest
      have now : Becomes g.updates g.state (g.state.update g.updates) := fun T ks => result_after ..
      refine .inr ⟨g.state.update g.updates,⟨fits,none_,?_⟩,fun ok => rest.2 ⟨(changes_plain plain).mpr now,ok⟩⟩
      unfold Passes
      split
      · next a => simp [a] at some_
      · rw [plain]; exact ⟨clear,funds,now,rest.1⟩
  rcases body_sticks h with h | h
  · exact .inl h
  refine .inr ?_
  rcases Body.Does.or (fun _ _ _ h => ends h) (fun _ _ h => ends h) h with h | h
  · exact .inl h
  · exact .inr (Body.Does.or (fun _ _ _ h => h) (fun _ _ h => h) h)

/-! ### In the words of the source -/

variable {σ : Type} {view : State → σ} {s : State}

/-- A call that gets to the end of the method. `ending` says how it is there. -/
def Method.Meets {σ : Type} (view : State → σ) (p : Core.Spec) (first : Bool) (m : Method) (s : State) (c : Ctx) (args : List Nat)
    (xs : List (Asked σ)) (ending : List Nat → After σ) : Prop :=
  Sized (flat m.inputs) args ∧ (match m.payable with | true => True | false => c.value = 0) ∧
    m.body.Reads view p first c {state := s, env := args} xs ending (ending [])

theorem ends_far {body : Body} {f : Frame} {xs : List Act} {e : List Nat → Rest} {n : Rest} (closed : body.closed p.tables = true)
    (sound : f.Sound p first s) (fair : Fair p xs) (back : ∀ vs f ys, e vs f ys → ys = []) (next : ∀ f ys, n f ys → ys = [])
    (h : body.Does p first c f xs e n) : Far p s xs := by
  refine body_ends (s := s) closed ?_ sound fair h (fun vs g ys _ _ h => back _ _ _ h ▸ far_none) fun g ys _ _ h => next _ _ h ▸ far_none
  rintro x ys here rest y m
  rcases List.mem_cons.mp m with rfl | m
  · exact here
  · exact rest y m

theorem meets_reads {m : Method} {args : List Nat} {xs : List Act} {e : List Nat → Rest} {e' : List Nat → After σ} (w : Setting view p s)
    (closed : m.body.closed p.tables = true) (valid : first = true ∨ Valid p s) (fair : Fair p xs) (all : ∀ vs f ys, e vs f ys → ys = [])
    (same : ∀ vs (g : Frame) ys, g.Kept p.tables s → (e vs g ys ↔ e' vs g (ys.map (Act.seen view))))
    (fits : accepts m.inputs args = true) (pays : c.value = 0 ∨ m.payable = true)
    (h : m.body.Does p first c {state := s, env := args} xs e (e [])) : m.Meets view p first s c args (xs.map (Act.seen view)) e' := by
  have sound : ({state := s, env := args} : Frame).Sound p first s := ⟨⟨.refl _ _,rfl⟩,valid⟩
  have far := ends_far closed sound fair all (all []) h
  refine ⟨accepts_sized.mp fits,?_,(body_reads w closed sound.kept far (fun vs g ys k _ => same vs g ys k) fun g ys k _ => same [] g ys k).mp h⟩
  cases e : m.payable with
  | true => trivial
  | false => exact pays.resolve_right (by simp [e])

/-- `Clash`, `Unsolved` and `Tries` for the entries of the tables. -/
def Clashes (σ : Type) (outputs : List Slot) (vs : List Nat) : After σ := fun f xs =>
  Sized (flat outputs) vs ∧ xs = [] ∧ ¬ Clears f.updates

def Unsure (σ : Type) (p : Core.Spec) (first : Bool) (outputs : List Slot) (vs : List Nat) : After σ := fun f xs =>
  Sized (flat outputs) vs ∧ xs = [] ∧ (match Plain f.updates with
    | true => False
    | false => Clears f.updates ∧ Funded f.updates f.state f.updates ∧
      (∃ t, Beyond p.tables f.state t ∧ Possible p first f.updates f.state t) ∧ ¬ ∃ t, Beyond p.tables f.state t ∧ Finds p first f.updates f.state t)

def Attempts (view : State → σ) (p : Core.Spec) (first : Bool) (outputs : List Slot) (u t : State) (vs : List Nat) : After σ := fun f xs =>
  Sized (flat outputs) vs ∧ xs = [] ∧ Passes first f.state f.updates (Entries f.updates f.state t p.tables ∧ Types t p.tables) ∧ view f.state = view u

/-- What an invariant says about a call from `s` to `t`. -/
def RuleKept (first : Bool) (s t : State) (r : Rule) : Prop := r.Reads t ∧ (match first with | true => True | false => r.Compares s t)

theorem rules_kept {s t : State} (h : ∀ i ∈ p.invariants, RuleKept first s t i.rule) :
    Rules t p.invariants ∧ (first = true ∨ ∀ i ∈ p.invariants, i.rule.Keeps s t) := by
  refine ⟨rules_iff.mpr fun i m => Rule.reads_iff.mpr (h i m).1,?_⟩
  cases first with
  | true => exact .inl rfl
  | false => exact .inr fun i m => Rule.compares_iff.mpr (h i m).2

/-- **No call that the requires allow gets stuck**, if the last updates never clash, the `?` in them always have a best solution, each
invariant holds again, and no place inside the method gets stuck. -/
theorem method_safe {m : Method} {args : List Nat} {xs : List Act} (w : Setting view p s) (closed : m.body.closed p.tables = true)
    (valid : first = true ∨ Valid p s) (fair : Fair p xs)
    (inner : ¬ m.body.Halts p first c {state := s, env := args} xs)
    (clash : ¬ m.Meets view p first s c args (xs.map (Act.seen view)) (Clashes σ m.outputs))
    (unsure : ¬ m.Meets view p first s c args (xs.map (Act.seen view)) (Unsure σ p first m.outputs))
    (keeps : ∀ u t, Beyond p.tables s u → (m.body.shut = true → u = s) →
      m.Meets view p first s c args (xs.map (Act.seen view)) (Attempts view p first m.outputs u t) → ∀ i ∈ p.invariants, RuleKept first u t i.rule) :
    ¬ (m.flow p first s c args).Sticks xs := by
  intro h
  obtain ⟨fits,pays,h⟩ := method_sticks h
  have sound : ({state := s, env := args} : Frame).Sound p first s := ⟨⟨.refl _ _,rfl⟩,valid⟩
  rcases h with h | h | h | h
  · exact inner h
  · exact clash (meets_reads w closed valid fair (fun _ _ _ h => h.2.1)
      (fun vs g ys _ => by simp only [Clash,Clashes,accepts_sized,List.map_eq_nil_iff]) fits pays h)
  · refine unsure (meets_reads w closed valid fair (fun _ _ _ h => h.2.1) (fun vs g ys k => ?_) fits pays h)
    have tidy := k.state.tidy w.names w.tidy
    simp only [Unsolved,Unsure,accepts_sized,List.map_eq_nil_iff]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    cases Plain g.updates with
    | true => exact Iff.rfl
    | false =>
      have some_ : (∃ t, Solution p first g.updates g.state t) ↔ ∃ t, Beyond p.tables g.state t ∧ Possible p first g.updates g.state t :=
        exists_congr fun t => by
          rw [Solution,Possible,changes_entries k.updates,steps_iff]
          constructor
          · rintro ⟨⟨a,far⟩,v,k⟩; exact ⟨far,a,(valid_here w.names far tidy).mp v,k⟩
          · rintro ⟨far,a,v,k⟩; exact ⟨⟨a,far⟩,(valid_here w.names far tidy).mpr v,k⟩
      have best : (∃ t, Best p first g.updates g.state t) ↔ ∃ t, Beyond p.tables g.state t ∧ Finds p first g.updates g.state t := by
        constructor
        · rintro ⟨t,b⟩
          have far := ((changes_entries k.updates).mp b.1.1).2
          exact ⟨t,far,(best_here w.names far tidy k.updates).mp b⟩
        · rintro ⟨t,far,b⟩; exact ⟨t,(best_here w.names far tidy k.updates).mpr b⟩
      simp only [some_,best]
  · obtain ⟨u,h⟩ := h.pull (a := fun u vs f ys => ∃ t, Tries p first m.outputs t vs f ys ∧ Breaks p first f.state t ∧ f.state = u)
      (b := fun u f ys => ∃ t, Tries p first m.outputs t [] f ys ∧ Breaks p first f.state t ∧ f.state = u)
      (fun _ g _ ⟨t,a,b⟩ => ⟨g.state,t,a,b,rfl⟩) fun g _ ⟨t,a,b⟩ => ⟨g.state,t,a,b,rfl⟩
    obtain ⟨t,h⟩ := h.pull (fun _ _ _ h => h) fun _ _ h => h
    -- What is known at the end does not depend on the way there.
    have known : (Beyond p.tables s u ∧ Beyond p.tables s t ∧ Typed p.tables t ∧ Breaks p first u t) ∧ (m.body.shut = true → u = s) := by
      have now (vs : List Nat) (g : Frame) (ys : List Act) (k : g.Kept p.tables s)
          (h' : Tries p first m.outputs t vs g ys ∧ Breaks p first g.state t ∧ g.state = u) :
          Beyond p.tables s u ∧ Beyond p.tables s t ∧ Typed p.tables t ∧ Breaks p first u t := by
        obtain ⟨⟨_,_,q⟩,b,e⟩ := h'
        cases e
        have h := q.out
        exact ⟨k.state,k.state.trans ((becomes_entries k.updates).mp h.1).2,h.2,b⟩
      refine ⟨body_ends (s := s) (P := fun _ => _) closed (fun _ _ _ h => h) sound fair h (fun vs g ys k _ h => now vs g ys k.kept h) fun g ys k _ h => now [] g ys k.kept h,?_⟩
      exact fun shut => h.same shut (fun _ _ _ e h => h.2.2.symm.trans e) fun _ _ e h => h.2.2.symm.trans e
    obtain ⟨⟨su,far,typed,broken⟩,same⟩ := known
    refine broken ?_
    have tidy := far.tidy w.names w.tidy
    have all := rules_kept (keeps u t su same (meets_reads w closed valid fair (fun _ _ _ h => h.1.2.1) (fun vs g ys k => ?_) fits pays h))
    · exact ⟨⟨typed,rules_iff.mp all.1⟩,all.2⟩
    have types : Typed p.tables t ↔ Types t p.tables :=
      ⟨fun h => types_iff.mpr fun x m ks _ => h x m ks,fun h x m ks => by
        by_cases len : ks.length = x.keys.length
        · exact types_iff.mp h x m ks len
        · exact tidy x m ks len⟩
    have entries : Becomes g.updates g.state t ↔ Entries g.updates g.state t p.tables :=
      (becomes_entries k.updates).trans ⟨And.left,fun h => ⟨h,k.state.symm.trans far⟩⟩
    have here : g.state = u ↔ view g.state = view u := ⟨fun h => h ▸ rfl,fun h => (w.same su k.state h.symm).symm⟩
    have bad : (Tries p first m.outputs t vs g ys ∧ Breaks p first g.state t ∧ g.state = u) ↔ (Tries p first m.outputs t vs g ys ∧ g.state = u) :=
      ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.2 ▸ broken,h.2⟩⟩
    rw [bad]
    simp only [Tries,Attempts,accepts_sized,entries,types,here,List.map_eq_nil_iff,and_assoc]

/-! ### For the import -/

/-- No place inside the body can get stuck: no `?` for a number that asks for the only one, and no other method open during a call. -/
def Body.calm : Body → Bool
  | .stop | .ret _ => true
  | .step _ _ s rest => (match s with | .choose .only _ => false | _ => s.during.isEmpty) && rest.calm
  | .branch _ _ yes no rest => yes.calm && no.calm && rest.calm
  | .inline _ _ _ _ body rest => body.calm && rest.calm

theorem calm_halts {body : Body} (h : body.calm = true) {f : Frame} {xs : List Act} : ¬ body.Halts p first c f xs := by
  induction body generalizing f xs with
  | stop | ret => exact id
  | step line names s rest ih =>
    simp only [Body.calm,Bool.and_eq_true] at h
    rintro (x | x)
    · cases s with
      | choose k test => obtain ⟨⟨rfl,_⟩,_⟩ := x; cases h.1
      | call | send => exact x.1.1 (List.isEmpty_iff.mp h.1)
      | _ => exact x
    · obtain ⟨i,_⟩ := x.pull (a := fun i : False => i.elim) fun g ys h' => (ih h.2 h').elim
      exact i
  | branch line test yes no rest iy inn ir =>
    simp only [Body.calm,Bool.and_eq_true] at h
    have side {side : Body} (is : ¬ side.Halts p first c f xs) : ¬ (side.Halts p first c f xs ∨ side.Does p first c f xs (fun _ _ _ => False)
        fun g ys => rest.Halts p first c {g with env := f.env} ys) := by
      rintro (x | x)
      · exact is x
      · obtain ⟨i,_⟩ := x.pull (a := fun i : False => i.elim) (b := fun i : False => i.elim) (fun _ _ _ h => h.elim) fun g ys h' => (ir h.2 h').elim
        exact i
    rintro ⟨v,_,⟨_,x⟩ | ⟨_,x⟩⟩
    · exact side (iy h.1.1) x
    · exact side (inn h.1.2) x
  | inline line name names args body rest ib ir =>
    simp only [Body.calm,Bool.and_eq_true] at h
    rintro ⟨vs,_,x | x⟩
    · exact ib h.1 x
    · obtain ⟨i,_⟩ := x.pull (a := fun i : False => i.elim) (b := fun i : False => i.elim) (fun _ _ _ h' => (ir h.2 h').elim) fun _ _ h' => (ir h.2 h').elim
      exact i

def RulesKept (first : Bool) (s t : State) : List Invariant → Prop
  | [] => True
  | i :: is => RuleKept first s t i.rule ∧ RulesKept first s t is

theorem rulesKept_iff {s t : State} : ∀ {is : List Invariant}, RulesKept first s t is ↔ ∀ i ∈ is, RuleKept first s t i.rule
  | [] => by simp [RulesKept]
  | i :: is => by simp [RulesKept,rulesKept_iff]

/-- No real call of this method gets stuck, from any state that keeps the invariants, whatever others answer. -/
def Method.Quiet (p : Core.Spec) (m : Method) : Prop := m.body.closed p.tables = true → ∀ s c args xs, Valid p s → c.Real → Fair p xs → ¬ (m.flow p false s c args).Sticks xs

/-- `keeps` and the others are for all lists of arguments, `ds` are the calls to others. -/
theorem safe_of {m : Method} (ok : p.closed = true) (same : ∀ t t', Agree t t' p.tables ↔ view t' = view t)
    (inner : ∀ s c args xs, Valid p s → c.Real → Fair p xs → ¬ m.body.Halts p false c {state := s, env := args} xs)
    (clash : ∀ s c args ds, Valid p s → c.Real → ¬ m.Meets view p false s c args ds (Clashes σ m.outputs))
    (unsure : ∀ s c args ds, Valid p s → c.Real → ¬ m.Meets view p false s c args ds (Unsure σ p false m.outputs))
    (keeps : ∀ s c args ds u t, Valid p s → c.Real → (m.body.shut = true → u = s) →
      m.Meets view p false s c args ds (Attempts view p false m.outputs u t) → RulesKept false u t p.invariants) : m.Quiet p :=
  fun closed s c args xs valid real fair => method_safe (closed_setting ok valid.tidy same) closed (.inr valid) fair
    (inner s c args xs valid real fair) (clash s c args _ valid real) (unsure s c args _ valid real)
    fun u t _ is h => rulesKept_iff.mp (keeps s c args _ u t valid real is h)

theorem created_safe (ok : p.closed = true) (same : ∀ t t', Agree t t' p.tables ↔ view t' = view t)
    (inner : ∀ c args xs, c.Real → Fair p xs → ¬ p.creation.body.Halts p true c {state := .empty, env := args} xs)
    (clash : ∀ c args ds, c.Real → ¬ p.creation.Meets view p true .empty c args ds (Clashes σ p.creation.outputs))
    (unsure : ∀ c args ds, c.Real → ¬ p.creation.Meets view p true .empty c args ds (Unsure σ p true p.creation.outputs))
    (keeps : ∀ c args ds u t, c.Real → (p.creation.body.shut = true → u = .empty) →
      p.creation.Meets view p true .empty c args ds (Attempts view p true p.creation.outputs u t) → RulesKept true u t p.invariants) :
    ∀ c args xs, c.Real → Fair p xs → ¬ (p.create c args).Sticks xs := by
  have ok' := ok
  simp only [Spec.closed,Bool.and_eq_true] at ok'
  exact fun c args xs real fair => method_safe (closed_setting ok (tidy_empty ok'.2) same) (closed_method ok (by simp)) (.inl rfl) fair
    (inner c args xs real fair) (clash c args _ real) (unsure c args _ real)
    fun u t _ is h => rulesKept_iff.mp (keeps c args _ u t real is h)

/-- **No allowed call of the contract gets stuck.** Then a history over the source leaves nothing out that the bytecode can do. -/
theorem enter_safe (ok : p.closed = true) (each : ∀ m ∈ p.methods, m.Quiet p) (pay : ∀ m ∈ p.receive, m.Quiet p) :
    ∀ s c i xs, Valid p s → c.Real → Fair p xs → ¬ (p.enter s c i).Sticks xs := by
  intro s c i xs valid real fair h
  cases i with
  | invalid => exact sticks_fail h
  | plain =>
    unfold Spec.enter at h; dsimp only at h
    split at h
    · next m e => exact pay m e (closed_method ok (by simp [e])) s c [] xs valid real fair h
    · exact sticks_fail h
  | method sig args =>
    unfold Spec.enter at h; dsimp only at h
    split at h
    · next m e =>
      have mem := List.mem_of_find?_eq_some e
      exact each m mem (closed_method ok (by simp [mem])) s c args xs valid real fair h
    · exact sticks_fail h

theorem meets_sized {m : Method} {args : List Nat} {ds : List (Asked σ)} {e : List Nat → After σ} (h : m.Meets view p first s c args ds e) :
    Sized (flat m.inputs) args := h.1

/-- A method that calls nobody has the empty list of calls. -/
theorem meets_alone {m : Method} {args : List Nat} {ds : List (Asked σ)} {e : List Nat → After σ} (q : m.body.alone = true)
    (all : ∀ vs f ys, e vs f ys → ys = []) (h : m.Meets view p first s c args ds e) : ds = [] :=
  body_alone q all (all []) h.2.2

theorem meets_none {m : Method} {args : List Nat} {e : List Nat → After σ} {G : Prop} (q : m.body.alone = true)
    (all : ∀ vs f ys, e vs f ys → ys = []) (go : m.Meets view p first s c args [] e → G) {ds : List (Asked σ)}
    (h : m.Meets view p first s c args ds e) : G := by
  cases meets_alone q all h; exact go h

theorem clashes_end {outs : List Slot} : ∀ vs f ys, Clashes σ outs vs f ys → ys = [] := fun _ _ _ h => h.2.1
theorem unsure_end {outs : List Slot} : ∀ vs f ys, Unsure σ p first outs vs f ys → ys = [] := fun _ _ _ h => h.2.1
theorem attempts_end {outs : List Slot} {u t : State} : ∀ vs f ys, Attempts view p first outs u t vs f ys → ys = [] := fun _ _ _ h => h.2.1

theorem of_same {Q : State → Prop} {P : Prop} {s u : State} (is : P) (same : P → u = s) (h : Q s) : Q u := same is ▸ h

/-- No answer breaks an assumption (`assume`). For a contract without assumptions this is always so. -/
def Faithful (xs : List Act) : Prop := ∀ x ∈ xs, x.request.keeps x.reply = true

/-- **No creation and no call that the requires allow gets stuck**, whatever others answer, and no creation asks others, as `Born` has
none that does. Then the histories over the source leave nothing out that the code can do. -/
def Sure (p : Core.Spec) : Prop :=
  (∀ c args xs, c.Real → Fair p xs → Faithful xs → ¬ (p.create c args).Sticks xs) ∧
    (∀ s c i xs, Valid p s → c.Real → Fair p xs → Faithful xs → ¬ (p.enter s c i).Sticks xs) ∧
    ∀ c args xs r, (p.create c args).Goes xs r → xs = []

theorem sure_all (first : ∀ c args xs, c.Real → Fair p xs → ¬ (p.create c args).Sticks xs)
    (later : ∀ s c i xs, Valid p s → c.Real → Fair p xs → ¬ (p.enter s c i).Sticks xs)
    (silent : ∀ c args xs r, (p.create c args).Goes xs r → xs = []) : Sure p :=
  ⟨fun c args xs real fair _ => first c args xs real fair,fun s c i xs valid real fair _ => later s c i xs valid real fair,silent⟩

end Hence.Core.Spec
