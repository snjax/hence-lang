import Hence.Core.Spec.Keys
import Hence.Core.Spec.Explained
import Hence.Core.Exec.Preserve

/-! A specification that passes `Spec.keyed` never gives a value to an entry whose keys are not of the types of its table. -/
namespace Hence.Core.Spec
variable {p : Core.Spec} {first : Bool} {c : Ctx}

/-- Every state that the flow commits is in `V`, if every call that leaves a window open returns in `V`. The states that others
see in such a window belong to them. -/
def Flow.Holds (V : State → Prop) : Flow → Prop
  | .done r => V r.state
  | .fail _ | .stuck => True
  | .call _ none k => ∀ s a, (k s a).Holds V
  | .call _ (some w) k => V w.state ∧ ∀ s a, V s → (k s a).Holds V

/-- The state makes sense, and its keys have the types of the source. -/
def Proper (p : Core.Spec) (s : State) : Prop := Valid p s ∧ Keyed p s

/-- What is known in the middle of a method. -/
private structure Solid (p : Core.Spec) (first : Bool) (f : Frame) : Prop where
  sure : first = true ∨ Valid p f.state
  typed : Typed p.tables f.state
  keyed : Keyed p f.state
  fits : ∀ u ∈ f.updates, ∃ t ∈ p.tables, t.name = u.table ∧ suits t.keys u.keys

private theorem Proper.solid {s : State} (h : Proper p s) {env : List Nat} {logs : List Log} :
    Solid p first {state := s, env, logs} := ⟨.inr h.1,h.1.1,h.2,nofun⟩

private theorem Solid.good {f : Frame} (h : Solid p first f) {t : State} (ok : commit p first f.state f.updates = .ok t) :
    Proper p t := by
  refine ⟨commit_valid ok h.sure,?_⟩
  have of (sol : Solution p first f.updates f.state t) : Keyed p t := fun T ks some_ => by
    by_cases hit : ∃ u ∈ f.updates, u.table = T ∧ u.keys = ks
    · obtain ⟨u,m,rfl,rfl⟩ := hit
      exact h.fits u m
    · have none_ : deltas f.updates T ks = [] := by
        unfold deltas
        rw [List.map_eq_nil_iff,List.filter_eq_nil_iff]
        intro u m
        simp only [Bool.and_eq_true,beq_iff_eq,not_and]
        exact fun a b => hit ⟨u,m,a,b⟩
      have := sol.1 T ks
      rw [none_] at this
      have still : t T ks = f.state T ks := by simpa [solved,result,assigned,debits,credits] using this
      exact h.keyed T ks (still ▸ some_)
  unfold commit at ok
  split at ok
  · cases ok; exact h.keyed
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · split at ok
    · next e => cases ok; exact of e.choose_spec.1
    · split at ok <;> contradiction
  · dsimp only at ok
    split at ok
    · contradiction
    split at ok
    · next sol => cases ok; exact of sol
    · contradiction

private theorem narrow_suits (real : c.Real) {f : Frame} {k : List (Option Nat)} (typed : Typed p.tables f.state) (known : Bounded k f.env) :
    ∀ {ts : List Ty} {es : List Expr} {ks : List Nat}, narrow p.declared k ts es = true → f.evalAll c es = some ks → suits ts ks
  | [], [], ks, _, ev => by simp only [Frame.evalAll,evalAll,Option.some.injEq] at ev; subst ev; trivial
  | t :: ts, e :: es, ks, ok, ev => by
    simp only [narrow,Bool.and_eq_true,Bool.or_eq_true] at ok
    simp only [Frame.evalAll,evalAll] at ev
    cases one : e.eval f.state c f.env with
    | none => simp [one] at ev
    | some v =>
      cases more : evalAll f.state c f.env es with
      | none => simp [one,more] at ev
      | some vs =>
        simp only [one,more,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq] at ev
        subst ev
        refine ⟨ok.1.imp_right fun small => ?_,narrow_suits real typed known ok.2 more⟩
        refine (t.has_iff v).mpr fun n bound => ?_
        rw [bound,Option.all_some,Bool.not_eq_true'] at small
        refine Nat.not_le.mp fun big => ?_
        rw [Expr.exceeds_of real (.declared typed) known one big] at small
        contradiction

private theorem step_holds (real : c.Real) {k : List (Option Nat)} {f : Frame} {next : Frame → Flow} (st : Step)
    (ok : st.keyed p k = true) (h : Solid p first f) (known : Bounded k f.env)
    (go : ∀ g, Solid p first g → Bounded (k ++ st.tops p.declared k) g.env → (next g).Holds (Proper p)) :
    (st.run p first c f next).Holds (Proper p) := by
  have low : Low p.declared f.state := .declared h.typed
  have same (g : Frame) (e : Bounded k g.env) : Bounded (k ++ []) g.env := by rw [List.append_nil]; exact e
  cases st with
  | bind e =>
    dsimp only [Step.run]; split
    · next v ev => exact go _ ⟨h.sure,h.typed,h.keyed,h.fits⟩ (known.append (.one (upper_sound real low known e v ev)))
    · trivial
  | choose _ test =>
    dsimp only [Step.run]; split
    · exact go _ ⟨h.sure,h.typed,h.keyed,h.fits⟩ (known.append (.one .none))
    · split <;> trivial
  | require test why =>
    dsimp only [Step.run]; split
    · trivial
    · trivial
    · exact go _ h (same _ known)
  | write table keys change =>
    dsimp only [Step.run]; split
    · next ks d ev _ =>
      refine go _ ⟨h.sure,h.typed,h.keyed,fun u m => ?_⟩ (same _ known)
      rcases List.mem_append.mp m with m | m
      · exact h.fits u m
      · cases List.mem_singleton.mp m
        obtain ⟨t,mem,ok⟩ := List.any_eq_true.mp ok
        simp only [Bool.and_eq_true,beq_iff_eq] at ok
        exact ⟨t,mem,ok.1,narrow_suits real h.typed known ok.2 ev⟩
    · trivial
  | emit event es =>
    dsimp only [Step.run]; split
    · split
      · exact go _ ⟨h.sure,h.typed,h.keyed,h.fits⟩ (same _ known)
      · trivial
    · trivial
  | call target sig es value trust during =>
    dsimp only [Step.run]; split
    · split
      · trivial
      · split
        · intro s a
          cases a with
          | failed => trivial
          | returned rs =>
            dsimp only; split
            · next fits => exact go _ ⟨h.sure,h.typed,h.keyed,h.fits⟩ (known.append (accepts_bounded fits))
            · trivial
        · split
          · next done_ =>
            refine ⟨h.good done_,fun s a good => ?_⟩
            cases a with
            | failed => trivial
            | returned rs =>
              dsimp only; split
              · next fits => exact go _ ⟨.inr good.1,good.1.1,good.2,nofun⟩ (known.append (accepts_bounded fits))
              · trivial
          · trivial
          · trivial
    · trivial
  | send target value =>
    dsimp only [Step.run]; split
    · split
      · trivial
      · intro s a
        cases a with
        | failed => trivial
        | returned _ => exact go _ h (same _ known)
    · trivial
  | create name inputs es value =>
    dsimp only [Step.run]; split
    · split
      · trivial
      · intro s a
        dsimp only
        split
        · split
          · next small =>
            refine go _ ⟨h.sure,h.typed,h.keyed,h.fits⟩ (known.append (.one fun n e => ?_))
            cases e; exact small.2
          · trivial
        · trivial
    · trivial

private theorem step_width (b : Caps) (k : List (Option Nat)) (st : Step) : (st.tops b k).length = st.width := by
  cases st <;> simp [Step.tops,Step.width,answers]

private theorem body_holds (real : c.Real) (b : Body) : ∀ {k : List (Option Nat)} {r : Nat} {f : Frame}
    {back : List Nat → Frame → Flow} {next : Frame → Flow}, b.formed p k.length r = true → b.keyed p k = true →
    Solid p first f → Bounded k f.env →
    (∀ vs g, Solid p first g → Within (b.bounds p.declared k) vs → vs.length = r → (back vs g).Holds (Proper p)) →
    (b.falls = true → ∀ g, Solid p first g → (next g).Holds (Proper p)) →
    (b.run p first c f back next).Holds (Proper p) := by
  induction b with
  | stop => intro _ _ _ _ _ _ _ h _ _ hn; exact hn rfl _ h
  | ret es =>
    intro k r f back next formed _ h known hb _
    simp only [Body.formed,Bool.and_eq_true,beq_iff_eq] at formed
    rw [Body.run]
    split
    · next vs ev =>
      exact hb _ _ h ⟨_,rfl,all_upper real (.declared h.typed) known ev⟩ (by rw [evalAll_length ev,formed.2])
    · trivial
  | step _ _ st rest ih =>
    intro k r f back next formed ok h known hb hn
    simp only [Body.formed,Bool.and_eq_true] at formed
    simp only [Body.keyed,Bool.and_eq_true] at ok
    rw [Body.run]
    refine step_holds real st ok.1 h known fun g hg bounded => ?_
    exact ih (by rw [List.length_append,step_width]; exact formed.2) ok.2 hg bounded hb hn
  | branch _ test yes no rest iy ino ir =>
    intro k r f back next formed ok h known hb hn
    simp only [Body.formed,Bool.and_eq_true] at formed
    obtain ⟨⟨⟨_,fy⟩,fno⟩,fr⟩ := formed
    simp only [Body.keyed,Bool.and_eq_true] at ok
    have size : ∀ {vs : List Nat}, vs.length = r →
        (∀ x, yes.bounds p.declared k = some x → x.length = vs.length) ∧
        (∀ x, no.bounds p.declared k = some x → x.length = vs.length) ∧
        ∀ x, rest.bounds p.declared k = some x → x.length = vs.length := fun e =>
      ⟨fun x hx => e ▸ bounds_length _ fy hx,fun x hx => e ▸ bounds_length _ fno hx,fun x hx => e ▸ bounds_length _ fr hx⟩
    have after (falls : (yes.falls || no.falls) = true) (g : Frame) (hg : Solid p first g) :
        (rest.run p first c {g with env := f.env} back next).Holds (Proper p) :=
      ir fr ok.2 ⟨hg.sure,hg.typed,hg.keyed,hg.fits⟩ known
        (fun vs g' hg' within len => hb vs g' hg' (.join (size len).1 (join_length (size len).2.1 (size len).2.2)
          (.inr (.join (size len).2.1 (size len).2.2 (.inr within)))) len)
        fun falls' g' hg' => hn (by simp only [Body.falls,Bool.and_eq_true]; exact ⟨falls,falls'⟩) g' hg'
    rw [Body.run]
    split
    · trivial
    · exact ino fno ok.1.2 h known (fun vs g hg within len => hb vs g hg (.join (size len).1 (join_length (size len).2.1 (size len).2.2)
        (.inr (.join (size len).2.1 (size len).2.2 (.inl within)))) len) fun falls => after (by simp [falls])
    · exact iy fy ok.1.1 h known (fun vs g hg within len => hb vs g hg (.join (size len).1 (join_length (size len).2.1 (size len).2.2)
        (.inl within)) len) fun falls => after (by simp [falls])
  | inline _ _ _ args body rest ib ir =>
    intro k r f back next formed ok h known hb hn
    simp only [Body.formed,Bool.and_eq_true] at formed
    obtain ⟨⟨⟨_,fb⟩,whole⟩,fr⟩ := formed
    simp only [Body.keyed,Bool.and_eq_true] at ok
    rw [Body.run]
    split
    · trivial
    · next us ev =>
      have inner : body.formed p (args.map (·.upper p.declared k)).length body.width = true := by rw [List.length_map]; exact fb
      have after (vs : List Nat) (g : Frame) (hg : Solid p first g) (len : vs.length = body.width)
          (bounded : Bounded ((body.bounds p.declared (args.map (·.upper p.declared k))).getD []) vs) :
          (rest.run p first c {g with env := f.env ++ vs} back next).Holds (Proper p) :=
        ir (by rw [List.length_append,bounded.1,len]; exact fr) ok.2 ⟨hg.sure,hg.typed,hg.keyed,hg.fits⟩ (known.append bounded) hb hn
      refine ib inner ok.1 (f := {f with env := us}) ⟨h.sure,h.typed,h.keyed,h.fits⟩ (all_upper real (.declared h.typed) known ev)
        (fun vs g hg within len => ?_) fun falls g hg => ?_
      · obtain ⟨ks,e,bounded⟩ := within
        exact after vs g hg len (by rw [e]; exact bounded)
      · have none_ : body.width = 0 := by simpa [falls] using whole
        refine after [] g hg none_.symm ?_
        cases e : body.bounds p.declared (args.map (·.upper p.declared k)) with
        | none => exact .nil
        | some ks => rw [List.eq_nil_of_length_eq_zero ((bounds_length _ inner e).trans none_)]; exact .nil

private theorem method_holds {m : Method} (ok : m.keyed p = true) (real : c.Real) {s : State} {args : List Nat}
    (h : Solid p first {state := s, env := args}) : (m.flow p first s c args).Holds (Proper p) := by
  simp only [Method.keyed,Method.formed,Bool.and_eq_true] at ok
  have ends_ (vs : List Nat) (g : Frame) (hg : Solid p first g) : (finish p first m.outputs vs g).Holds (Proper p) := by
    unfold finish
    split
    · trivial
    split
    · next e => exact hg.good e
    · trivial
    · trivial
  unfold Method.flow
  split
  · trivial
  next fits =>
  split
  · trivial
  refine body_holds real m.body (k := answers m.inputs) (r := (flat m.outputs).length) ?_ ok.2 h (accepts_bounded (by simpa using fits))
    (fun vs g hg _ _ => ends_ vs g hg) fun _ => ends_ []
  rw [answers,List.length_map]; exact ok.1.1.1

/-- A call keeps the keys within their types. -/
theorem enter_holds (ok : keyed p = true) (real : c.Real) {s : State} (h : Proper p s) (i : Input) :
    (p.enter s c i).Holds (Proper p) := by
  simp only [keyed,Bool.and_eq_true,List.all_eq_true] at ok
  unfold Spec.enter
  split
  · trivial
  · split
    · next m e => exact method_holds (by have := ok.2; rw [e] at this; exact this) real h.solid
    · trivial
  · split
    · next m e => exact method_holds (ok.1.2 m (List.mem_of_find?_eq_some e)) real h.solid
    · trivial

/-- So does the constructor. -/
theorem create_holds (ok : keyed p = true) (real : c.Real) (args : List Nat) : (p.create c args).Holds (Proper p) := by
  simp only [keyed,Bool.and_eq_true,List.all_eq_true] at ok
  exact method_holds ok.1.1.2 real ⟨.inl rfl,fun t m _ => ok.1.1.1 t m,.empty,nofun⟩

end Hence.Core.Spec
