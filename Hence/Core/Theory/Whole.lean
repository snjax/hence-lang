import Hence.Core.Theory.Reading

/-!
What is true after every successful call of a contract, whichever method it
was. `enter_cases` splits a call into the methods, and `enter_far` says that only
entries of the tables change and that the invariants hold again. They need a
check of the text of the methods, `Spec.closed`, that is computed. Others can call
the contract while it waits for an answer. `Fair` is what is known about the
states that they leave, and `Lives.lean` proves it for all of them.
-/
namespace Hence.Core.Spec

def _root_.Hence.Core.Spec.closed (p : Spec) : Bool :=
  (p.creation :: p.methods ++ p.receive.toList).all (·.body.closed p.tables) &&
    decide (p.tables.map (·.name)).Nodup && p.tables.all (·.value.has 0)

variable {p : Core.Spec} {first : Bool} {c : Ctx} {s : State}

/-- What others did in between touched only entries of the tables and kept the invariants. -/
def Fair (p : Core.Spec) (xs : List Act) : Prop :=
  ∀ x ∈ xs, ∀ t, x.left = some t → Valid p t → Beyond p.tables t x.state ∧ Valid p x.state

theorem Fair.tail {x : Act} {xs : List Act} (h : Fair p (x :: xs)) : Fair p xs := fun y m => h y (List.mem_cons_of_mem _ m)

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

/-- What holds in the middle of a method. After a call with open methods the state is another one. -/
structure Frame.Sound (p : Core.Spec) (first : Bool) (s : State) (f : Frame) : Prop where
  kept : f.Kept p.tables s
  valid : first = true ∨ Valid p f.state

/-- The states around the call are far enough from nothing: see `Far`. -/
def Act.Far (p : Core.Spec) (s : State) (x : Act) : Prop :=
  ∀ t, x.left = some t → Beyond p.tables s t ∧ Beyond p.tables s x.state ∧ Valid p x.state ∧ Valid p t

theorem answered_ends {P : List Act → Prop} {q : Request} {left : Option State} {xs : List Act} {n : Reply → State → List Act → Prop}
    (push : ∀ x ys, x.Far p s → P ys → P (x :: ys)) (fair : Fair p xs)
    (known : ∀ x : Act, x.left = left → Fair p [x] → x.Far p s) (h : Answered q left xs n)
    (go : ∀ r u ys, (∃ x : Act, x.left = left ∧ x.state = u ∧ Fair p [x]) → Fair p ys → n r u ys → P ys) : P xs := by
  obtain ⟨x,ys,rfl,⟨_,l⟩,h⟩ := h
  have one : Fair p [x] := fun y m => fair y (by simp only [List.mem_singleton] at m; simp [m])
  exact push _ _ (known x l one) (go _ _ _ ⟨x,l,rfl,one⟩ fair.tail h)

theorem step_ends {P : List Act → Prop} {step : Step} {f : Frame} {xs : List Act} {next : Rest} (shut : step.closed p.tables = true)
    (push : ∀ x ys, x.Far p s → P ys → P (x :: ys)) (sound : f.Sound p first s) (fair : Fair p xs) (h : step.Does p first c f xs next)
    (go : ∀ g ys, g.Sound p first s → Fair p ys → next g ys → P ys) : P xs := by
  have none_ : ∀ x : Act, x.left = none → Fair p [x] → x.Far p s := fun x l _ t e => by rw [l] at e; cases e
  have same {vs : List Nat} : (f.bind vs).Sound p first s := ⟨⟨sound.kept.state,sound.kept.updates⟩,sound.valid⟩
  -- Others can come in: the updates are stored before, and the method goes on with the state that they left.
  have window {q : Request} (t : State) (e : commit p first f.state f.updates = .ok t) (n : Reply → Frame → List Act → Prop)
      (h : Answered q (some t) xs fun r u ys => n r {f with state := u, updates := []} ys)
      (go : ∀ {r} ys (g : Frame), g.Sound p first s → Fair p ys → n r g ys → P ys) : P xs := by
    have now := commit_far sound.kept.updates e
    have st := sound.kept.state.trans now.1
    have v := now.2 sound.valid
    have after (x : Act) (l : x.left = some t) (one : Fair p [x]) : Beyond p.tables s x.state ∧ Valid p x.state :=
      have := one x (by simp) t l v
      ⟨st.trans this.1,this.2⟩
    refine answered_ends push fair (fun x l one u e => ?_) h ?_
    · rw [l] at e; cases e; exact ⟨st,(after x l one).1,(after x l one).2,v⟩
    · rintro _ _ ys ⟨x,l,rfl,one⟩ fair h
      exact go _ _ ⟨⟨(after x l one).1,rfl⟩,.inr (after x l one).2⟩ fair h
  cases step with
  | bind e => obtain ⟨v,_,h⟩ := h; exact go _ _ same fair h
  | choose k test => obtain ⟨n,_,h⟩ := h; exact go _ _ same fair h
  | require test why => exact go _ _ sound fair h.2
  | write table keys change =>
    obtain ⟨ks,e,d,_,h⟩ := h
    refine go _ _ ?_ fair h
    refine ⟨⟨sound.kept.state,?_⟩,sound.valid⟩
    have len : ks.length = keys.length := by
      rw [Frame.evalAll,evalAll_vals] at e; rw [e.2,vals_length]
    have old := sound.kept.updates
    simp only [Step.closed] at shut
    simp only [inside,List.all_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at old ⊢
    exact ⟨old,by rw [len]; exact shut⟩
  | emit event es =>
    obtain ⟨vs,_,d,_,_,h⟩ := h
    refine go _ _ ?_ fair h
    exact ⟨⟨sound.kept.state,sound.kept.updates⟩,sound.valid⟩
  | call target sig es value trust during why =>
    obtain ⟨a,_,vs,_,v,_,_,h⟩ := h
    rcases h with ⟨_,h⟩ | ⟨_,t,e,h⟩
    · exact answered_ends push fair none_ h fun _ _ ys _ fair ⟨rs,_,_,h⟩ => go _ _ same fair h
    · refine window t e (fun r g ys => ∃ rs, r = .returned rs ∧ accepts sig.outputs rs = true ∧ next (g.bind rs) ys) h
        fun ys g sound fair ⟨rs,_,_,h⟩ => go (g.bind rs) _ ⟨⟨sound.kept.state,sound.kept.updates⟩,sound.valid⟩ fair h
  | send target value gas during why =>
    obtain ⟨a,_,v,_,_,h⟩ := h
    rcases h with ⟨_,h⟩ | ⟨_,t,e,h⟩
    · exact answered_ends push fair none_ h fun _ _ ys _ fair ⟨_,h⟩ => go _ _ sound fair h
    · exact window t e (fun r g ys => (∃ rs, r = .returned rs) ∧ next g ys) h fun ys g sound fair ⟨_,h⟩ => go _ _ sound fair h
  | create name inputs es value why =>
    obtain ⟨vs,_,v,_,_,h⟩ := h
    exact answered_ends push fair none_ h fun _ _ ys _ fair ⟨a,_,_,h⟩ => go _ _ same fair h

theorem body_ends {P : List Act → Prop} {body : Body} {f : Frame} {xs : List Act} {back : List Nat → Rest} {next : Rest}
    (shut : body.closed p.tables = true) (push : ∀ x ys, x.Far p s → P ys → P (x :: ys)) (sound : f.Sound p first s) (fair : Fair p xs)
    (h : body.Does p first c f xs back next) (b : ∀ vs g ys, g.Sound p first s → Fair p ys → back vs g ys → P ys)
    (n : ∀ g ys, g.Sound p first s → Fair p ys → next g ys → P ys) : P xs := by
  induction body generalizing f xs back next with
  | stop => exact n _ _ sound fair h
  | ret es => obtain ⟨vs,_,h⟩ := h; exact b _ _ _ sound fair h
  | step line names st rest ih =>
    simp only [Body.closed,Bool.and_eq_true] at shut
    exact step_ends shut.1 push sound fair h fun g ys k fair h => ih shut.2 k fair h b n
  | branch line test yes no rest iy inn ir =>
    simp only [Body.closed,Bool.and_eq_true] at shut
    have join : ∀ (g : Frame) ys, g.Sound p first s → Fair p ys → rest.Does p first c {g with env := f.env} ys back next → P ys :=
      fun g ys k fair h => by refine ir shut.2 ?_ fair h b n; exact ⟨⟨k.kept.state,k.kept.updates⟩,k.valid⟩
    obtain ⟨v,_,⟨_,h⟩ | ⟨_,h⟩⟩ := h
    · exact iy shut.1.1 sound fair h b join
    · exact inn shut.1.2 sound fair h b join
  | inline line name names args body rest ib ir =>
    simp only [Body.closed,Bool.and_eq_true] at shut
    have after : ∀ vs (g : Frame) ys, g.Sound p first s → Fair p ys → rest.Does p first c {g with env := f.env ++ vs} ys back next → P ys :=
      fun vs g ys k fair h => by refine ir shut.2 ?_ fair h b n; exact ⟨⟨k.kept.state,k.kept.updates⟩,k.valid⟩
    obtain ⟨vs,_,h⟩ := h
    refine ib shut.1 ?_ fair h after (after [])
    exact ⟨⟨sound.kept.state,sound.kept.updates⟩,sound.valid⟩

/-- What a method leaves: results that fit, a state that differs only in the tables, and states in between that do so too. -/
theorem method_ends {m : Method} {args : List Nat} {xs : List Act} {o : Outcome} (shut : m.body.closed p.tables = true)
    (valid : first = true ∨ Valid p s) (fair : Fair p xs) (h : (m.flow p first s c args).Goes xs o) :
    Sized (flat m.inputs) args ∧ Sized (flat m.outputs) o.values ∧ (Beyond p.tables s o.state ∧ Valid p o.state) ∧ Far p s xs := by
  have h := method_does.mp h
  refine ⟨accepts_sized.mp h.1,?_⟩
  have last (vs : List Nat) (g : Frame) (ys : List Act) (k : g.Sound p first s) (_ : Fair p ys) (h : Finish p first m.outputs o vs g ys) :
      Sized (flat m.outputs) o.values ∧ (Beyond p.tables s o.state ∧ Valid p o.state) ∧ Far p s ys := by
    obtain ⟨a,rfl,b,e,_⟩ := h
    have now := commit_far k.kept.updates b
    exact ⟨accepts_sized.mp (e ▸ a),⟨k.kept.state.trans now.1,now.2 k.valid⟩,fun _ m => by cases m⟩
  refine body_ends (s := s) shut ?_ ⟨⟨.refl _ _,rfl⟩,valid⟩ fair h.2.2 last (last [])
  rintro x ys far ⟨a,b,rest⟩
  refine ⟨a,b,fun y m => ?_⟩
  rcases List.mem_cons.mp m with rfl | m
  · exact far
  · exact rest y m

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

theorem closed_setting {σ : Type} {view : State → σ} (ok : p.closed = true) (tidy : Tidy p.tables s)
    (same : ∀ t t', Agree t t' p.tables ↔ view t' = view t) : Setting view p s := by
  simp only [Spec.closed,Bool.and_eq_true] at ok
  exact ⟨of_decide_eq_true ok.1.2,tidy,fun h => (same _ _).mpr h.symm⟩

/-- The plain name of the method in a call, without the types, and `receive` for a plain payment. -/
def Input.name : Input → String
  | .method sig _ => (sig.takeWhile (· ≠ '(')).toString
  | _ => "receive"

def Input.args : Input → List Nat
  | .method _ args => args
  | _ => []

/-- What `Input.name` says about a call of this method. -/
def Method.called (m : Method) : String := Input.name (.method m.canonical [])

theorem called_case {Q : String → Prop} {a n : String} (h : a = n) (x : Q n) : Q a := h ▸ x

/-- Every successful call is one of a method, or a plain payment. -/
theorem enter_method {i : Input} {xs : List Act} {o : Outcome} {P : Prop} (h : (p.enter s c i).Goes xs o)
    (go : ∀ m ∈ p.creation :: p.methods ++ p.receive.toList, ∀ args,
      (m ∈ p.methods ∧ m.called = i.name ∨ (m ∈ p.receive ∧ args = []) ∧ "receive" = i.name) →
      args = i.args → (m.flow p false s c args).Goes xs o → P) : P := by
  cases i with
  | invalid => exact (goes_fail.mp h).elim
  | plain =>
    unfold Spec.enter at h; dsimp only at h
    split at h
    · next m e => exact go m (by simp [e]) [] (.inr ⟨⟨e,rfl⟩,rfl⟩) rfl h
    · exact (goes_fail.mp h).elim
  | method sig args =>
    unfold Spec.enter at h; dsimp only at h
    split at h
    · next m e =>
      have mem := List.mem_of_find?_eq_some e
      have same : m.canonical = sig := by simpa using List.find?_some e
      exact go m (by simp [mem]) args (.inl ⟨mem,by rw [← same]; rfl⟩) rfl h
    · exact (goes_fail.mp h).elim

/-- Only entries of the tables change, and the invariants hold again. -/
theorem enter_far {i : Input} {xs : List Act} {o : Outcome} (ok : p.closed = true) (valid : Valid p s) (fair : Fair p xs)
    (h : (p.enter s c i).Goes xs o) : (Beyond p.tables s o.state ∧ Valid p o.state) ∧ Far p s xs :=
  enter_method h fun _ mem _ _ _ h => (method_ends (closed_method ok mem) (.inr valid) fair h).2.2

theorem create_far {args : List Nat} {xs : List Act} {o : Outcome} (ok : p.closed = true) (fair : Fair p xs)
    (h : (p.create c args).Goes xs o) : (Beyond p.tables .empty o.state ∧ Valid p o.state) ∧ Far p .empty xs :=
  (method_ends (closed_method ok (by simp)) (.inl rfl) fair h).2.2

section
variable {σ : Type} {view : State → σ} (same : ∀ t t', Agree t t' p.tables ↔ view t' = view t)
include same

/-- The method that was called, with its name and its reading. -/
theorem enter_answers {i : Input} {xs : List Act} {o : Outcome} {P : String → List Nat → Prop} (ok : p.closed = true) (valid : Valid p s) (fair : Fair p xs)
    (h : (p.enter s c i).Goes xs o)
    (each : ∀ m ∈ p.methods, ∀ args, m.Reads view p false s c args (xs.map (Act.seen view)) o → Sized (flat m.inputs) args →
      Sized (flat m.outputs) o.values → P m.called args)
    (pay : ∀ m ∈ p.receive, m.Reads view p false s c [] (xs.map (Act.seen view)) o → Sized (flat m.outputs) o.values → P "receive" []) : P i.name i.args := by
  refine enter_method h fun m mem args which given h => ?_
  have shut := closed_method ok mem
  obtain ⟨ins,outs,⟨last,_⟩,far⟩ := method_ends shut (.inr valid) fair h
  have h := (method_reads (closed_setting ok valid.tidy same) shut far last).mp h
  rcases which with ⟨m',e⟩ | ⟨⟨m',rfl⟩,e⟩
  · exact e ▸ given ▸ each m m' args h ins outs
  · exact e ▸ given ▸ pay m m' h outs

theorem enter_cases {i : Input} {xs : List Act} {o : Outcome} {P : String → Prop} (ok : p.closed = true) (valid : Valid p s) (fair : Fair p xs)
    (h : (p.enter s c i).Goes xs o)
    (each : ∀ m ∈ p.methods, ∀ args, m.Reads view p false s c args (xs.map (Act.seen view)) o → Sized (flat m.inputs) args →
      Sized (flat m.outputs) o.values → P m.called)
    (pay : ∀ m ∈ p.receive, m.Reads view p false s c [] (xs.map (Act.seen view)) o → Sized (flat m.outputs) o.values → P "receive") : P i.name :=
  enter_answers same (P := fun n _ => P n) ok valid fair h each pay

theorem create_cases {args : List Nat} {xs : List Act} {o : Outcome} (ok : p.closed = true) (fair : Fair p xs)
    (h : (p.create c args).Goes xs o) : p.creation.Reads view p true .empty c args (xs.map (Act.seen view)) o ∧
      Sized (flat p.creation.inputs) args ∧ Sized (flat p.creation.outputs) o.values := by
  have shut := closed_method ok (m := p.creation) (by simp)
  obtain ⟨ins,outs,⟨last,_⟩,far⟩ := method_ends shut (.inl rfl) fair h
  have ok' := ok
  simp only [Spec.closed,Bool.and_eq_true] at ok'
  exact ⟨(method_reads (closed_setting ok (tidy_empty ok'.2) same) shut far last).mp h,ins,outs⟩

/-! What the relation of a method means. -/

theorem named_iff {m : Method} {sig : String} {args : List Nat} {xs : List Act} {o : Outcome} (ok : p.closed = true) (h : names p sig m = true)
    (tidy : Tidy p.tables s) (last : Beyond p.tables s o.state) (far : Far p s xs) :
    (p.enter s c (.method sig args)).Goes xs o ↔ m.Reads view p false s c args (xs.map (Act.seen view)) o := by
  have mem := List.mem_of_find?_eq_some (of_decide_eq_true h)
  rw [enter_named h]
  exact method_reads (closed_setting ok tidy same) (closed_method ok (by simp [mem])) far last

theorem plain_iff {m : Method} {xs : List Act} {o : Outcome} (ok : p.closed = true) (h : p.receive = some m)
    (tidy : Tidy p.tables s) (last : Beyond p.tables s o.state) (far : Far p s xs) :
    (p.enter s c .plain).Goes xs o ↔ m.Reads view p false s c [] (xs.map (Act.seen view)) o := by
  rw [enter_plain h]
  exact method_reads (closed_setting ok tidy same) (closed_method ok (by simp [h])) far last

theorem created_iff {args : List Nat} {xs : List Act} {o : Outcome} (ok : p.closed = true) (tidy : Tidy p.tables .empty)
    (last : Beyond p.tables .empty o.state) (far : Far p .empty xs) :
    (p.create c args).Goes xs o ↔ p.creation.Reads view p true .empty c args (xs.map (Act.seen view)) o :=
  method_reads (closed_setting ok tidy same) (closed_method ok (by simp)) far last

end

theorem far_none : Far p s [] := fun _ m => by cases m

theorem each_nil {Φ : Method → Prop} : ∀ m ∈ ([] : List Method), Φ m := by simp
theorem each_cons {Φ : Method → Prop} {m : Method} {ms : List Method} (h : Φ m) (rest : ∀ m ∈ ms, Φ m) : ∀ x ∈ m :: ms, Φ x :=
  List.forall_mem_cons.mpr ⟨h,rest⟩
theorem each_none {Φ : Method → Prop} : ∀ m ∈ (none : Option Method), Φ m := by simp
theorem each_some {Φ : Method → Prop} {m : Method} (h : Φ m) : ∀ x ∈ some m, Φ x := by simpa using h

/-- The relation of a method that calls nobody does not mention the calls. -/
theorem alone_case {σ : Type} {view : State → σ} {m : Method} (q : m.body.alone = true) {args : List Nat} {ds : List (Asked σ)} {o : Outcome}
    {P : List (Asked σ) → Prop} (h : m.Reads view p first s c args ds o) (go : m.Reads view p first s c args [] o → P []) : P ds := by
  cases method_alone q h; exact go h

end Hence.Core.Spec
