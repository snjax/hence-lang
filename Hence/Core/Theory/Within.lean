import Hence.Core.Theory.Itself

/-!
What a group gains from a contract that lets others in while it waits. Then a call is not one step: the group can have paid or
received a part of it when somebody else comes in, and what they do counts as well. `Life.gain_within` is the induction for this.
It has two claims about a state and what the group has gained up to it: `J` holds between the calls, and `K` where others come in.
There only the methods in `during` are open, so the proof looks at no other one for `K`.
-/
namespace Hence.Core.Spec

/-! ### Which methods are open -/

/-- The names in all `during` lists of a body. -/
def Body.lets : Body → List String
  | .stop | .ret _ => []
  | .step _ _ s rest => s.during ++ rest.lets
  | .branch _ _ yes no rest => yes.lets ++ no.lets ++ rest.lets
  | .inline _ _ _ _ body rest => body.lets ++ rest.lets
def openings (p : Core.Spec) : List String := (p.creation :: p.methods ++ p.receive.toList).flatMap (·.body.lets)
/-- The methods that others can call while the contract waits, by the names in `Entered.method`. -/
def doors (p : Core.Spec) : List String :=
  ((p.methods.filter fun m => (openings p).contains m.name).map fun m => (Input.method m.canonical []).name) ++
    if p.receive.any fun m => (openings p).contains m.name then [Input.plain.name] else []

/-- Every window of the flow opens only methods from this list. -/
def Flow.Opens (ms : List String) : Flow → Prop
  | .done _ | .fail _ | .stuck => True
  | .call _ w k => (∀ v, w = some v → v.methods ⊆ ms) ∧ ∀ s a, (k s a).Opens ms

section
variable {p : Core.Spec} {c : Ctx} {first : Bool} {ms : List String}

private theorem finish_opens {outs : List Slot} {vs : List Nat} {f : Frame} : (finish p first outs vs f).Opens ms := by
  unfold finish
  split
  · trivial
  · split <;> trivial

private theorem step_opens {f : Frame} {next : Frame → Flow} (st : Step)
    (sub : st.during ⊆ ms) (ok : ∀ g, (next g).Opens ms) :
    (st.run p first c f next).Opens ms := by
  cases st with
  | call _ _ _ _ _ during _ | send _ _ _ during _ =>
    unfold Step.run
    dsimp only
    repeat' first
      | trivial
      | exact ok _
      | (refine ⟨(by intro v e; cases e; exact sub),fun s a => ?_⟩; dsimp only)
      | (refine ⟨(by intro v e; cases e),fun s a => ?_⟩; dsimp only)
      | split
  | _ =>
    unfold Step.run
    dsimp only
    repeat' first
      | trivial
      | exact ok _
      | (refine ⟨(by intro v e; cases e),fun s a => ?_⟩; dsimp only)
      | split

private theorem body_opens (body : Body) : body.lets ⊆ ms → ∀ {f : Frame} {back : List Nat → Frame → Flow} {next : Frame → Flow},
    (∀ vs g, (back vs g).Opens ms) → (∀ g, (next g).Opens ms) → (body.run p first c f back next).Opens ms := by
  induction body with
  | stop => intro _ f back next _ hn; exact hn _
  | ret es => intro _ f back next hb _; rw [Body.run]; split; exact hb _ _; trivial
  | step _ _ st rest ih =>
    intro sub f back next hb hn
    have ⟨one,more⟩ := List.append_subset.mp sub
    rw [Body.run]; exact step_opens st one fun g => ih more hb hn
  | branch _ test yes no rest iy ino ir =>
    intro sub f back next hb hn
    have ⟨two,more⟩ := List.append_subset.mp sub
    have ⟨y,n⟩ := List.append_subset.mp two
    rw [Body.run]
    split
    · trivial
    · exact ino n hb fun g => ir more hb hn
    · exact iy y hb fun g => ir more hb hn
  | inline _ _ _ args body rest ib ir =>
    intro sub f back next hb hn
    have ⟨one,more⟩ := List.append_subset.mp sub
    rw [Body.run]
    split
    · trivial
    · exact ib one (fun vs g => ir more hb hn) fun g => ir more hb hn

theorem enter_opens (s : State) (i : Input) : (p.enter s c i).Opens (openings p) := by
  have flow (m : Method) (mem : m ∈ p.creation :: p.methods ++ p.receive.toList) (args : List Nat) : (m.flow p false s c args).Opens (openings p) := by
    unfold Method.flow
    split
    · trivial
    split
    · trivial
    exact body_opens m.body (fun _ h => List.mem_flatMap.mpr ⟨m,mem,h⟩) (fun _ _ => finish_opens) fun _ => finish_opens
  unfold Spec.enter
  split
  · trivial
  · split
    next m e => exact flow m (by simp [e]) _
    · trivial
  · split
    next m e => exact flow m (by simp [List.mem_of_find?_eq_some e]) _
    · trivial

theorem entry_opens {d : Doors} {s : State} {i : Input} : (entry p d s c i).Opens (openings p) := by
  cases d with
  | none => exact enter_opens s i
  | some ms =>
    unfold entry Spec.reenter; dsimp only
    split
    · exact enter_opens ..
    · trivial

/-- Who comes in through a window calls one of the open methods. -/
theorem entry_door {s : State} {i : Input} {xs : List Act} {o : Outcome} (sub : ms ⊆ openings p) (h : (entry p (some ms) s c i).Goes xs o) :
    i.name ∈ doors p := by
  unfold entry Spec.reenter at h
  dsimp only at h
  split at h
  · next any =>
    have open_ {m : Method} (at_ : ms.contains m.name = true) : (openings p).contains m.name = true :=
      List.contains_iff_mem.mpr (sub (List.contains_iff_mem.mp at_))
    cases i with
    | invalid => cases any
    | plain =>
      refine List.mem_append_right _ ?_
      cases f : p.receive with
      | none => rw [Spec.found,f] at any; cases any
      | some m =>
        rw [Spec.found,f] at any
        rw [Option.any_some,ite_eq_left (open_ any)]; exact List.mem_singleton_self _
    | method sig args =>
      refine List.mem_append_left _ ?_
      cases f : p.methods.find? (·.canonical == sig) with
      | none => rw [Spec.found,f] at any; cases any
      | some m =>
        rw [Spec.found,f] at any
        have at_ : m.canonical = sig := by simpa using List.find?_some f
        exact List.mem_map.mpr ⟨m,List.mem_filter.mpr ⟨List.mem_of_find?_eq_some f,open_ any⟩,by rw [at_]; rfl⟩
  · exact (goes_fail.mp h).elim
end

/-! ### The induction -/

/-- One call from the first request on, when the group has gained `g` so far: where others come in, `K` holds in the state that they
    find, and it can be used for the state that they leave. `E` holds at the end. -/
def Through {σ : Type} (K E : σ → Int → Prop) (G : Group) (token : Address) (b : σ) : Int → List (Asked σ) → Prop
  | g, [] => E b g
  | g, d :: ds => match d.between with
    | none => Through K E G token b (g + Request.gain G token d.said) ds
    | some q => K q.1 (g + Request.gain G token d.said) ∧ ∀ g', K q.2 g' → Through K E G token b g' ds

/-- What the group has gained in these entries. -/
def total (G : Group) (token : Address) (es : List Entered) : Int := (es.map (Entered.gain G token)).sum

theorem total_append {G : Group} {token : Address} {es fs : List Entered} : total G token (es ++ fs) = total G token es + total G token fs := by
  simp [total]

variable {p : Core.Spec} [M : Model p] {G : Group} {token : Address}

omit M in
/-- The gain as one sum over all entries. -/
theorem Life.gain_total (h : Life p) (n : Nat) (G : Group) (token : Address) :
    h.gainAfter n G token = total (h.outside G) token (h.entries n) := by
  unfold Life.gainAfter Life.entries
  generalize h.calls.drop n = cs
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.flatMap_cons,total_append,← ih]; simp [Spec.gain,Call.gain,total]
omit M in
theorem Life.gain_whole (h : Life p) (G : Group) (token : Address) :
    h.gain G token = -paidIn (h.outside G) token h.creator + total (h.outside G) token (h.calls.flatMap Call.all) := by
  have : Spec.gain (h.outside G) token h.calls = total (h.outside G) token (h.calls.flatMap Call.all) := h.gain_total 0 G token
  unfold Life.gain; omega

section
/-- Each of these methods leads from the claim `E` back to it, and to `K` where others come in. -/
def Carries (p : Core.Spec) [M : Model p] (me : Nat) (G : Group) (token : Address) (P : Ctx → Prop) (K E : M.State → Int → Prop)
    (kind : String → Prop) : Prop :=
  ∀ a c m xs b g, M.Valid a → M.Valid b → c.Real → c.self = me → P c → kind m → M.Step a c m xs b → E a g →
    Through K E G token b (g - paidIn G token c) xs

variable {J K E : M.State → Int → Prop} {P : Ctx → Prop} {me now : Nat} {kind : String → Prop}

omit M in
private theorem pushed {xs ys : List Entered} (h : ∀ e ∈ xs ++ ys, P e.ctx) : (∀ e ∈ xs, P e.ctx) ∧ ∀ e ∈ ys, P e.ctx :=
  ⟨fun e m => h e (List.mem_append_left _ m),fun e m => h e (List.mem_append_right _ m)⟩

/-- One entry, from what `each` says about it and what is known about the calls inside. -/
private theorem one_entry (each : Carries p me G token P K E kind) {s : State} {c : Ctx} {i : Input} {acts : List Act} {es : List Entered} {r : Outcome} {g : Int}
    (inner : ∀ g b, Through K E G token b g (acts.map (Act.seen M.view)) → E b (g + (acts.map fun x => Request.gain G token x.said).sum + total G token es))
    (valid : Valid p s) (real : c.Real) (self : c.self = me) (who : P c) (ok : kind i.name) (fair : Fair p acts)
    (goes : (p.enter s c i).Goes acts r) (start : E (M.view s) g) :
    E (M.view r.state) (g + total G token es + Entered.gain G token ⟨c,i,acts,r⟩) := by
  have far := enter_far M.closed valid fair goes
  have := inner _ _ (each _ _ _ _ _ g (M.valid valid) (M.valid far.1.2) real self who ok (M.stepped valid fair goes) start)
  have e : g - paidIn G token c + (acts.map fun x => Request.gain G token x.said).sum + total G token es =
      g + total G token es + Entered.gain G token ⟨c,i,acts,r⟩ := by
    simp only [Entered.gain,moved,paidIn,List.map_map,Function.comp_def]; omega
  rwa [e] at this

private theorem succeeds_within (inside : Carries p me G token P K K (· ∈ doors p)) {f : Flow} {acts : List Act} {es : List Entered} {r : Outcome} (h : Succeeds p me now f acts es r) :
    f.Opens (openings p) → (∀ e ∈ es, P e.ctx) → (∀ x ∈ acts, ∀ t, x.left = some t → Valid p t) →
      ∀ (E : M.State → Int → Prop) g b, Through K E G token b g (acts.map (Act.seen M.view)) → E b (g + (acts.map fun x => Request.gain G token x.said).sum + total G token es) := by
  induction h using Succeeds.rec (motive_1 := fun _ d s es t _ => (∀ ms, d = some ms → ms ⊆ openings p) → d.isSome = true → (∀ e ∈ es, P e.ctx) →
      Valid p s → ∀ g, K (M.view s) g → K (M.view t) (g + total G token es)) with
  | none _ d s _ _ _ _ g j => simpa [total] using j
  | @call _ d s t acts r xs ys c i real self time _ goes rest inner more sub open_ who valid g j =>
    obtain ⟨ms,rfl⟩ := Option.isSome_iff_exists.mp open_
    have ⟨w1,w2⟩ := pushed who
    have go := entry_goes goes.goes
    have fair : Fair p acts := fun x m t l v => (goes.others (M := M) x m t l v).1
    have far := enter_far M.closed valid fair go
    have one := one_entry inside (inner entry_opens w1 (fun x m t l => (far.2 x m t l).2.2.2) K) valid real self (w2 _ List.mem_cons_self)
      (entry_door (sub ms rfl) goes.goes) fair go j
    have := more sub open_ (fun e m => w2 e (List.mem_cons_of_mem _ m)) far.1.2 _ one
    have e : total G token (xs ++ ⟨c,i,acts,r⟩ :: ys) = total G token xs + Entered.gain G token ⟨c,i,acts,r⟩ + total G token ys := by
      rw [total_append]; simp [total,Int.add_assoc]
    rw [e]; simpa [Int.add_assoc] using this
  | done r => intro _ _ _ E g b t; simpa [Through,total] using t
  | shut s a _ ih =>
    intro op who valid E g b t
    have := ih (op.2 _ _) who (fun x m => valid x (List.mem_cons_of_mem _ m)) E _ _ (show Through K E G token b _ _ from t)
    simpa [Act.seen,Int.add_assoc] using this
  | @window q w k acts xs ys r s a _ _ during ih =>
    intro op who valid E g b t
    have ⟨w1,w2⟩ := pushed who
    obtain ⟨found,left⟩ : K (M.view w.state) (g + Request.gain G token (q,a)) ∧ ∀ g', K (M.view s) g' → Through K E G token b g' _ := t
    have mid := during (fun ms e => by cases e; exact op.1 w rfl) rfl w1 (valid _ List.mem_cons_self _ rfl) _ found
    have := ih (op.2 _ _) w2 (fun x m => valid x (List.mem_cons_of_mem _ m)) E _ _ (left _ mid)
    rw [total_append]
    simp only [List.map_cons,List.sum_cons]
    have e : g + Request.gain G token (q,a) + total G token xs + (acts.map fun x => Request.gain G token x.said).sum + total G token ys =
      g + (Request.gain G token (q,a) + (acts.map fun x => Request.gain G token x.said).sum) + (total G token xs + total G token ys) := by omega
    rwa [e] at this

theorem Run.within (inside : Carries p me G token P K K (· ∈ doors p)) (each : Carries p me G token P K J fun _ => True) {s t : State} {cs : List Call} (h : Run p me s cs t) (valid : Valid p s) (who : ∀ e ∈ cs.flatMap Call.all, P e.ctx) :
    ∀ g, J (M.view s) g → J (M.view t) (g + total G token (cs.flatMap Call.all)) := by
  induction h with
  | nil => intro g j; simpa [total] using j
  | @cons s t c cs fits rest ih =>
    intro g j
    rw [List.flatMap_cons] at who ⊢
    have ⟨w1,w2⟩ := pushed who
    have ⟨w0,w1⟩ := pushed w1
    have fair : Fair p c.acts := fun x m t l v => (fits.goes.others (M := M) x m t l v).1
    have far := enter_far M.closed valid fair fits.goes.goes
    have one := one_entry each (succeeds_within inside fits.goes (enter_opens ..) w0 (fun x m t l => (far.2 x m t l).2.2.2) J) valid fits.real fits.self
      (w1 _ List.mem_cons_self) trivial fair fits.goes.goes j
    have := ih far.1.2 w2 _ one
    rw [total_append,Call.all,total_append]
    simpa [total,Int.add_assoc] using this

end

/-- **The induction for contracts that let others in.** `P` is what is known about every caller, also about those who came in
    while another call was waiting, such as that they are all in the group. -/
theorem Life.gain_within (h : Life p) (G : Group) (token : Address) {J : M.State → Int → Prop} (K : M.State → Int → Prop) (P : Ctx → Prop)
    (who : ∀ e ∈ h.entries, P e.ctx) (starts : ∀ c b, c.Real → c.self = h.me → M.Valid b → M.Created c [] b → J b (-paidIn (h.outside G) token c))
    (inside : Carries p h.me (h.outside G) token P K K (· ∈ doors p)) (each : Carries p h.me (h.outside G) token P K J fun _ => True) : J h.now (h.gain G token) := by
  have := h.run.within inside each h.birth.1 (by simpa [Life.entries] using who) _ (starts _ _ h.born.real h.born.self (M.valid h.birth.1) h.created)
  rw [h.gain_whole]; exact this

/-- The same, with the start of this life. -/
theorem Life.by_within (h : Life p) (G : Group) (token : Address) {J : M.State → Int → Prop} (K : M.State → Int → Prop) (P : Ctx → Prop)
    (who : ∀ e ∈ h.entries, P e.ctx) (starts : ∀ s, h.start = s → M.Valid s → M.Created h.creator [] s → J s (-paidIn (h.outside G) token h.creator))
    (inside : Carries p h.me (h.outside G) token P K K (· ∈ doors p)) (each : Carries p h.me (h.outside G) token P K J fun _ => True) :
    J h.now (h.gain G token) := by
  have := h.run.within inside each h.birth.1 (by simpa [Life.entries] using who) _ (starts _ rfl (M.valid h.birth.1) h.created)
  rw [h.gain_whole]; exact this

/-! ### What a window changes at most

`K` above is a claim about the state that others find. For a contract that writes its books first and moves the coins later no such claim
exists: while the call waits, the books are ahead by an amount that only this call knows. What holds is relative. `D s t n` says how far
`t` can be from `s` if the group has gained `n` in between, and every call keeps it, with all that others do during it. So a window
changes no more than a call does, and this is all that the waiting call has to know. -/

/-- One call from the first request on, when the group has gained `g` in it so far. `K` is a fact about each state, and `D` holds between
    the state that others find and the one that they leave. `E` holds for the gain at the end. -/
def Drifts {σ : Type} (K : σ → Prop) (D : σ → σ → Int → Prop) (E : Int → Prop) (G : Group) (token : Address) : Int → List (Asked σ) → Prop
  | g, [] => E g
  | g, d :: ds => match d.between with
    | none => Drifts K D E G token (g + Request.gain G token d.said) ds
    | some q => K q.1 ∧ ∀ n, K q.2 → D q.1 q.2 n → Drifts K D E G token (g + Request.gain G token d.said + n) ds

/-- Each call keeps `K` and changes no more than `D` allows, if this is so for what others do during it. -/
def CarriesDrift (p : Core.Spec) [M : Model p] (me : Nat) (G : Group) (token : Address) (P : Ctx → Prop) (K : M.State → Prop) (D : M.State → M.State → Int → Prop) : Prop :=
  ∀ a c m xs b, M.Valid a → M.Valid b → c.Real → c.self = me → P c → M.Step a c m xs b → K a →
    Drifts K D (fun n => K b ∧ D a b n) G token (-paidIn G token c) xs

section
variable {K : M.State → Prop} {D : M.State → M.State → Int → Prop} {P : Ctx → Prop} {me now : Nat}

private theorem one_drifts (each : CarriesDrift p me G token P K D) {s : State} {c : Ctx} {i : Input} {acts : List Act} {es : List Entered} {r : Outcome}
    (inner : ∀ E g, Drifts K D E G token g (acts.map (Act.seen M.view)) → E (g + (acts.map fun x => Request.gain G token x.said).sum + total G token es))
    (valid : Valid p s) (real : c.Real) (self : c.self = me) (who : P c) (fair : Fair p acts) (goes : (p.enter s c i).Goes acts r) (start : K (M.view s)) :
    K (M.view r.state) ∧ D (M.view s) (M.view r.state) (total G token es + Entered.gain G token ⟨c,i,acts,r⟩) := by
  have far := enter_far M.closed valid fair goes
  have := inner _ _ (each _ _ _ _ _ (M.valid valid) (M.valid far.1.2) real self who (M.stepped valid fair goes) start)
  have e : -paidIn G token c + (acts.map fun x => Request.gain G token x.said).sum + total G token es =
      total G token es + Entered.gain G token ⟨c,i,acts,r⟩ := by
    simp only [Entered.gain,moved,paidIn,List.map_map,Function.comp_def]; omega
  rwa [e] at this

private theorem succeeds_drifts (refl : ∀ s, D s s 0) (trans : ∀ a b c m n, D a b m → D b c n → D a c (m+n)) (each : CarriesDrift p me G token P K D)
    {f : Flow} {acts : List Act} {es : List Entered} {r : Outcome} (h : Succeeds p me now f acts es r) :
    (∀ e ∈ es, P e.ctx) → (∀ x ∈ acts, ∀ t, x.left = some t → Valid p t) →
      ∀ E g, Drifts K D E G token g (acts.map (Act.seen M.view)) → E (g + (acts.map fun x => Request.gain G token x.said).sum + total G token es) := by
  induction h using Succeeds.rec (motive_1 := fun _ _ s es t _ => (∀ e ∈ es, P e.ctx) → Valid p s → K (M.view s) →
      K (M.view t) ∧ D (M.view s) (M.view t) (total G token es)) with
  | none _ d s _ _ k => exact ⟨k,by simpa [total] using refl _⟩
  | @call _ d s t acts r xs ys c i real self time _ goes rest inner more who valid k =>
    have ⟨w1,w2⟩ := pushed who
    have go := entry_goes goes.goes
    have fair : Fair p acts := fun x m t l v => (goes.others (M := M) x m t l v).1
    have far := enter_far M.closed valid fair go
    have one := one_drifts each (inner w1 (fun x m t l => (far.2 x m t l).2.2.2)) valid real self (w2 _ List.mem_cons_self) fair go k
    have two := more (fun e m => w2 e (List.mem_cons_of_mem _ m)) far.1.2 one.1
    have e : total G token (xs ++ ⟨c,i,acts,r⟩ :: ys) = total G token xs + Entered.gain G token ⟨c,i,acts,r⟩ + total G token ys := by
      rw [total_append]; simp [total,Int.add_assoc]
    rw [e]; exact ⟨two.1,trans _ _ _ _ _ one.2 two.2⟩
  | done r => intro _ _ E g t; simpa [Drifts,total] using t
  | shut s a _ ih =>
    intro who valid E g t
    have := ih who (fun x m => valid x (List.mem_cons_of_mem _ m)) E _ (show Drifts K D E G token _ _ from t)
    simpa [Act.seen,Int.add_assoc] using this
  | @window q w k acts xs ys r s a _ _ during ih =>
    intro who valid E g t
    have ⟨w1,w2⟩ := pushed who
    obtain ⟨found,left⟩ : K (M.view w.state) ∧ ∀ n, K (M.view s) → D (M.view w.state) (M.view s) n → Drifts K D E G token (g + Request.gain G token (q,a) + n) _ := t
    have mid := during w1 (valid _ List.mem_cons_self _ rfl) found
    have := ih w2 (fun x m => valid x (List.mem_cons_of_mem _ m)) E _ (left _ mid.1 mid.2)
    rw [total_append]
    simp only [List.map_cons,List.sum_cons]
    have e : g + Request.gain G token (q,a) + total G token xs + (acts.map fun x => Request.gain G token x.said).sum + total G token ys =
      g + (Request.gain G token (q,a) + (acts.map fun x => Request.gain G token x.said).sum) + (total G token xs + total G token ys) := by omega
    rwa [e] at this

theorem Run.drifts (refl : ∀ s, D s s 0) (trans : ∀ a b c m n, D a b m → D b c n → D a c (m+n)) (each : CarriesDrift p me G token P K D)
    {s t : State} {cs : List Call} (h : Run p me s cs t) (valid : Valid p s) (who : ∀ e ∈ cs.flatMap Call.all, P e.ctx) (start : K (M.view s)) :
    K (M.view t) ∧ D (M.view s) (M.view t) (total G token (cs.flatMap Call.all)) := by
  induction h with
  | nil => exact ⟨start,by simpa [total] using refl _⟩
  | @cons s t c cs fits rest ih =>
    rw [List.flatMap_cons] at who ⊢
    have ⟨w1,w2⟩ := pushed who
    have ⟨w0,w1⟩ := pushed w1
    have fair : Fair p c.acts := fun x m t l v => (fits.goes.others (M := M) x m t l v).1
    have far := enter_far M.closed valid fair fits.goes.goes
    have one := one_drifts each (succeeds_drifts refl trans each fits.goes w0 (fun x m t l => (far.2 x m t l).2.2.2)) valid fits.real fits.self
      (w1 _ List.mem_cons_self) fair fits.goes.goes start
    have two := ih far.1.2 w2 one.1
    have e : total G token (Call.all c ++ cs.flatMap Call.all) = total G token c.inside + Entered.gain G token c.toEntered + total G token (cs.flatMap Call.all) := by
      rw [total_append,Call.all,total_append]; simp [total]
    rw [e]; exact ⟨two.1,trans _ _ _ _ _ one.2 two.2⟩
end

/-- **The induction for contracts that write their books before they move the coins.** `D s t n` is reflexive and adds up, such as
    "`books + n` has not grown". `J` is the statement about the state now and the gain. It follows from what it says about the start and
    from `D`. -/
theorem Life.by_drift (h : Life p) (G : Group) (token : Address) {J : M.State → Int → Prop} (K : M.State → Prop) (D : M.State → M.State → Int → Prop)
    (P : Ctx → Prop) (who : ∀ e ∈ h.entries, P e.ctx) (refl : ∀ s, D s s 0) (trans : ∀ a b c m n, D a b m → D b c n → D a c (m+n))
    (ends : ∀ a b n paid, J a (-paid) → D a b n → J b (n - paid))
    (starts : ∀ s, h.start = s → M.Valid s → M.Created h.creator [] s → J s (-paidIn (h.outside G) token h.creator) ∧ K s)
    (each : CarriesDrift p h.me (h.outside G) token P K D) : J h.now (h.gain G token) := by
  have first := starts _ rfl (M.valid h.birth.1) h.created
  have := (h.run.drifts refl trans each h.birth.1 (by simpa [Life.entries] using who) first.2).2
  rw [h.gain_whole,Int.add_comm,← Int.sub_eq_add_neg]; exact ends _ _ _ _ first.1 this

end Hence.Core.Spec
