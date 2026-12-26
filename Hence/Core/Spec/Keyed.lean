import Hence.Core.Spec.Keys
import Hence.Core.Spec.Explained
import Hence.Core.Exec.Preserve

/-! A specification that passes `Spec.keyed` never gives a value to an entry whose keys are not of the types of its table.
If it also passes `Spec.worded`, no entry with a value has a key that is larger than a word. -/
namespace Hence.Core.Spec
variable {p : Core.Spec} {first : Bool} {c : Ctx}

/-! ### Two checks of all writes -/

/-- `T = x` for a variable `x`. If the call succeeds, `x` is a value of the type of `T`. -/
def Step.stores (p : Core.Spec) : Step → List (Option Nat) → List (Option Nat)
  | .write T _ (.set (.var i)), h => match p.tables.find? (·.name == T) with
    | some t => h.set i t.value.bound
    | none => h
  | _, h => h

/-- Every step passes this check, given the bounds of the variables. The second bounds hold if the call succeeds. -/
def Body.each (p : Core.Spec) (check : List (Option Nat) → List (Option Nat) → Step → Bool) : Body → List (Option Nat) → List (Option Nat) → Bool
  | .stop, _, _ | .ret _, _, _ => true
  | .step _ _ s rest, k, h => check k h s && rest.each p check (k ++ s.tops p.declared k) (s.stores p h ++ s.tops p.declared k)
  | .branch _ _ yes no rest, k, h => yes.each p check k h && no.each p check k h && rest.each p check k h
  | .inline _ _ _ args body rest, k, h =>
    let inner := args.map (·.upper p.declared k)
    let after := (body.bounds p.declared inner).getD []
    body.each p check inner inner && rest.each p check (k ++ after) (h ++ after)

theorem Body.each_keyed (b : Body) : ∀ k h, b.keyed p k = b.each p (fun k _ s => s.keyed p k) k h := by
  induction b with
  | stop | ret => intro _ _; rfl
  | step _ _ _ _ ih => intro k h; rw [Body.keyed,Body.each,ih]
  | branch _ _ _ _ _ iy ino ir => intro k h; rw [Body.keyed,Body.each,iy k h,ino k h,ir k h]
  | inline _ _ _ _ _ _ ib ir => intro k h; simp only [Body.keyed,Body.each]; rw [ib,ir]

/-- The keys of a write are words. -/
def Step.worded (p : Core.Spec) (k h : List (Option Nat)) : Step → Bool
  | .write _ keys _ => keys.all fun e => !e.exceeds p.declared k (2^256) || !e.exceeds p.declared h (2^256)
  | _ => true

/-- The bounds show for every write that its keys are words. A key like `count + 1` can be larger. If the method has stored it
as `count` before, it is a value of that type, or the call fails. -/
def worded (p : Core.Spec) : Bool :=
  p.keyed && (p.creation :: p.methods ++ p.receive.toList).all fun m =>
    m.body.each p (fun k h s => s.worded p k h) (answers m.inputs) (answers m.inputs)

/-- Every entry with a value has words as its keys. -/
def Worded (s : State) : Prop := ∀ T ks, s T ks ≠ 0 → ∀ k ∈ ks, k < 2^256

/-- The state makes sense, and only entries with such keys have a value. -/
def Only (K : String → List Nat → Prop) (p : Core.Spec) (s : State) : Prop := Valid p s ∧ ∀ T ks, s T ks ≠ 0 → K T ks

/-- What a call stores by an assignment has the type of its table. This is so if the call succeeds. -/
private def Settled (p : Core.Spec) (us : List Update) : Prop :=
  ∀ u ∈ us, ∀ v, u.delta = .set v → ∀ t ∈ p.tables, t.name = u.table → t.value.has v = true

private theorem Settled.left {us vs : List Update} (h : Settled p (us ++ vs)) : Settled p us := fun u m => h u (List.mem_append_left _ m)

private theorem commit_settled {s t : State} {us : List Update} (ok : commit p first s us = .ok t) : Settled p us := by
  have of (calm : ¬ us.any (fun u => clash (deltas us u.table u.keys)) = true) {t : State} (sol : Solution p first us s t) : Settled p us := by
    intro u m v e T mem same
    have here : Delta.set v ∈ deltas us u.table u.keys := by
      unfold deltas
      exact List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨m,by simp⟩,e⟩
    have free : clash (deltas us u.table u.keys) = false := by
      cases x : clash (deltas us u.table u.keys) with
      | false => rfl
      | true => exact absurd (List.any_eq_true.mpr ⟨u,m,x⟩) calm
    have only : deltas us u.table u.keys = [.set v] := by
      generalize deltas us u.table u.keys = ds at here free
      have some_ : (assigned ds).isEmpty = false := by
        have : v ∈ assigned ds := List.mem_filterMap.mpr ⟨_,here,rfl⟩
        cases h : assigned ds with
        | nil => rw [h] at this; cases this
        | cons => rfl
      simp only [clash,some_,Bool.not_false,Bool.true_and,bne_eq_false_iff_eq] at free
      obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp free
      rw [List.mem_singleton.mp here]
    have value := sol.1 u.table u.keys
    rw [only] at value
    have value : t u.table u.keys = v := by simpa [solved,result,assigned] using value
    exact value ▸ same ▸ sol.2.1.1 T mem u.keys
  unfold commit at ok
  split at ok
  · next h => rw [h.1]; exact nofun
  split at ok
  · contradiction
  next calm =>
  split at ok
  · contradiction
  split at ok
  · split at ok
    · next e => exact of calm e.choose_spec.1
    · split at ok <;> contradiction
  · dsimp only at ok
    split at ok
    · contradiction
    split at ok
    · next sol => exact of calm sol
    · contradiction

/-- The keys of a write that passes the check are such keys. -/
private def Writes (p : Core.Spec) (c : Ctx) (check : List (Option Nat) → List (Option Nat) → Step → Bool) (K : String → List Nat → Prop) : Prop :=
  ∀ {k h : List (Option Nat)} {f : Frame} {T : String} {keys : List Expr} {change : Change} {ks : List Nat}, check k h (.write T keys change) = true →
    Typed p.tables f.state → Bounded k f.env → Bounded h f.env → f.evalAll c keys = some ks → K T ks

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
private structure Solid (K : String → List Nat → Prop) (p : Core.Spec) (first : Bool) (f : Frame) : Prop where
  sure : first = true ∨ Valid p f.state
  typed : Typed p.tables f.state
  keyed : ∀ T ks, f.state T ks ≠ 0 → K T ks
  fits : Settled p f.updates → ∀ u ∈ f.updates, K u.table u.keys

/-- What is known about the variables of `g`, which comes after `f`. -/
private structure Reaches (p : Core.Spec) (k h : List (Option Nat)) (f g : Frame) : Prop where
  known : Bounded k g.env
  before : Settled p g.updates → Settled p f.updates
  given : Settled p g.updates → Bounded h g.env

private theorem Reaches.append {k h l : List (Option Nat)} {f g : Frame} {vs : List Nat} (n : Reaches p k h f g) (b : Bounded l vs) :
    Reaches p (k ++ l) (h ++ l) f {g with env := g.env ++ vs} := ⟨n.known.append b,n.before,fun s => (n.given s).append b⟩

private theorem Bounded.plain {k : List (Option Nat)} {env : List Nat} (h : Bounded k env) : Bounded (k ++ []) env := by
  rw [List.append_nil]; exact h

private theorem Reaches.plain {k h : List (Option Nat)} {f g : Frame} (n : Reaches p k h f g) : Reaches p (k ++ []) (h ++ []) f g :=
  ⟨n.known.plain,n.before,fun s => (n.given s).plain⟩

variable {K : String → List Nat → Prop} {check : List (Option Nat) → List (Option Nat) → Step → Bool}

private theorem Only.solid {s : State} (h : Only K p s) {env : List Nat} {logs : List Log} :
    Solid K p first {state := s, env, logs} := ⟨.inr h.1,h.1.1,h.2,fun _ => nofun⟩

private theorem Solid.good {f : Frame} (h : Solid K p first f) {t : State} (ok : commit p first f.state f.updates = .ok t) :
    Only K p t := by
  have settled := commit_settled ok
  refine ⟨commit_valid ok h.sure,?_⟩
  have of (sol : Solution p first f.updates f.state t) : ∀ T ks, t T ks ≠ 0 → K T ks := fun T ks some_ => by
    by_cases hit : ∃ u ∈ f.updates, u.table = T ∧ u.keys = ks
    · obtain ⟨u,m,rfl,rfl⟩ := hit
      exact h.fits settled u m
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

private theorem keyed_writes (real : c.Real) :
    Writes p c (fun k _ s => s.keyed p k) fun T ks => ∃ t ∈ p.tables, t.name = T ∧ suits t.keys ks := fun ok typed known _ ev => by
  obtain ⟨t,mem,ok⟩ := List.any_eq_true.mp ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨t,mem,ok.1,narrow_suits real typed known ok.2 ev⟩

private theorem worded_writes (real : c.Real) : Writes p c (fun k h s => s.worded p k h) fun _ ks => ∀ k ∈ ks, k < 2^256 := by
  intro k h f T keys _
  induction keys with
  | nil => intro ks _ _ _ _ ev; simp only [Frame.evalAll,evalAll,Option.some.injEq] at ev; subst ev; simp
  | cons e es ih =>
    intro ks ok typed known given ev
    simp only [Step.worded,List.all_cons,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ok
    simp only [Frame.evalAll,evalAll] at ev
    cases one : e.eval f.state c f.env with
    | none => simp [one] at ev
    | some v =>
      cases more : evalAll f.state c f.env es with
      | none => simp [one,more] at ev
      | some vs =>
        simp only [one,more,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq] at ev
        subst ev
        intro x mem
        rcases List.mem_cons.mp mem with rfl | mem
        · refine Nat.not_le.mp fun big => ?_
          rcases ok.1 with ok | ok
          · rw [Expr.exceeds_of real (.declared typed) known one big] at ok; cases ok
          · rw [Expr.exceeds_of real (.declared typed) given one big] at ok; cases ok
        · exact ih ok.2 typed known given more x mem

private theorem stores_bounded {h : List (Option Nat)} {f : Frame} {T : String} {keys : List Expr} {change : Change} {ks : List Nat} {d : Delta}
    {us : List Update} (given : Bounded h f.env) (value : change.eval f c = some d) (settled : Settled p (us ++ [⟨T,ks,d⟩])) :
    Bounded (Step.stores p (.write T keys change) h) f.env := by
  rcases change with (_ | i | _ | _ | _ | _) | _ | _ | _ <;> try exact given
  rw [Step.stores]
  cases found : p.tables.find? (·.name == T) with
  | none => exact given
  | some t =>
    refine ⟨by rw [List.length_set]; exact given.1,fun j b v hb hv => ?_⟩
    by_cases same : i = j
    · subst same
      have e : d = .set v := by
        simp only [Change.eval,Frame.eval,Expr.eval,hv,Option.map_eq_map,Option.map_some,Option.some.injEq] at value
        exact value.symm
      have small := settled ⟨T,ks,d⟩ (List.mem_append_right _ List.mem_cons_self) v e t (List.mem_of_find?_eq_some found)
        (by simpa using List.find?_some found)
      have : b = t.value.bound := by
        rw [List.getElem?_set] at hb
        simp only [ite_true] at hb
        split at hb <;> cases hb
        rfl
      rw [this]; exact (t.value.has_iff v).mp small
    · rw [List.getElem?_set_ne same] at hb
      exact given.2 j b v hb hv

variable (writes : Writes p c check K)
include writes

private theorem step_holds (real : c.Real) {k h : List (Option Nat)} {f₀ f : Frame} {next : Frame → Flow} (st : Step)
    (ok : check k h st = true) (solid : Solid K p first f) (n : Reaches p k h f₀ f)
    (go : ∀ g, Solid K p first g → Reaches p (k ++ st.tops p.declared k) (st.stores p h ++ st.tops p.declared k) f₀ g → (next g).Holds (Only K p)) :
    (st.run p first c f next).Holds (Only K p) := by
  have low : Low p.declared f.state := .declared solid.typed
  have known := n.known
  cases st with
  | bind e =>
    dsimp only [Step.run]; split
    · next v ev => exact go _ ⟨solid.sure,solid.typed,solid.keyed,solid.fits⟩ (n.append (.one (upper_sound real low known e v ev)))
    · trivial
  | choose _ test =>
    dsimp only [Step.run]; split
    · exact go _ ⟨solid.sure,solid.typed,solid.keyed,solid.fits⟩ (n.append (.one .none))
    · split <;> trivial
  | require test why =>
    dsimp only [Step.run]; split
    · trivial
    · trivial
    · exact go _ solid n.plain
  | write table keys change =>
    dsimp only [Step.run]; split
    · next ks d ev change_ =>
      refine go _ ⟨solid.sure,solid.typed,solid.keyed,fun settled u m => ?_⟩ ⟨known.plain,fun s => n.before s.left,fun settled => .plain ?_⟩
      · rcases List.mem_append.mp m with m | m
        · exact solid.fits settled.left u m
        · cases List.mem_singleton.mp m
          exact writes ok solid.typed known (n.given settled.left) ev
      · exact stores_bounded (n.given settled.left) change_ settled
    · trivial
  | emit event es =>
    dsimp only [Step.run]; split
    · split
      · exact go _ ⟨solid.sure,solid.typed,solid.keyed,solid.fits⟩ ⟨known.plain,n.before,fun s => (n.given s).plain⟩
      · trivial
    · trivial
  | call target sig es value trust during why =>
    dsimp only [Step.run]; split
    · split
      · trivial
      · split
        · intro s a
          cases a with
          | failed => trivial
          | returned rs =>
            dsimp only; split
            · next fits => exact go _ ⟨solid.sure,solid.typed,solid.keyed,solid.fits⟩ (n.append (accepts_bounded fits))
            · trivial
        · split
          · next done_ =>
            have settled := commit_settled done_
            refine ⟨solid.good done_,fun s a good => ?_⟩
            cases a with
            | failed => trivial
            | returned rs =>
              dsimp only; split
              · next fits =>
                exact go _ ⟨.inr good.1,good.1.1,good.2,fun _ => nofun⟩ ⟨known.append (accepts_bounded fits),fun _ => n.before settled,
                  fun _ => (n.given settled).append (accepts_bounded fits)⟩
              · trivial
          · trivial
          · trivial
    · trivial
  | send target value during why =>
    dsimp only [Step.run]; split
    · split
      · trivial
      · split
        · intro s a
          cases a with
          | failed => trivial
          | returned _ => exact go _ solid n.plain
        · split
          · next done_ =>
            have settled := commit_settled done_
            refine ⟨solid.good done_,fun s a good => ?_⟩
            cases a with
            | failed => trivial
            | returned _ =>
              exact go _ ⟨.inr good.1,good.1.1,good.2,fun _ => nofun⟩ ⟨known.plain,fun _ => n.before settled,
                fun _ => (n.given settled).plain⟩
          · trivial
          · trivial
    · trivial
  | create name inputs es value why =>
    dsimp only [Step.run]; split
    · split
      · trivial
      · intro s a
        dsimp only
        split
        · split
          · next small =>
            refine go _ ⟨solid.sure,solid.typed,solid.keyed,solid.fits⟩ (n.append (.one fun m e => ?_))
            cases e; exact small.2
          · trivial
        · trivial
    · trivial

omit writes in
private theorem step_width (b : Caps) (k : List (Option Nat)) (st : Step) : (st.tops b k).length = st.width := by
  cases st <;> simp [Step.tops,Step.width,answers]

private theorem body_holds (real : c.Real) (b : Body) : ∀ {k h : List (Option Nat)} {r : Nat} {f₀ f : Frame}
    {back : List Nat → Frame → Flow} {next : Frame → Flow}, b.formed p k.length r = true → b.each p check k h = true →
    Solid K p first f → Reaches p k h f₀ f →
    (∀ vs g, Solid K p first g → (Settled p g.updates → Settled p f₀.updates) → Within (b.bounds p.declared k) vs → vs.length = r →
      (back vs g).Holds (Only K p)) →
    (b.falls = true → ∀ g, Solid K p first g → (Settled p g.updates → Settled p f₀.updates) → (next g).Holds (Only K p)) →
    (b.run p first c f back next).Holds (Only K p) := by
  induction b with
  | stop => intro _ _ _ _ _ _ _ _ _ solid n _ hn; exact hn rfl _ solid n.before
  | ret es =>
    intro k h r f₀ f back next formed _ solid n hb _
    simp only [Body.formed,Bool.and_eq_true,beq_iff_eq] at formed
    rw [Body.run]
    split
    · next vs ev =>
      exact hb _ _ solid n.before ⟨_,rfl,all_upper real (.declared solid.typed) n.known ev⟩ (by rw [evalAll_length ev,formed.2])
    · trivial
  | step _ _ st rest ih =>
    intro k h r f₀ f back next formed ok solid n hb hn
    simp only [Body.formed,Bool.and_eq_true] at formed
    simp only [Body.each,Bool.and_eq_true] at ok
    rw [Body.run]
    refine step_holds writes real st ok.1 solid n fun g hg n => ?_
    exact ih (by rw [List.length_append,step_width]; exact formed.2) ok.2 hg n hb hn
  | branch _ test yes no rest iy ino ir =>
    intro k h r f₀ f back next formed ok solid n hb hn
    simp only [Body.formed,Bool.and_eq_true] at formed
    obtain ⟨⟨⟨_,fy⟩,fno⟩,fr⟩ := formed
    simp only [Body.each,Bool.and_eq_true] at ok
    have size : ∀ {vs : List Nat}, vs.length = r →
        (∀ x, yes.bounds p.declared k = some x → x.length = vs.length) ∧
        (∀ x, no.bounds p.declared k = some x → x.length = vs.length) ∧
        ∀ x, rest.bounds p.declared k = some x → x.length = vs.length := fun e =>
      ⟨fun x hx => e ▸ bounds_length _ fy hx,fun x hx => e ▸ bounds_length _ fno hx,fun x hx => e ▸ bounds_length _ fr hx⟩
    -- What is known about the variables here is still known after the branches, since these only store more.
    have inner : Reaches p k h f f := ⟨n.known,id,n.given⟩
    have after (falls : (yes.falls || no.falls) = true) (g : Frame) (hg : Solid K p first g) (later : Settled p g.updates → Settled p f.updates) :
        (rest.run p first c {g with env := f.env} back next).Holds (Only K p) :=
      ir fr ok.2 ⟨hg.sure,hg.typed,hg.keyed,hg.fits⟩ (f₀ := f₀) ⟨n.known,fun s => n.before (later s),fun s => n.given (later s)⟩
        (fun vs g' hg' old within len => hb vs g' hg' old (.join (size len).1 (join_length (size len).2.1 (size len).2.2)
          (.inr (.join (size len).2.1 (size len).2.2 (.inr within)))) len)
        fun falls' g' hg' old => hn (by simp only [Body.falls,Bool.and_eq_true]; exact ⟨falls,falls'⟩) g' hg' old
    rw [Body.run]
    split
    · trivial
    · exact ino fno ok.1.2 solid inner (fun vs g hg old within len => hb vs g hg (fun s => n.before (old s)) (.join (size len).1
        (join_length (size len).2.1 (size len).2.2) (.inr (.join (size len).2.1 (size len).2.2 (.inl within)))) len) fun falls => after (by simp [falls])
    · exact iy fy ok.1.1 solid inner (fun vs g hg old within len => hb vs g hg (fun s => n.before (old s)) (.join (size len).1
        (join_length (size len).2.1 (size len).2.2) (.inl within)) len) fun falls => after (by simp [falls])
  | inline _ _ _ args body rest ib ir =>
    intro k h r f₀ f back next formed ok solid n hb hn
    simp only [Body.formed,Bool.and_eq_true] at formed
    obtain ⟨⟨⟨_,fb⟩,whole⟩,fr⟩ := formed
    simp only [Body.each,Bool.and_eq_true] at ok
    rw [Body.run]
    split
    · trivial
    · next us ev =>
      have inner : body.formed p (args.map (·.upper p.declared k)).length body.width = true := by rw [List.length_map]; exact fb
      have after (vs : List Nat) (g : Frame) (hg : Solid K p first g) (later : Settled p g.updates → Settled p f.updates) (len : vs.length = body.width)
          (bounded : Bounded ((body.bounds p.declared (args.map (·.upper p.declared k))).getD []) vs) :
          (rest.run p first c {g with env := f.env ++ vs} back next).Holds (Only K p) :=
        ir (by rw [List.length_append,bounded.1,len]; exact fr) ok.2 ⟨hg.sure,hg.typed,hg.keyed,hg.fits⟩ (f₀ := f₀)
          ⟨n.known.append bounded,fun s => n.before (later s),fun s => (n.given (later s)).append bounded⟩ hb hn
      have start_ := all_upper real (.declared solid.typed) n.known ev
      refine ib inner ok.1 (f₀ := f) (f := {f with env := us}) ⟨solid.sure,solid.typed,solid.keyed,solid.fits⟩ ⟨start_,id,fun _ => start_⟩
        (fun vs g hg old within len => ?_) fun falls g hg old => ?_
      · obtain ⟨ks,e,bounded⟩ := within
        exact after vs g hg old len (by rw [e]; exact bounded)
      · have none_ : body.width = 0 := by simpa [falls] using whole
        refine after [] g hg old none_.symm ?_
        cases e : body.bounds p.declared (args.map (·.upper p.declared k)) with
        | none => exact .nil
        | some ks => rw [List.eq_nil_of_length_eq_zero ((bounds_length _ inner e).trans none_)]; exact .nil

private theorem method_holds {m : Method} (formed : m.formed p = true) (ok : m.body.each p check (answers m.inputs) (answers m.inputs) = true) (real : c.Real)
    {s : State} {args : List Nat} (h : Solid K p first {state := s, env := args}) : (m.flow p first s c args).Holds (Only K p) := by
  simp only [Method.formed,Bool.and_eq_true] at formed
  have ends_ (vs : List Nat) (g : Frame) (hg : Solid K p first g) : (finish p first m.outputs vs g).Holds (Only K p) := by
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
  have start_ : Bounded (answers m.inputs) args := accepts_bounded (by simpa using fits)
  refine body_holds writes real m.body (k := answers m.inputs) (r := (flat m.outputs).length) (f₀ := {state := s, env := args}) ?_ ok h
    ⟨start_,id,fun _ => start_⟩ (fun vs g hg _ _ _ => ends_ vs g hg) fun _ g hg _ => ends_ [] g hg
  rw [answers,List.length_map]; exact formed.1.1

private theorem enter_only (all : ∀ m ∈ p.creation :: p.methods ++ p.receive.toList, m.formed p = true ∧ m.body.each p check (answers m.inputs) (answers m.inputs) = true)
    (real : c.Real) {s : State} (h : Only K p s) (i : Input) : (p.enter s c i).Holds (Only K p) := by
  unfold Spec.enter
  split
  · trivial
  · split
    · next m e => have ⟨x,y⟩ := all m (by simp [e]); exact method_holds writes x y real h.solid
    · trivial
  · split
    · next m e => have ⟨x,y⟩ := all m (by simp [List.mem_of_find?_eq_some e]); exact method_holds writes x y real h.solid
    · trivial

omit writes

private theorem keyed_all (ok : keyed p = true) : (∀ t ∈ p.tables, t.value.has 0 = true) ∧
    ∀ m ∈ p.creation :: p.methods ++ p.receive.toList, m.formed p = true ∧ m.body.each p (fun k _ s => s.keyed p k) (answers m.inputs) (answers m.inputs) = true := by
  simp only [keyed,Bool.and_eq_true,List.all_eq_true,Method.keyed] at ok
  have each (m : Method) := Body.each_keyed (p := p) m.body (answers m.inputs) (answers m.inputs)
  simp only [each] at ok
  refine ⟨ok.1.1.1,fun m mem => ?_⟩
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact ok.1.1.2
    · exact ok.1.2 m mem
  · have := ok.2
    rw [Option.mem_toList.mp mem] at this
    simpa using this

/-- A call keeps the keys within their types. -/
theorem enter_holds (ok : keyed p = true) (real : c.Real) {s : State} (h : Proper p s) (i : Input) :
    (p.enter s c i).Holds (Proper p) := enter_only (keyed_writes real) (keyed_all ok).2 real h i

/-- So does the constructor. -/
theorem create_holds (ok : keyed p = true) (real : c.Real) (args : List Nat) : (p.create c args).Holds (Proper p) :=
  have ⟨zero,all⟩ := keyed_all ok
  have ⟨x,y⟩ := all p.creation (by simp)
  method_holds (keyed_writes real) x y real ⟨.inl rfl,fun t m _ => zero t m,Keyed.empty,fun _ => nofun⟩

private theorem worded_all (small : worded p = true) : ∀ m ∈ p.creation :: p.methods ++ p.receive.toList,
    m.formed p = true ∧ m.body.each p (fun k h s => s.worded p k h) (answers m.inputs) (answers m.inputs) = true :=
  have ⟨ok,small⟩ := (Bool.and_eq_true _ _).mp small
  fun m mem => ⟨((keyed_all ok).2 m mem).1,List.all_eq_true.mp small m mem⟩

/-- A call keeps the keys words. -/
theorem enter_worded (small : worded p = true) (real : c.Real) {s : State} (h : Valid p s) (keys : Worded s) (i : Input) :
    (p.enter s c i).Holds fun t => Valid p t ∧ Worded t := enter_only (worded_writes real) (worded_all small) real ⟨h,keys⟩ i

theorem create_worded (small : worded p = true) (real : c.Real) (args : List Nat) :
    (p.create c args).Holds fun t => Valid p t ∧ Worded t :=
  have ⟨x,y⟩ := worded_all small p.creation (by simp)
  method_holds (worded_writes real) x y real ⟨.inl rfl,fun t m _ => (keyed_all ((Bool.and_eq_true _ _).mp small).1).1 t m,fun _ _ h => absurd rfl h,fun _ => nofun⟩

end Hence.Core.Spec
