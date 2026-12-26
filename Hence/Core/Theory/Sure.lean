import Hence.Core.Theory.Silent
import Hence.Core.Spec.Property

/-!
From a proof about the source without its invariants to one about the source. `loose p` is the source without them, and `ruled p` are
the same rules as claims. The provers of the engine show `Fulfils (loose p) (ruled p)`: whatever the requires allow, the rules hold
afterwards. All rules are left out together, since two false ones can cover each other. Then no call of `p` is stuck at an invariant.

What else can get stuck does so without the invariants too: two updates of one entry of which one is an assignment, and a `?` for a
number that asks for the only solution and has several. So this is `Free p`, an obligation of its own. A `?` in the state is left out
here, as the invariants say what it means.
-/
namespace Hence.Core.Spec

def loose (p : Core.Spec) : Core.Spec := {p with invariants := []}
def ruled (p : Core.Spec) : List Claim := p.invariants.map fun i => {line := i.line, rule := i.rule}

/-- No `?` in the state. -/
def Step.known : Step → Bool
  | .write _ _ (.solve _) => false
  | _ => true
def Body.known : Body → Bool
  | .stop | .ret _ => true
  | .step _ _ s rest => s.known && rest.known
  | .branch _ _ yes no rest => yes.known && no.known && rest.known
  | .inline _ _ _ _ body rest => body.known && rest.known
/-- Neither such a `?` nor a constructor that asks others. -/
def known (p : Core.Spec) : Bool := (p.creation :: p.methods ++ p.receive.toList).all (·.body.known) && p.creation.body.refused.isEmpty

/-- Each `nondecreasing` has a value in every valid state. If a call writes only the old values, `Fulfils` says nothing about it. -/
def Steady (p : Core.Spec) : Prop := ∀ s, Valid p s → ∀ i ∈ p.invariants, i.rule.Keeps s s

variable {p : Core.Spec} {first : Bool} {c : Ctx} {entry : String}

theorem claimed_valid {s : State} : Valid (loose p) s ∧ Claimed (ruled p) s ↔ Valid p s := by
  simp only [Valid,loose,Claimed,ruled,List.not_mem_nil,false_implies,implies_true,and_true,List.forall_mem_map]

/-- What `Fulfils` says about one stored state. -/
def Settled (p : Core.Spec) (first : Bool) (entry : String) (s t : State) : Prop := first = true ∨ Kept (ruled p) entry s t

theorem commit_settled {s : State} {us : List Update} (plain : Plain us = true) (steady : Steady p) (valid : first = true ∨ Valid p s)
    (h : commit p first s us = .stuck) :
    commit (loose p) first s us = .stuck ∨ ∃ t, commit (loose p) first s us = .ok t ∧ ¬ (Valid p t ∧ Settled p first entry s t) := by
  obtain ⟨some_,clash | ⟨clear,funds,rest⟩⟩ := commit_stuck h
  · refine .inl ?_
    have no : ¬ (us = [] ∧ first = false) := fun x => by rcases some_ with y | y <;> simp_all
    unfold commit
    have : us.any (fun u => Spec.clash (deltas us u.table u.keys)) = true := by
      refine Classical.byContradiction fun x => clash (apart_clears.mp fun u m => Bool.eq_false_iff.mpr fun e => x (List.any_eq_true.mpr ⟨u,m,e⟩))
    simp [no,this]
  · rw [plain] at rest
    obtain ⟨typed,broken⟩ := rest
    have now : Becomes us s (s.update us) := fun T ks => result_after ..
    refine .inr ⟨s.update us,?_,fun ok => broken ⟨(changes_plain plain).mpr now,ok.1,?_⟩⟩
    · refine (commit_known plain some_).mpr ⟨apart_clears.mpr clear,funds,now,⟨typed,fun _ m => nomatch m⟩,.inr fun _ m => nomatch m⟩
    · rcases ok.2 with one | kept
      · exact .inl one
      rcases valid with one | valid
      · exact .inl one
      refine .inr fun i m => ?_
      by_cases same : s.update us = s
      · rw [same]; exact steady s valid i m
      · exact kept same ⟨i.line,i.rule,[]⟩ (List.mem_map.mpr ⟨i,m,rfl⟩) (by simp)

theorem commit_ok {s t : State} {us : List Update} (plain : Plain us = true) (h : commit p first s us = .ok t) : commit (loose p) first s us = .ok t := by
  by_cases no : us = [] ∧ first = false
  · obtain ⟨rfl,rfl⟩ := no
    rw [commit_none] at h ⊢; exact h
  · have some_ : us ≠ [] ∨ first = true := by
      by_cases u : us = []
      · exact .inr (by simpa [u] using no)
      · exact .inl u
    have ⟨a,b,d,e,_⟩ := (commit_known plain some_).mp h
    exact (commit_known plain some_).mpr ⟨a,b,d,⟨e.1,fun _ m => nomatch m⟩,.inr fun _ m => nomatch m⟩

/-- What is known where the flows of `p` and of `loose p` stand at the same place. -/
structure Frame.Even (p : Core.Spec) (first : Bool) (f : Frame) : Prop where
  plain : Plain f.updates = true
  valid : first = true ∨ Valid p f.state

/-- If the flow of `p` gets stuck with these answers, the other flow does so too or stores a state that breaks a rule. -/
def Follows (p : Core.Spec) (first : Bool) (entry : String) (s : State) (xs : List Act) (f g : Flow) : Prop :=
  Fair p xs → Faithful xs → f.Sticks xs →
    g.Keeps (fun s => Valid (loose p) s ∧ Claimed (ruled p) s) (if first then fun _ _ => True else Kept (ruled p) entry) s → g.Sticks xs

theorem Faithful.tail {x : Act} {xs : List Act} (h : Faithful (x :: xs)) : Faithful xs := fun y m => h y (List.mem_cons_of_mem _ m)

theorem follows_fail {s : State} {xs : List Act} {a : Failure} {g : Flow} : Follows p first entry s xs (.fail a) g := fun _ _ h => (sticks_fail h).elim

theorem follows_call {s : State} {xs : List Act} {q : Request} {f g : State → Reply → Flow}
    (h : ∀ t r ys, Follows p first entry s ys (f t r) (g t r)) : Follows p first entry s xs (.call q none f) (.call q none g) := by
  intro fair ok stuck keeps
  cases xs with
  | nil => exact stuck.elim
  | cons x xs =>
    exact ⟨stuck.1,h _ _ _ fair.tail ok.tail stuck.2 (keeps _ _ (stuck.1.1 ▸ ok x List.mem_cons_self))⟩

theorem kept_settled {s t : State} (h : (if first then fun _ _ => True else Kept (ruled p) entry : State → State → Prop) s t) : Settled p first entry s t := by
  cases first with
  | true => exact .inl rfl
  | false => exact .inr h

/-- A request that lets others in: before it the updates are stored, and afterwards the method goes on with the state that they left. -/
private theorem window {f : Frame} {q : Request} {ms : List String} {xs : List Act} {k k' : State → Reply → Flow} (even : f.Even p first)
    (steady : Steady p) (answer : ∀ {t : State} {r : Reply} {ys : List Act}, Valid p t → Follows p first entry t ys (k t r) (k' t r)) :
    Follows p first entry f.state xs
      (match commit p first f.state f.updates with
        | .ok t => .call q (some ⟨t,ms⟩) k
        | .fail => .fail .empty | .stuck => .stuck)
      (match commit (loose p) first f.state f.updates with
        | .ok t => .call q (some ⟨t,ms⟩) k'
        | .fail => .fail .empty | .stuck => .stuck) := by
  intro fair ok stuck keeps
  cases now : commit p first f.state f.updates with
  | fail => rw [now] at stuck; exact (sticks_fail stuck).elim
  | stuck =>
    rw [now] at stuck
    rcases commit_settled (entry := entry) even.plain steady even.valid now with e | ⟨t,e,no⟩
    · rw [e]; exact stuck
    · rw [e] at keeps
      exact (no ⟨claimed_valid.mp keeps.1,kept_settled keeps.2.1⟩).elim
  | ok t =>
    rw [now] at stuck; rw [commit_ok even.plain now] at keeps ⊢
    cases xs with
    | nil => exact stuck.elim
    | cons x xs =>
      have v := claimed_valid.mp keeps.1
      have after := (fair x List.mem_cons_self t stuck.1.2 v).2
      have a := answer after fair.tail ok.tail stuck.2
        (keeps.2.2 _ _ (claimed_valid.mpr after) (stuck.1.1 ▸ ok x List.mem_cons_self))
      exact ⟨stuck.1,a⟩

theorem step_follows {st : Step} {f : Frame} {xs : List Act} {next next' : Frame → Flow} (k : st.known = true) (even : f.Even p first)
    (steady : Steady p) (go : ∀ g ys, g.Even p first → Follows p first entry g.state ys (next g) (next' g)) :
    Follows p first entry f.state xs (st.run p first c f next) (st.run (loose p) first c f next') := by
  have same {vs : List Nat} : (f.bind vs).Even p first := ⟨even.plain,even.valid⟩
  cases st with
  | bind e => unfold Step.run; dsimp only; split <;> first | exact follows_fail | exact go _ _ same
  | choose k test =>
    unfold Step.run; dsimp only
    split
    · exact go _ _ same
    · split
      · exact fun _ _ h _ => h
      · exact follows_fail
  | require test why =>
    unfold Step.run; dsimp only
    split <;> first | exact follows_fail | exact go _ _ even
  | write table keys change =>
    unfold Step.run; dsimp only
    split
    · next ks d a b =>
      refine go _ _ ⟨?_,even.valid⟩
      have : d.known = true := by
        cases change with
        | solve => cases k
        | _ => simp only [Change.eval,Option.map_eq_map,Option.map_eq_some_iff] at b; obtain ⟨_,_,rfl⟩ := b; rfl
      have old := even.plain
      simp only [Plain,List.all_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at old ⊢
      exact ⟨old,this⟩
    · exact follows_fail
  | emit event es =>
    unfold Step.run; dsimp only [loose]
    split
    · split
      · exact go _ _ ⟨even.plain,even.valid⟩
      · exact follows_fail
    · exact follows_fail
  | call target sig es value trust during why =>
    have answer {g : Frame} {r : Reply} {ys : List Act} {bad bad' : Failure} {said said' : List UInt8 → Failure} (e : g.Even p first) : Follows p first entry g.state ys
        (match r with | .returned rs => if accepts sig.outputs rs then next (g.bind rs) else .fail bad | .failed data => .fail (said data))
        (match r with | .returned rs => if accepts sig.outputs rs then next' (g.bind rs) else .fail bad' | .failed data => .fail (said' data)) := by
      cases r with
      | failed => exact follows_fail
      | returned rs =>
        dsimp only
        split
        · exact go _ _ ⟨e.plain,e.valid⟩
        · exact follows_fail
    unfold Step.run; dsimp only
    split
    · split
      · exact follows_fail
      split
      · exact follows_call fun _ _ _ => answer even
      · exact window even steady fun v => answer (g := {f with state := _, updates := []}) ⟨rfl,.inr v⟩
    · exact follows_fail
  | send target value gas during why =>
    have answer {g : Frame} {r : Reply} {ys : List Act} (e : g.Even p first) : Follows p first entry g.state ys
        (match r with | .returned _ => next g | .failed said => .fail (why.eval p f c said))
        (match r with | .returned _ => next' g | .failed said => .fail (why.eval (loose p) f c said)) := by
      cases r with
      | failed => exact follows_fail
      | returned rs => exact go _ _ e
    unfold Step.run; dsimp only
    split
    · split
      · exact follows_fail
      split
      · exact follows_call fun _ _ _ => answer even
      · exact window even steady fun v => answer (g := {f with state := _, updates := []}) ⟨rfl,.inr v⟩
    · exact follows_fail
  | create name inputs es value why =>
    unfold Step.run; dsimp only
    split
    · split
      · exact follows_fail
      · refine follows_call fun _ r _ => ?_
        split
        · split <;> first | exact follows_fail | exact go _ _ same
        · exact follows_fail
    · exact follows_fail

theorem body_follows {body : Body} {f : Frame} {xs : List Act} {back back' : List Nat → Frame → Flow} {next next' : Frame → Flow}
    (k : body.known = true) (even : f.Even p first) (steady : Steady p)
    (hb : ∀ vs g ys, g.Even p first → Follows p first entry g.state ys (back vs g) (back' vs g))
    (hn : ∀ g ys, g.Even p first → Follows p first entry g.state ys (next g) (next' g)) :
    Follows p first entry f.state xs (body.run p first c f back next) (body.run (loose p) first c f back' next') := by
  induction body generalizing f xs back back' next next' with
  | stop => exact hn _ _ even
  | ret es => unfold Body.run; split <;> first | exact follows_fail | exact hb _ _ _ even
  | step line names s rest ih =>
    simp only [Body.known,Bool.and_eq_true] at k
    exact step_follows k.1 even steady fun g ys e => ih k.2 e hb hn
  | branch line test yes no rest iy inn ir =>
    simp only [Body.known,Bool.and_eq_true] at k
    have join (g : Frame) (ys : List Act) (e : g.Even p first) := ir (f := {g with env := f.env}) (xs := ys) k.2 ⟨e.plain,e.valid⟩ hb hn
    unfold Body.run; dsimp only
    split
    · exact follows_fail
    · exact inn k.1.2 even hb join
    · exact iy k.1.1 even hb join
  | inline line name names args body rest ib ir =>
    simp only [Body.known,Bool.and_eq_true] at k
    have after (vs : List Nat) (g : Frame) (ys : List Act) (e : g.Even p first) := ir (f := {g with env := f.env ++ vs}) (xs := ys) k.2 ⟨e.plain,e.valid⟩ hb hn
    unfold Body.run; dsimp only
    split
    · exact follows_fail
    · next vs _ => exact ib (f := {f with env := vs}) k.1 ⟨even.plain,even.valid⟩ after (after [])

theorem finish_follows {outs : List Slot} {vs : List Nat} {f : Frame} {xs : List Act} (even : f.Even p first) (steady : Steady p) :
    Follows p first entry f.state xs (finish p first outs vs f) (finish (loose p) first outs vs f) := by
  intro _ _ stuck keeps
  unfold finish at stuck keeps ⊢
  split at stuck
  · exact (sticks_fail stuck).elim
  next fits =>
  simp only [fits,ite_false] at keeps ⊢
  split at stuck
  · exact (sticks_done stuck).elim
  · exact (sticks_fail stuck).elim
  · next now =>
    rcases commit_settled (entry := entry) even.plain steady even.valid now with e | ⟨t,e,no⟩
    · rw [e]; exact stuck
    · rw [e] at keeps
      exact (no ⟨claimed_valid.mp keeps.1,kept_settled keeps.2⟩).elim

theorem method_follows {m : Method} {s : State} {args : List Nat} {xs : List Act} (k : m.body.known = true) (steady : Steady p)
    (valid : first = true ∨ Valid p s) : Follows p first entry s xs (m.flow p first s c args) (m.flow (loose p) first s c args) := by
  unfold Method.flow
  split
  · exact follows_fail
  split
  · exact follows_fail
  exact body_follows (f := {state := s, env := args}) k ⟨rfl,valid⟩ steady (fun _ _ _ e => finish_follows e steady) fun _ _ e => finish_follows e steady

/-- What is known before an entry. Nothing precedes the constructor. -/
def Before (p : Core.Spec) (first : Bool) (s : State) : Prop := match first with
  | true => s = .empty
  | false => Valid p s

/-- No allowed call of this method gets stuck in the source without the invariants. -/
def Method.Free (p : Core.Spec) (first : Bool) (m : Method) : Prop :=
  ∀ s c args xs, Before p first s → c.Real → Fair p xs → ¬ (m.flow (loose p) first s c args).Sticks xs

structure Free (p : Core.Spec) : Prop where
  creation : p.creation.Free p true
  methods : ∀ m ∈ p.methods, m.Free p false
  receive : ∀ m ∈ p.receive, m.Free p false

/-- **The bridge.** If the source without its invariants keeps them as claims, and no call gets stuck there for another reason, no
allowed call of the source itself gets stuck. -/
theorem sure_of (k : known p = true) (steady : Steady p) (kept : Fulfils (loose p) (ruled p)) (rest : Free p) : Sure p := by
  have k := Bool.and_eq_true_iff.mp k
  have knows (m : Method) (mem : m ∈ p.creation :: p.methods ++ p.receive.toList) : m.body.known = true := List.all_eq_true.mp k.1 m mem
  refine ⟨fun c args xs real fair ok h => ?_,fun s c i xs valid real fair ok h => ?_,silent_all k.2⟩
  · exact rest.creation _ c args xs rfl real fair
      (method_follows (entry := "") (knows p.creation (by simp)) steady (.inl rfl) fair ok h (kept.starts c args real))
  · have valid' := claimed_valid.mpr valid
    have last := kept.lasts s c i real valid'.1 valid'.2
    cases i with
    | invalid => exact (sticks_fail h).elim
    | plain =>
      cases e : p.receive with
      | none => unfold Spec.enter at h; simp only [e] at h; exact (sticks_fail h).elim
      | some m =>
        rw [enter_plain (p := loose p) e] at last
        rw [enter_plain e] at h
        exact rest.receive m e s c _ xs valid real fair (method_follows (knows m (by simp [e])) steady (.inr valid) fair ok h last)
    | method sig args =>
      cases e : p.methods.find? (·.canonical == sig) with
      | none => unfold Spec.enter at h; simp only [e] at h; exact (sticks_fail h).elim
      | some m =>
        rw [enter_named (p := loose p) (decide_eq_true e)] at last
        rw [enter_named (decide_eq_true e)] at h
        have mem := List.mem_of_find?_eq_some e
        exact rest.methods m mem s c _ xs valid real fair (method_follows (knows m (by simp [mem])) steady (.inr valid) fair ok h last)

end Hence.Core.Spec
