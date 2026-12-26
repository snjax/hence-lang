import Hence.Core.Spec.Meaning

/-!
Fields that remember a moment. A field that receives nothing but the block time, zero or the value of another
such field is never in the future, as long as block times do not decrease. An invariant cannot say this, because it
never speaks of the block time. Here a specification gets the list of these fields, read off its text.
-/
namespace Hence.Core
namespace Spec
variable {p : Core.Spec} {ts : List String} {now : Nat}

/-- No entry of these tables is later than `now`. -/
def Past (ts : List String) (now : Nat) (s : State) : Prop := ∀ T ∈ ts, ∀ ks, s T ks ≤ now

theorem Past.ages {s : State} {later : Nat} (h : Past ts now s) (le : now ≤ later) : Past ts later s :=
  fun T m ks => Nat.le_trans (h T m ks) le

/-- The value is not later than the call if this holds for all entries of the tables. -/
def Expr.past (ts : List String) : Expr → Bool
  | .lit n => n == 0
  | .ctx a => a == .time
  | .read t _ => ts.contains t
  | .op .sub x _ | .op .div x _ | .op .mod x _ => x.past ts
  | .ite _ x y => x.past ts && y.past ts
  | _ => false

theorem Expr.past_le {s : State} {c : Ctx} {env : List Nat} (h : Past ts c.time s) : ∀ (e : Expr) {n : Nat},
    e.past ts = true → e.eval s c env = some n → n ≤ c.time := by
  intro e
  induction e using Expr.past.induct with
  | case1 m => intro n old ok; cases ok; simp only [Expr.past,beq_iff_eq] at old; omega
  | case2 a =>
    intro n old ok
    cases ok
    simp only [Expr.past,beq_iff_eq] at old
    exact old ▸ Nat.le_refl _
  | case3 t ks =>
    intro n old ok
    simp only [Expr.eval,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨vs,_,rfl⟩ := ok
    exact h t (by simpa [Expr.past] using old) vs
  | case4 x y ih | case5 x y ih | case6 x y ih =>
    intro n old ok
    simp only [Expr.eval,Option.bind_eq_bind,Option.bind_eq_some_iff,Op.apply] at ok
    obtain ⟨u,hu,v,_,ok⟩ := ok
    have := ih old hu
    split at ok <;> cases ok
    first
      | exact Nat.le_trans (Nat.sub_le _ _) this
      | exact Nat.le_trans (Nat.div_le_self _ _) this
      | exact Nat.le_trans (Nat.mod_le _ _) this
  | case7 q x y ihx ihy =>
    intro n old ok
    simp only [Expr.past,Bool.and_eq_true] at old
    simp only [Expr.eval,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,ok⟩ := ok
    split at ok
    · exact ihy old.2 ok
    · exact ihx old.1 ok
  | case8 e h1 h2 h3 h4 h5 h6 h7 =>
    intro n old _
    unfold Expr.past at old
    split at old
    · exact absurd rfl (h1 _)
    · exact absurd rfl (h2 _)
    · exact absurd rfl (h3 _ _)
    · exact absurd rfl (h4 _ _)
    · exact absurd rfl (h5 _ _)
    · exact absurd rfl (h6 _ _)
    · exact absurd rfl (h7 _ _ _)
    · cases old

/-- An assignment stores a value that is not later than the call. A credit and an unknown have no such bound. -/
def Step.stamps (ts : List String) : Step → Bool
  | .write t _ change => !ts.contains t || match change with
      | .set e => e.past ts
      | .sub _ => true
      | .add _ | .solve _ => false
  | _ => true

def Body.stamps (ts : List String) : Body → Bool
  | .stop | .ret _ => true
  | .step _ _ s rest => s.stamps ts && rest.stamps ts
  | .branch _ _ yes no rest => yes.stamps ts && no.stamps ts && rest.stamps ts
  | .inline _ _ _ _ body rest => body.stamps ts && rest.stamps ts

/-- Every state that the flow commits is of this kind, if others leave such a state behind. -/
def Flow.Always (I : State → Prop) : Flow → Prop
  | .done r => I r.state
  | .fail _ | .stuck => True
  | .call _ none k => ∀ t a, (k t a).Always I
  | .call _ (some w) k => I w.state ∧ ∀ t a, I t → (k t a).Always I

/-! ### The updates collected so far -/

/-- The collected updates assign no later value to these tables and add nothing to them. -/
private def Early (ts : List String) (now : Nat) (us : List Update) : Prop := ∀ u ∈ us, u.table ∈ ts →
  match u.delta with | .set n => n ≤ now | .sub _ => True | .add _ | .solve _ => False

private theorem Early.result {us : List Update} (h : Early ts now us) {T : String} (m : T ∈ ts) (ks : List Nat)
    {n : Nat} (le : n ≤ now) : solved (deltas us T ks) = false ∧ Spec.result (deltas us T ks) n ≤ now := by
  have each : ∀ d ∈ deltas us T ks, match d with | .set n => n ≤ now | .sub _ => True | .add _ | .solve _ => False := by
    intro d hd
    simp only [deltas,List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq] at hd
    obtain ⟨u,⟨hu,rfl,_⟩,rfl⟩ := hd
    exact h u hu m
  generalize deltas us T ks = ds at each
  have none_ : solved ds = false := by
    simp only [solved,List.any_eq_false]
    intro d hd
    have := each d hd
    cases d <;> simp_all
  have nothing : credits ds = 0 := by
    clear none_
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      have := each d List.mem_cons_self
      have := ih fun d m => each d (List.mem_cons_of_mem _ m)
      cases d <;> simp_all [credits]
  refine ⟨none_,?_⟩
  unfold Spec.result
  split
  · next v vs e =>
    have : v ∈ assigned ds := e ▸ List.mem_cons_self
    simp only [assigned,List.mem_filterMap] at this
    obtain ⟨d,hd,e⟩ := this
    have := each d hd
    cases d <;> simp_all
  · omega

private theorem commit_early {first : Bool} {s t : State} {us : List Update} (early : Early ts now us)
    (old : Past ts now s) (ok : commit p first s us = .ok t) : Past ts now t := by
  have of (sol : Solution p first us s t) : Past ts now t := fun T m ks => by
    have ⟨none_,le⟩ := early.result m ks (old T m ks)
    have := sol.1 T ks
    simp only [none_,Bool.false_eq_true,ite_false] at this
    exact this ▸ le
  unfold commit at ok
  split at ok
  · cases ok; exact old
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

/-- What the rest of an entry does from a frame on. -/
private abbrev Goes (ts : List String) (now : Nat) (next : Frame → Flow) : Prop :=
  ∀ g : Frame, Early ts now g.updates → Past ts now g.state → (next g).Always (Past ts now)

private theorem Early.nil : Early ts now [] := fun _ m => absurd m List.not_mem_nil

variable {first : Bool} {c : Ctx}

private theorem step_past {st : Step} (stamps : st.stamps ts = true) {next : Frame → Flow} (go : Goes ts c.time next) :
    Goes ts c.time fun f => st.run p first c f next := by
  intro f early old
  cases st with
  | bind e => dsimp only [Step.run]; split; · exact go _ early old
              · trivial
  | choose k test =>
    dsimp only [Step.run]; split
    · exact go _ early old
    · split <;> trivial
  | require test why => dsimp only [Step.run]; split; · trivial
                        · trivial
                        · exact go _ early old
  | write table keys change =>
    dsimp only [Step.run]; split
    · next ks d _ hd =>
      refine go _ (fun u m => ?_) old
      rcases List.mem_append.mp m with m | m
      · exact early u m
      · cases List.mem_singleton.mp m
        intro inside
        simp only [Step.stamps,List.contains_eq_mem,inside,decide_true,Bool.not_true,Bool.false_or] at stamps
        cases change with
        | set e =>
          simp only [Change.eval,Option.map_eq_map,Option.map_eq_some_iff] at hd
          obtain ⟨n,hn,rfl⟩ := hd
          exact Expr.past_le old e stamps hn
        | sub e =>
          simp only [Change.eval,Option.map_eq_map,Option.map_eq_some_iff] at hd
          obtain ⟨n,_,rfl⟩ := hd
          trivial
        | add | solve => cases stamps
    · trivial
  | emit event es =>
    dsimp only [Step.run]; split
    · split
      · exact go _ early old
      · trivial
    · trivial
  | call target sig es value trust during why =>
    dsimp only [Step.run]; split
    · split
      · trivial
      · split
        · intro t r
          cases r with
          | failed => trivial
          | returned rs => dsimp only; split; · exact go _ early old
                           · trivial
        · split
          · next ok =>
            refine ⟨commit_early early old ok,fun t r here => ?_⟩
            cases r with
            | failed => trivial
            | returned rs => dsimp only; split; · exact go _ .nil here
                             · trivial
          · trivial
          · trivial
    · trivial
  | send target value during why =>
    dsimp only [Step.run]; split
    · split
      · trivial
      · split
        · intro t r
          cases r with
          | failed => trivial
          | returned _ => exact go _ early old
        · split
          · next ok =>
            refine ⟨commit_early early old ok,fun t r here => ?_⟩
            cases r with
            | failed => trivial
            | returned _ => exact go _ .nil here
          · trivial
          · trivial
    · trivial
  | create name inputs es value why =>
    dsimp only [Step.run]; split
    · split
      · trivial
      · intro t r
        dsimp only
        split
        · split
          · exact go _ early old
          · trivial
        · trivial
    · trivial

private theorem body_past (b : Body) (stamps : b.stamps ts = true) :
    ∀ {back : List Nat → Frame → Flow} {next : Frame → Flow}, (∀ vs, Goes ts c.time (back vs)) → Goes ts c.time next →
      Goes ts c.time fun f => b.run p first c f back next := by
  induction b with
  | stop => exact fun _ go => go
  | ret es =>
    intro back next ret _ f early old
    dsimp only [Body.run]; split
    · exact ret _ f early old
    · trivial
  | step line names st rest ih =>
    intro back next ret go
    simp only [Body.stamps,Bool.and_eq_true] at stamps
    exact step_past stamps.1 (ih stamps.2 ret go)
  | branch line test yes no rest iy in_ ir =>
    intro back next ret go f early old
    simp only [Body.stamps,Bool.and_eq_true] at stamps
    have join : Goes ts c.time fun g => rest.run p first c {g with env := f.env} back next :=
      fun g early old => ir stamps.2 ret go {g with env := f.env} early old
    dsimp only [Body.run]; split
    · trivial
    · exact in_ stamps.1.2 ret join f early old
    · exact iy stamps.1.1 ret join f early old
  | inline line name names args body rest ib ir =>
    intro back next ret go f early old
    simp only [Body.stamps,Bool.and_eq_true] at stamps
    have after (vs : List Nat) : Goes ts c.time fun g => rest.run p first c {g with env := f.env ++ vs} back next :=
      fun g early old => ir stamps.2 ret go {g with env := f.env ++ vs} early old
    dsimp only [Body.run]; split
    · trivial
    · next vs _ => exact ib stamps.1 after (after []) {f with env := vs} early old

private theorem finish_past (outs : List Slot) (vs : List Nat) : Goes ts now (finish p first outs vs) := by
  intro f early old
  unfold finish; split
  · trivial
  · split
    · next ok => exact commit_early early old ok
    · trivial
    · trivial

theorem Method.past {m : Method} (stamps : m.body.stamps ts = true) {s : State} (old : Past ts c.time s)
    (args : List Nat) : (m.flow p first s c args).Always (Past ts c.time) := by
  unfold Method.flow; split
  · trivial
  · split
    · trivial
    · exact body_past m.body stamps (finish_past m.outputs) (finish_past m.outputs []) {state := s, env := args}
        .nil old

/-- The text writes a moment into this table somewhere. -/
def Expr.timely (ts : List String) : Expr → Bool
  | .ctx a => a == .time
  | .read t _ => ts.contains t
  | .op _ x y | .ite _ x y => x.timely ts || y.timely ts
  | _ => false

def Body.timely (ts : List String) (T : String) : Body → Bool
  | .stop | .ret _ => false
  | .step _ _ s rest => (match s with | .write t _ (.set e) => t == T && e.timely ts | _ => false) || rest.timely ts T
  | .branch _ _ yes no rest => yes.timely ts T || no.timely ts T || rest.timely ts T
  | .inline _ _ _ _ body rest => body.timely ts T || rest.timely ts T

end Spec

/-- Everything that can write a table. -/
def Spec.bodies (p : Spec) : List Spec.Body := p.creation.body :: (p.methods ++ p.receive.toList).map (·.body)

/-- Nothing in the specification makes an entry of these tables later than the call. -/
def Spec.stamped (p : Spec) (ts : List String) : Bool := p.bodies.all (·.stamps ts)

/-- The tables that only remember moments: the largest list that is `stamped`, without tables that never receive one. -/
def Spec.stamps (p : Spec) : List String :=
  let shrink := fun ts => ts.filter fun T => p.bodies.all fun b => alone ts T b
  let all := p.tables.map (·.name)
  let ts := (List.range all.length).foldl (fun ts _ => shrink ts) all
  let ts' := ts.filter fun T => p.bodies.any (·.timely ts T)
  if p.stamped ts' then ts' else if p.stamped ts then ts else []
where
  /-- The writes of one table, while all of the list are taken as moments. -/
  alone (ts : List String) (T : String) : Spec.Body → Bool
    | .stop | .ret _ => true
    | .step _ _ s rest => (match s with | .write t _ _ => t != T || s.stamps ts | _ => true) && alone ts T rest
    | .branch _ _ yes no rest => alone ts T yes && alone ts T no && alone ts T rest
    | .inline _ _ _ _ body rest => alone ts T body && alone ts T rest

namespace Spec
variable {p : Core.Spec} {ts : List String}

theorem stamps_ok (p : Core.Spec) : p.stamped p.stamps = true := by
  have nothing (b : Body) : b.stamps [] = true := by
    induction b with
    | stop | ret => rfl
    | step _ _ s _ ih => cases s <;> simp [Body.stamps,Step.stamps,ih]
    | branch _ _ _ _ _ a b c => simp [Body.stamps,a,b,c]
    | inline _ _ _ _ _ _ a b => simp [Body.stamps,a,b]
  unfold Core.Spec.stamps
  dsimp only
  split
  · assumption
  · split
    · assumption
    · simp [Core.Spec.stamped,nothing]

private theorem stamped_body (ok : p.stamped ts = true) {m : Method} (h : m = p.creation ∨ m ∈ p.methods ∨ p.receive = some m) :
    m.body.stamps ts = true := by
  simp only [Core.Spec.stamped,Core.Spec.bodies,List.all_cons,List.all_map,List.all_append,Bool.and_eq_true,List.all_eq_true,
    Function.comp_apply] at ok
  rcases h with rfl | h | h
  · exact ok.1
  · exact ok.2.1 m h
  · exact ok.2.2 m (by simp [h])

theorem enter_past (ok : p.stamped ts = true) {s : State} {c : Ctx} (old : Past ts c.time s) (i : Input) :
    (p.enter s c i).Always (Past ts c.time) := by
  cases i with
  | invalid => trivial
  | plain =>
    simp only [Core.Spec.enter]
    split
    · next m e => exact Method.past (stamped_body ok (.inr (.inr e))) old []
    · trivial
  | method sig args =>
    simp only [Core.Spec.enter]
    split
    · next m e => exact Method.past (stamped_body ok (.inr (.inl (List.mem_of_find?_eq_some e)))) old args
    · trivial

theorem reenter_past (ok : p.stamped ts = true) (w : Option Window) {s : State} {c : Ctx} (old : Past ts c.time s)
    (i : Input) : (p.reenter w s c i).Always (Past ts c.time) := by
  unfold Core.Spec.reenter
  split
  · split
    · exact enter_past ok old _
    · trivial
  · trivial

theorem create_past (ok : p.stamped ts = true) (c : Ctx) (args : List Nat) :
    (p.create c args).Always (Past ts c.time) :=
  Method.past (stamped_body ok (.inl rfl)) (fun _ _ _ => Nat.zero_le _) args

end Spec
end Hence.Core
