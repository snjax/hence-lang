import Hence.Core.Spec.Host
import Hence.Core.Spec.Sum

/-!
The change of the storage when the next version takes over, as one method.

Its specification has the tables of the old version and one more for every new
number, because a line reads the old state only. A table that a line takes over
stays where it is, and so does a number that keeps its value, if the compiler
wants that. So the method writes a fixed number of words.
-/
namespace Hence.Core.Spec

/-- Where the new version finds the field of a line. `keep` names the numbers that stay in place. -/
def placeOf (keep : List String) : String × Carried → String
  | (_,.table t') => t'
  | (t,.value e) => if t = seat then seat else if keep.contains t then
      match e with
      | .read y [] => y
      | _ => freshName t
    else freshName t

/-- The numbers that keep their value and can stay where they are. Two fields cannot share one place. -/
def Upgrade.keeps (u : Upgrade) : List String :=
  (u.fields.foldl (init := (([] : List String),([] : List String))) fun (keep,taken) l => match l with
    | (t,.value (.read y [])) => if t = seat ∨ y = seat ∨ taken.contains y then (keep,taken) else (t :: keep,y :: taken)
    | _ => (keep,taken)).1.reverse

/-- The table of the changed storage that stands for each table of the new version. -/
def Upgrade.carry (u : Upgrade) (keep : List String) : List (String × String) :=
  u.fields.map fun l => (l.1,placeOf keep l)

/-- What the method writes. -/
def Upgrade.writes (u : Upgrade) (keep : List String) : List (String × Expr) :=
  u.fields.filterMap fun l => match l.2 with
    | .value e => if e = .read (placeOf keep l) [] then none else some (placeOf keep l,e)
    | .table _ => none

/-- The new places. -/
def Upgrade.fresh (u : Upgrade) (keep : List String) : List String :=
  ((u.writes keep).map (·.1)).filter fun t => !(u.old.tables.map (·.name)).contains t

def writing (line : Nat) : List (String × Expr) → Body
  | [] => .stop
  | (t,e) :: rest => .step line [] (.write t [] (.set e)) (writing line rest)

/-- The version before has given up its place, and nobody has taken it. -/
def vacant (n : Nat) : Expr := .op .eq (.op .div held (.lit (2^160))) (.lit n)

def Upgrade.mover (u : Upgrade) (keep : List String) : Method where
  name := u.gate.method
  inputs := [{name := "next", ty := .address, wire := .address}]
  line := u.line
  body := .step u.line [] (.require (vacant u.number) .empty) (writing u.line (u.writes keep))

/-- `u` is the upgrade between the hosted specifications. The invariants of the old version hold before and after,
    as only the seat changes among its tables. -/
def Upgrade.move (u : Upgrade) (keep : List String) : Spec := {u.old with
  tables := u.old.tables ++ (u.fresh keep).map fun t => {name := t, value := .uint}
  invariants := u.old.invariants.filter (· != seatRule u.number)
  methods := [u.mover keep]
  receive := none
  decoding := {}}

mutual
/-- The value depends on these tables only. -/
def Expr.within (ts : List String) : Expr → Bool
  | .lit _ => true
  | .var _ | .ctx _ => false
  | .read t keys => ts.contains t && allWithin ts keys
  | .op _ x y => x.within ts && y.within ts
  | .ite p x y => p.within ts && x.within ts && y.within ts
def allWithin (ts : List String) : List Expr → Bool
  | [] => true
  | e :: es => e.within ts && allWithin ts es
end

mutual
/-- Every table that the expression reads is among these. -/
def Expr.covered (ts : List String) : Expr → Bool
  | .lit _ | .var _ | .ctx _ => true
  | .read t keys => ts.contains t && allCovered ts keys
  | .op _ x y => x.covered ts && y.covered ts
  | .ite p x y => p.covered ts && x.covered ts && y.covered ts
def allCovered (ts : List String) : List Expr → Bool
  | [] => true
  | e :: es => e.covered ts && allCovered ts es
end

/-- The rule depends on these tables only. -/
def Rule.within (ts : List String) : Rule → Bool
  | .holds e | .every _ e => e.within ts
  | .sum _ _ part total => part.covered ts && total.covered ts
  | .grows x y => x.within ts && y.within ts

/-- Conditions on the lines, all of them computed. -/
def Upgrade.orderly (u : Upgrade) (keep : List String) : Bool :=
  let olds := u.old.tables.map (·.name)
  let targets := (u.writes keep).map (·.1)
  decide targets.Nodup && targets.contains seat && olds.contains seat && decide (u.fields.map (·.1)).Nodup &&
    ((u.move keep).tables.all fun t => !targets.contains t.name || t.value == .uint) &&
    ((u.fresh keep).all fun t => !olds.contains t) && (u.old.invariants.all fun i => i.rule.within olds) &&
    u.fields.all fun l => match l.2 with
      | .table t => olds.contains t && !targets.contains t
      | .value e => e.within olds && (e != .read (placeOf keep l) [] || !targets.contains (placeOf keep l))

section
variable {s s' : State} {c c' : Ctx} {env env' : List Nat} {ts : List String}

mutual
theorem Expr.eval_within (same : ∀ t ∈ ts, s t = s' t) : ∀ e : Expr, e.within ts = true → e.eval s c env = e.eval s' c' env'
  | .lit _, _ => rfl
  | .read t keys, h => by
    simp only [Expr.within,Bool.and_eq_true,List.contains_iff_mem] at h
    rw [Expr.eval,Expr.eval,evalAll_within same keys h.2,same t h.1]
  | .op _ x y, h => by
    simp only [Expr.within,Bool.and_eq_true] at h
    rw [Expr.eval,Expr.eval,x.eval_within same h.1,y.eval_within same h.2]
  | .ite p x y, h => by
    simp only [Expr.within,Bool.and_eq_true] at h
    rw [Expr.eval,Expr.eval,p.eval_within same h.1.1,x.eval_within same h.1.2,y.eval_within same h.2]
theorem evalAll_within (same : ∀ t ∈ ts, s t = s' t) : ∀ es : List Expr, allWithin ts es = true →
    evalAll s c env es = evalAll s' c' env' es
  | [], _ => rfl
  | e :: es, h => by
    simp only [allWithin,Bool.and_eq_true] at h
    rw [evalAll,evalAll,e.eval_within same h.1,evalAll_within same es h.2]
end

mutual
theorem Expr.eval_covered (same : ∀ t ∈ ts, s t = s' t) : ∀ e : Expr, e.covered ts = true → e.eval s c env = e.eval s' c env
  | .lit _, _ | .var _, _ | .ctx _, _ => rfl
  | .read t keys, h => by
    simp only [Expr.covered,Bool.and_eq_true,List.contains_iff_mem] at h
    rw [Expr.eval,Expr.eval,evalAll_covered same keys h.2,same t h.1]
  | .op _ x y, h => by
    simp only [Expr.covered,Bool.and_eq_true] at h
    rw [Expr.eval,Expr.eval,x.eval_covered same h.1,y.eval_covered same h.2]
  | .ite p x y, h => by
    simp only [Expr.covered,Bool.and_eq_true] at h
    rw [Expr.eval,Expr.eval,p.eval_covered same h.1.1,x.eval_covered same h.1.2,y.eval_covered same h.2]
theorem evalAll_covered (same : ∀ t ∈ ts, s t = s' t) : ∀ es : List Expr, allCovered ts es = true →
    evalAll s c env es = evalAll s' c env es
  | [], _ => rfl
  | e :: es, h => by
    simp only [allCovered,Bool.and_eq_true] at h
    rw [evalAll,evalAll,e.eval_covered same h.1,evalAll_covered same es h.2]
end

theorem Rule.holds_within (same : ∀ t ∈ ts, s t = s' t) {r : Rule} (inside : r.within ts = true) (h : r.Holds s) :
    r.Holds s' := by
  cases r with
  | holds e =>
    have := e.eval_within (c := nobody) (c' := nobody) (env := []) (env' := []) same inside
    simpa only [Rule.Holds,Expr.True,this] using h
  | every tys e =>
    intro keys fit
    have := e.eval_within (c := nobody) (c' := nobody) (env := keys) (env' := keys) same inside
    have h := h keys fit
    simpa only [Expr.True,this] using h
  | sum _ _ part total =>
    simp only [Rule.within,Bool.and_eq_true] at inside
    exact Rule.sum_same (fun _ => part.eval_covered same inside.1) (fun _ => total.eval_covered same inside.2) h
  | grows => trivial

/-- The updates of a list of writes. -/
def settings (s : State) (ws : List (String × Expr)) : List Update :=
  ws.map fun w => ⟨w.1,[],.set ((w.2.eval s nobody []).getD 0)⟩

theorem writing_run {p : Spec} {line : Nat} {ws : List (String × Expr)} {f : Frame} {back : List Nat → Frame → Flow}
    {next : Frame → Flow} (all : ∀ w ∈ ws, w.2.within ts = true) (some_ : ∀ w ∈ ws, (w.2.eval s' nobody []).isSome = true)
    (same : ∀ t ∈ ts, f.state t = s' t) :
    (writing line ws).run p false c f back next = next {f with updates := f.updates ++ settings s' ws} := by
  induction ws generalizing f with
  | nil => simp [writing,Body.run,settings]
  | cons w ws ih =>
    obtain ⟨t,e⟩ := w
    have here := e.eval_within (c := c) (env := f.env) (c' := nobody) (env' := []) same (all _ List.mem_cons_self)
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (some_ _ List.mem_cons_self)
    rw [writing,Body.run,Step.run]
    simp only [Frame.evalAll,evalAll,Change.eval,Frame.eval,here,hv,Option.map_eq_map,Option.map_some]
    refine (ih (f := {f with updates := f.updates ++ [⟨t,[],.set v⟩]}) (fun w m => all w (List.mem_cons_of_mem _ m))
      (fun w m => some_ w (List.mem_cons_of_mem _ m)) same).trans ?_
    simp [settings,hv]

theorem deltas_other {ws : List (String × Expr)} {t : String} {ks : List Nat} (h : ks ≠ [] ∨ t ∉ ws.map (·.1)) :
    deltas (settings s ws) t ks = [] := by
  unfold deltas settings
  rw [List.map_eq_nil_iff,List.filter_eq_nil_iff]
  intro u m
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
  simp only [Bool.and_eq_true,beq_iff_eq,not_and]
  rintro rfl e
  exact h.elim (fun h => h e.symm) fun h => h (List.mem_map_of_mem mw)

theorem deltas_mine {ws : List (String × Expr)} (once : (ws.map (·.1)).Nodup) {w : String × Expr} (m : w ∈ ws) :
    deltas (settings s ws) w.1 [] = [.set ((w.2.eval s nobody []).getD 0)] := by
  induction ws with
  | nil => cases m
  | cons x ws ih =>
    rw [List.map_cons,List.nodup_cons] at once
    rcases List.mem_cons.mp m with rfl | m
    · have rest := deltas_other (s := s) (ws := ws) (t := w.1) (ks := []) (.inr once.1)
      unfold deltas settings at rest ⊢
      simp only [List.map_cons,List.filter_cons,BEq.rfl,Bool.and_self,ite_true]
      rw [rest]
    · have ne : x.1 ≠ w.1 := fun e => once.1 (e ▸ List.mem_map_of_mem m)
      have rest := ih once.2 m
      unfold deltas settings at rest ⊢
      simp only [List.map_cons,List.filter_cons,beq_eq_false_iff_ne.mpr ne,Bool.false_and]
      exact rest

/-- A written number has its new value, and everything else is as before. -/
theorem update_mine {ws : List (String × Expr)} (once : (ws.map (·.1)).Nodup) {w : String × Expr} (m : w ∈ ws) (s' : State) :
    s'.update (settings s ws) w.1 [] = (w.2.eval s nobody []).getD 0 := by
  unfold State.update
  rw [deltas_mine once m]; rfl

theorem update_other {ws : List (String × Expr)} {t : String} {ks : List Nat} (h : ks ≠ [] ∨ t ∉ ws.map (·.1)) (s' : State) :
    s'.update (settings s ws) t ks = s' t ks := by
  unfold State.update
  rw [deltas_other h]
  simp [result,assigned,debits,credits]

/-- The change never fails. If the invariants were broken it would be an error of the specification. -/
theorem settings_commit {p : Spec} {ws : List (String × Expr)} (once : (ws.map (·.1)).Nodup) (some_ : ws ≠ [])
    (typed : Typed p.tables (s'.update (settings s ws))) :
    commit p false s' (settings s ws) = .ok (s'.update (settings s ws)) ∨ commit p false s' (settings s ws) = .stuck := by
  have shape : ∀ u ∈ settings s ws, ∃ v, deltas (settings s ws) u.table u.keys = [.set v] := by
    intro u m
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
    exact ⟨_,deltas_mine once mw⟩
  unfold commit
  rw [ite_eq_right (by simp [settings,some_])]
  split
  · exact .inr rfl
  rw [ite_eq_right (by
    rw [Classical.not_not,List.all_eq_true]
    intro u m
    obtain ⟨v,e⟩ := shape u m
    rw [e]; simp [funded,debits]),ite_eq_right (by
    rw [List.any_eq_true]
    rintro ⟨u,m,h⟩
    obtain ⟨v,e⟩ := shape u m
    rw [e] at h; simp [solved] at h)]
  dsimp only
  rw [ite_eq_right (Classical.not_not.mpr typed)]
  split
  · exact .inl rfl
  · exact .inr rfl

/-- What `orderly` says. -/
structure Upgrade.Orderly (u : Upgrade) (keep : List String) : Prop where
  once : ((u.writes keep).map (·.1)).Nodup
  seated : seat ∈ (u.writes keep).map (·.1)
  held : seat ∈ u.old.tables.map (·.name)
  names : (u.fields.map (·.1)).Nodup
  plain : ∀ t ∈ (u.move keep).tables, t.name ∈ (u.writes keep).map (·.1) → t.value = .uint
  apart : ∀ t ∈ u.fresh keep, t ∉ u.old.tables.map (·.name)
  rules : ∀ i ∈ u.old.invariants, i.rule.within (u.old.tables.map (·.name)) = true
  tables : ∀ x t, (x,.table t) ∈ u.fields → t ∈ u.old.tables.map (·.name) ∧ t ∉ (u.writes keep).map (·.1)
  values : ∀ x e, (x,.value e) ∈ u.fields → e.within (u.old.tables.map (·.name)) = true ∧
    (e = .read (placeOf keep (x,.value e)) [] → placeOf keep (x,.value e) ∉ (u.writes keep).map (·.1))

theorem Upgrade.orderly_sound {u : Upgrade} {keep : List String} (h : u.orderly keep = true) : u.Orderly keep := by
  simp only [Upgrade.orderly,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem,List.all_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,r⟩,g⟩ := h
  refine ⟨a,b,c,d,fun t m w => (e t m).resolve_left fun n => ?_,fun t m w => ?_,r,fun x t m => ?_,fun x v m => ?_⟩
  · exact absurd (List.contains_iff_mem.mpr w) (by rw [n]; decide)
  · exact absurd (List.contains_iff_mem.mpr w) (by rw [f t m]; decide)
  · have := g _ m
    simp only [Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_true'] at this
    exact ⟨this.1,fun w => absurd (List.contains_iff_mem.mpr w) (by rw [this.2]; decide)⟩
  · have := g _ m
    simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,Bool.not_eq_true'] at this
    exact ⟨this.1,fun r w => this.2.elim (fun n => n r) fun n => absurd (List.contains_iff_mem.mpr w) (by rw [n]; decide)⟩

theorem writes_of {u : Upgrade} {keep : List String} {w : String × Expr} (m : w ∈ u.writes keep) :
    ∃ x, (x,.value w.2) ∈ u.fields ∧ w.1 = placeOf keep (x,.value w.2) ∧ w.2 ≠ .read w.1 [] := by
  obtain ⟨⟨x,c⟩,ml,h⟩ := List.mem_filterMap.mp m
  cases c with
  | table t => cases h
  | value e =>
    dsimp only at h
    split at h
    · cases h
    · next ne => cases h; exact ⟨x,ml,rfl,ne⟩

theorem lookup_mem {α : Type} {x : String} {c : α} {fs : List (String × α)} (h : fs.lookup x = some c) : (x,c) ∈ fs := by
  induction fs with
  | nil => cases h
  | cons l fs ih =>
    obtain ⟨y,d⟩ := l
    rw [List.lookup_cons] at h
    cases e : x == y with
    | true => rw [e] at h; cases beq_iff_eq.mp e; cases h; exact List.mem_cons_self
    | false => rw [e] at h; exact List.mem_cons_of_mem _ (ih h)

/-- The state of the changed storage, where `s` stands for the storage before. The new places held anything. -/
def Upgrade.moved (u : Upgrade) (keep : List String) (s : State) : State := s.update (settings s (u.writes keep))

/-- Every table of the new version is in the place that `carry` names. -/
theorem Upgrade.moved_state {u : Upgrade} {keep : List String} (O : u.Orderly keep) (s : State) {x x' : String}
    (h : (u.carry keep).lookup x = some x') (ks : List Nat) (key : (∃ e, u.fields.lookup x = some (.value e)) → ks = []) :
    u.state s x ks = u.moved keep s x' ks := by
  have find : ∃ c, u.fields.lookup x = some c ∧ x' = placeOf keep (x,c) := by
    unfold Upgrade.carry at h
    generalize u.fields = fs at h ⊢
    induction fs with
    | nil => cases h
    | cons l fs ih =>
      obtain ⟨y,c⟩ := l
      rw [List.map_cons,List.lookup_cons] at h
      rw [List.lookup_cons]
      cases e : x == y with
      | true => rw [e] at h; cases beq_iff_eq.mp e; cases h; exact ⟨c,rfl,rfl⟩
      | false => rw [e] at h; exact ih h
  obtain ⟨c,hc,rfl⟩ := find
  have mem : (x,c) ∈ u.fields := lookup_mem hc
  unfold Upgrade.state Upgrade.moved
  rw [hc]
  cases c with
  | table t => exact (update_other (.inr (O.tables x t mem).2) s).symm
  | value e =>
    cases key ⟨e,hc⟩
    dsimp only
    rw [ite_eq_left rfl]
    by_cases same : e = .read (placeOf keep (x,.value e)) []
    · rw [update_other (.inr ((O.values x e mem).2 same)) s]
      generalize placeOf keep (x,.value e) = y at same
      subst same
      rfl
    · have w : (placeOf keep (x,.value e),e) ∈ u.writes keep :=
        List.mem_filterMap.mpr ⟨_,mem,ite_eq_right same⟩
      exact (update_mine O.once w s).symm

/-- What the old tables become does not depend on anything else in the storage. -/
theorem Upgrade.state_within {u : Upgrade} {keep : List String} (O : u.Orderly keep)
    (same : ∀ t ∈ u.old.tables.map (·.name), s t = s' t) : u.state s = u.state s' := by
  funext x ks
  unfold Upgrade.state
  cases h : u.fields.lookup x with
  | none => rfl
  | some c =>
    have mem : (x,c) ∈ u.fields := lookup_mem h
    cases c with
    | table t => dsimp only; rw [same t (O.tables x t mem).1]
    | value e =>
      dsimp only
      rw [e.eval_within (c := nobody) (c' := nobody) (env := []) (env' := []) same (O.values x e mem).1]

/-- The changing method starts in a valid state, if the version before left one. -/
theorem Upgrade.move_valid {u : Upgrade} {keep : List String} (O : u.Orderly keep)
    (same : ∀ t ∈ u.old.tables.map (·.name), s t = s' t) (valid : Valid u.old s) : Valid (u.move keep) s' := by
  refine ⟨fun t m ks => ?_,fun i m => ?_⟩
  · rcases List.mem_append.mp m with m | m
    · rw [← same t.name (List.mem_map_of_mem m)]; exact valid.1 t m ks
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
      rfl
  · have m := (List.mem_filter.mp m).1
    exact Rule.holds_within same (O.rules i m) (valid.2 i m)

set_option exponentiation.threshold 600 in
/-- One call of the method that changes the storage. It asks only that the version before has given up its place. -/
theorem Upgrade.move_flow {u : Upgrade} {keep : List String} (O : u.Orderly keep) {s : State} {c : Ctx} {x : Nat}
    (address : x < 2^160) (free : c.value = 0) (turn : s seat [] / 2^160 = u.number) (typed : Typed (u.move keep).tables s)
    (total : ∀ t e, (t,.value e) ∈ u.fields → (e.eval s nobody []).isSome = true) :
    (u.move keep).enter s c (.method (u.mover keep).canonical [x]) = .done ⟨u.moved keep s,[],[]⟩ ∨
      (u.move keep).enter s c (.method (u.mover keep).canonical [x]) = .stuck := by
  have olds (t : String) (_ : t ∈ u.old.tables.map (·.name)) : s t = s t := rfl
  have all : ∀ w ∈ u.writes keep, w.2.within (u.old.tables.map (·.name)) = true := fun w m =>
    have ⟨y,my,_⟩ := writes_of m
    (O.values y w.2 my).1
  have some_ : ∀ w ∈ u.writes keep, (w.2.eval s nobody []).isSome = true := fun w m =>
    have ⟨y,my,_⟩ := writes_of m
    total y w.2 my
  have take : accepts (u.mover keep).inputs [x] = true := by
    simp [accepts,flat,Upgrade.mover,Slot.accepts,Ty.has,Ty.bound,Wire.carries,address]
  have test : (vacant u.number).eval s c [x] = some 1 := by
    simp only [vacant,Spec.held,Expr.eval,evalAll,Op.apply,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    rw [ite_eq_right (Nat.ne_of_gt (Nat.two_pow_pos 160))]
    simp only [Option.bind_some,turn,ite_true]
  have after : Typed (u.move keep).tables (s.update (settings s (u.writes keep))) := by
    intro t m ks
    by_cases w : ks = [] ∧ t.name ∈ (u.writes keep).map (·.1)
    · rw [O.plain t m w.2]; rfl
    · rw [update_other (by
        by_cases k : ks = []
        · exact .inr fun h => w ⟨k,h⟩
        · exact .inl k)]
      exact typed t m ks
  have start_ : (u.move keep).enter s c (.method (u.mover keep).canonical [x]) =
      finish (u.move keep) false [] [] {state := s, env := [x], updates := settings s (u.writes keep)} := by
    unfold Spec.enter
    have hit : (u.move keep).methods.find? (·.canonical == (u.mover keep).canonical) = some (u.mover keep) :=
      List.find?_cons_of_pos (beq_self_eq_true _)
    dsimp only
    rw [hit]
    dsimp only
    unfold Method.flow
    rw [ite_eq_right (by simp [take]),ite_eq_right (by simp [free])]
    change (Body.step u.line [] (.require (vacant u.number) .empty) (writing u.line (u.writes keep))).run _ _ _ _ _ _ = _
    rw [Body.run,Step.run]
    simp only [Frame.eval,test]
    exact writing_run all some_ olds
  rw [start_]
  unfold finish
  rw [ite_eq_right (by simp [accepts,flat])]
  dsimp only
  have filled : u.writes keep ≠ [] := fun e => by have := O.seated; rw [e] at this; cases this
  rcases settings_commit (p := u.move keep) O.once filled after with e | e <;> rw [e]
  · exact .inl rfl
  · exact .inr rfl

/-- Without an unknown a commit gives the updated state, or none. -/
theorem commit_plain {p : Spec} {us : List Update} {t : State} (some_ : us ≠ [])
    (plain : us.any (fun u => solved (deltas us u.table u.keys)) = false) (h : commit p false s us = .ok t) :
    t = s.update us := by
  unfold commit at h
  rw [ite_eq_right (by simp [some_])] at h
  split at h
  · contradiction
  split at h
  · contradiction
  rw [ite_eq_right (by rw [plain]; decide)] at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · cases h; rfl
  · contradiction

/-- A successful call of the method that upgrades comes from the authority, and it writes the seat and nothing else. -/
theorem entry_success {p : Spec} {g : Upgradeable} {n : Nat} {sig : String} {args : List Nat} {r : Outcome}
    (find : p.methods.find? (·.canonical == sig) = some (g.entry n)) (closed : g.who.within ts = true)
    (h : p.enter s c (.method sig args) = .done r) :
    ∃ x, args = [x] ∧ x < 2^160 ∧ g.Allows s c ∧ r = ⟨s.update [⟨seat,[],.set (seated n x)⟩],[],[]⟩ := by
  unfold Spec.enter at h
  dsimp only at h
  rw [find] at h
  dsimp only at h
  unfold Method.flow at h
  split at h
  · contradiction
  next take =>
  split at h
  · contradiction
  next free =>
  have take := Classical.not_not.mp take
  obtain ⟨x,rfl,small⟩ : ∃ x, args = [x] ∧ x < 2^160 := by
    have shape : args.length = 1 := by
      simp only [accepts,Bool.and_eq_true,beq_iff_eq] at take
      exact take.1.symm
    match args,shape with
    | [x],_ =>
      refine ⟨x,rfl,?_⟩
      simp only [accepts,Bool.and_eq_true] at take
      have := take.2
      simp [flat,Upgradeable.entry,Slot.accepts,Ty.has,Ty.bound] at this
      exact this.1
  have who := g.who.eval_within (c := c) (env := [x]) (c' := nobody) (env' := []) (s := s) (s' := s) (fun _ _ => rfl) closed
  change (Body.step g.line [] (.require (.op .eq (.ctx .sender) g.who) .empty)
    (.step g.line [] (.write seat [] (.set (.op .add (.lit (n * 2^160)) (.var 0)))) .stop)).run _ _ _ _ _ _ = _ at h
  rw [Body.run,Step.run] at h
  simp only [Frame.eval,Expr.eval,who,Option.bind_eq_bind,Option.bind_some,Op.apply] at h
  cases e : g.who.eval s nobody [] with
  | none => rw [e] at h; cases h
  | some v =>
    rw [e] at h
    simp only [Option.bind_some] at h
    by_cases mine : Ctx.get c .sender = v
    · rw [ite_eq_left mine] at h
      rw [Body.run,Step.run] at h
      simp only [Frame.evalAll,evalAll,Change.eval,Frame.eval,Expr.eval,Option.map_eq_map,Option.bind_eq_bind,
        Option.bind_some,Op.apply,List.getElem?_cons_zero,Option.map_some,Body.run,List.nil_append] at h
      unfold finish at h
      split at h
      · contradiction
      split at h
      · next t ok =>
        cases h
        refine ⟨x,rfl,small,⟨by rw [e,← mine]; rfl,?_⟩,?_⟩
        · exact Classical.not_not.mp fun v => free ⟨v,rfl⟩
        · rw [commit_plain (List.cons_ne_nil _ _) (by simp [deltas,solved]) ok]; rfl
      · contradiction
      · contradiction
    · rw [ite_eq_right mine] at h
      cases h

end
end Hence.Core.Spec
