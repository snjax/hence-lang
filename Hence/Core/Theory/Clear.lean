import Hence.Core.Theory.Sure

/-!
Two of the premises of `sure_of` by computation. `clear p` goes through each method and notes which tables were written so far and
how. If no entry is written again after an assignment to it, and none is assigned after another update, no two updates clash. Two
entries count as different only by a fixed key, as in `reserve[0]` and `reserve[1]`, so a method that is not clear may still be right. `even p` says that each `nondecreasing` always has a value.
-/
namespace Hence.Core.Spec

variable {p : Core.Spec} {first : Bool} {c : Ctx}

def Delta.sets : Delta → Bool
  | .set _ => true
  | _ => false
def Change.sets : Change → Bool
  | .set _ => true
  | _ => false

/-- The entries written so far, by the keys that are numbers in the text. `true` stands for an assignment. -/
abbrev Seen := List (String × Bool × List (Option Nat))

def Expr.fixed : Expr → Option Nat
  | .lit n => some n
  | _ => none

/-- These keys are of the form `ns`. -/
def Matches : List (Option Nat) → List Nat → Prop
  | n :: ns, k :: ks => (∀ m, n = some m → k = m) ∧ Matches ns ks
  | _, _ => True

/-- One of the keys is fixed in both and not the same. -/
def differ : List (Option Nat) → List (Option Nat) → Bool
  | some a :: as, some b :: bs => a != b || differ as bs
  | _ :: as, _ :: bs => differ as bs
  | _, _ => false

theorem differ_apart : ∀ {as bs : List (Option Nat)} {ks : List Nat}, Matches as ks → Matches bs ks → as.length = ks.length → bs.length = ks.length →
    differ as bs = false
  | [], _, _, _, _, _, _ => by simp [differ]
  | _ :: _, [], _, _, _, _, _ => by simp [differ]
  | a :: as, b :: bs, [], _, _, h, _ => by simp at h
  | a :: as, b :: bs, k :: ks, ha, hb, la, lb => by
    have rest := differ_apart ha.2 hb.2 (by simpa using la) (by simpa using lb)
    cases a with
    | none => simpa [differ] using rest
    | some x => cases b with
      | none => simpa [differ] using rest
      | some y =>
        have hx := ha.1 x rfl
        have hy := hb.1 y rfl
        simp only [differ,rest,Bool.or_false,bne_eq_false_iff_eq]; omega

theorem match_eval {s : State} {c : Ctx} {env : List Nat} : ∀ {es : List Expr} {ks : List Nat}, evalAll s c env es = some ks →
    Matches (es.map (·.fixed)) ks ∧ (es.map (·.fixed)).length = ks.length
  | [], ks, h => by simp [evalAll] at h; subst h; simp [Matches]
  | e :: es, ks, h => by
    simp only [evalAll,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨n,hn,ns,hs,rfl⟩ := h
    have ⟨a,b⟩ := match_eval hs
    refine ⟨⟨fun m hm => ?_,a⟩,by simpa using b⟩
    cases e with
    | lit x => simp [Expr.fixed] at hm; simp [Expr.eval] at hn; omega
    | _ => simp [Expr.fixed] at hm

/-- The writes after this step, or nothing if two of them can clash or a `?` asks for the only solution. -/
def Step.scan (seen : Seen) : Step → Option Seen
  | .write table keys change =>
    if seen.any (fun w => w.1 == table && (w.2.1 || change.sets) && !differ w.2.2 (keys.map (·.fixed))) then none
    else some ((table,change.sets,keys.map (·.fixed)) :: seen)
  | .choose .only _ => none
  -- A call with a window stores the writes before it goes out.
  | .call _ _ _ _ _ during _ | .send _ _ _ during _ => some (if during.isEmpty then seen else [])
  | _ => some seen
/-- The writes where the body ends, and those where it returns. -/
def Body.scan (seen : Seen) : Body → Option (Seen × Seen)
  | .stop => some (seen,[])
  | .ret _ => some ([],seen)
  | .step _ _ s rest => (s.scan seen).bind rest.scan
  | .branch _ _ yes no rest => (yes.scan seen).bind fun a => (no.scan seen).bind fun b => (rest.scan (a.1 ++ b.1)).map fun d =>
    (d.1,a.2 ++ b.2 ++ d.2)
  | .inline _ _ _ _ body rest => (body.scan seen).bind fun a => rest.scan (a.1 ++ a.2)
def clear (p : Core.Spec) : Bool :=
  ((p.creation :: p.methods ++ p.receive.toList).all fun m => m.body.known && (m.body.scan []).isSome) && p.creation.body.refused.isEmpty

def Body.only : Body → Bool
  | .stop | .ret _ => false
  | .step _ _ s rest => (match s with | .choose .only _ => true | _ => false) || rest.only
  | .branch _ _ yes no rest => yes.only || no.only || rest.only
  | .inline _ _ _ _ body rest => body.only || rest.only

/-- Why a source is not clear: the entry and the reason. -/
def unclear (p : Core.Spec) : List (String × String) :=
  (("constructor",p.creation) :: p.methods.map (fun m => (m.canonical,m)) ++ p.receive.toList.map (("receive()",·))).filterMap fun (entry,m) =>
    if !m.body.known then some (entry,"a ? in the state gets its value from the invariants")
    else if let some (_,why) := if entry == "constructor" then m.body.refused.head? else none then some (entry,why)
    else if (m.body.scan []).isSome then none
    else some (entry,if m.body.only then "a ? asks for the only solution" else "two updates may meet in one entry")

/-- The line of the first `?` that gets its value from the invariants. -/
def Body.blank : Body → Option Nat
  | .stop | .ret _ => none
  | .step n _ s rest => if s.known then rest.blank else some n
  | .branch _ _ yes no rest => yes.blank <|> no.blank <|> rest.blank
  | .inline _ _ _ _ body rest => body.blank <|> rest.blank

/-- `scan` with the line of the step where it stops. -/
def Body.halt (seen : Seen) : Body → Except Nat (Seen × Seen)
  | .stop => .ok (seen,[])
  | .ret _ => .ok ([],seen)
  | .step n _ s rest => match s.scan seen with | some x => rest.halt x | none => .error n
  | .branch _ _ yes no rest => do
    let (a,b) := (← yes.halt seen,← no.halt seen)
    let d ← rest.halt (a.1 ++ b.1)
    return (d.1,a.2 ++ b.2 ++ d.2)
  | .inline _ _ _ _ body rest => do let a ← body.halt seen; rest.halt (a.1 ++ a.2)

/-- Where a method is not clear. Only for a report. -/
def Method.unclearAt (m : Method) : Option Nat :=
  m.body.blank <|> match m.body.halt [] with | .error n => some n | .ok _ => none

/-- The updates are among those noted, and none of them clash. -/
structure Frame.Noted (seen : Seen) (f : Frame) : Prop where
  plain : Plain f.updates = true
  among : ∀ u ∈ f.updates, ∃ ns, (u.table,u.delta.sets,ns) ∈ seen ∧ Matches ns u.keys ∧ ns.length = u.keys.length
  apart : ∀ t ks, Spec.clash (deltas f.updates t ks) = false

theorem Frame.Noted.none {seen : Seen} {f : Frame} (h : f.updates = []) : f.Noted seen := by
  constructor <;> simp [h,Plain,deltas,Spec.clash,assigned]

theorem Frame.Noted.more {a b : Seen} {f : Frame} (h : f.Noted a) (le : a ⊆ b) : f.Noted b := ⟨h.plain,fun u m => (h.among u m).imp fun _ x => ⟨le x.1,x.2⟩,h.apart⟩

theorem noted_write {seen : Seen} {f : Frame} {t : String} {ks : List Nat} {ns : List (Option Nat)} {d : Delta} (h : f.Noted seen) (known : d.known = true)
    (fits : Matches ns ks ∧ ns.length = ks.length) (free : seen.any (fun w => w.1 == t && (w.2.1 || d.sets) && !differ w.2.2 ns) = false) :
    ({f with updates := f.updates ++ [⟨t,ks,d⟩]} : Frame).Noted ((t,d.sets,ns) :: seen) := by
  have old := h.plain
  refine ⟨?_,fun u m => ?_,fun T K => ?_⟩
  · simp only [Plain,List.all_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at old ⊢
    exact ⟨old,known⟩
  · rcases List.mem_append.mp m with m | m
    · exact (h.among u m).imp fun _ x => ⟨List.mem_cons_of_mem _ x.1,x.2⟩
    · cases List.mem_singleton.mp m; exact ⟨ns,List.mem_cons_self,fits⟩
  · have was := h.apart T K
    by_cases here : t = T ∧ ks = K
    · obtain ⟨rfl,rfl⟩ := here
      have join : deltas (f.updates ++ [⟨t,ks,d⟩]) t ks = deltas f.updates t ks ++ [d] := by simp [deltas]
      have each : ∀ x ∈ deltas f.updates t ks, x.sets = false ∧ d.sets = false := by
        intro x m
        simp only [deltas,List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq] at m
        obtain ⟨u,⟨mu,rfl,rfl⟩,rfl⟩ := m
        obtain ⟨old,at_,fit,len⟩ := h.among u mu
        have := List.any_eq_false.mp free _ at_
        simpa [differ_apart fit fits.1 len fits.2] using this
      rw [join]
      cases e : deltas f.updates t ks with
      | nil => cases d <;> simp [Spec.clash,assigned]
      | cons x xs =>
        have no : assigned (deltas f.updates t ks ++ [d]) = [] := by
          simp only [assigned,List.filterMap_eq_nil_iff,List.mem_append,List.mem_singleton]
          have last := (each x (by simp [e])).2
          rintro y (m | rfl)
          · have := (each y m).1; cases y <;> simp_all [Delta.sets]
          · cases y <;> simp_all [Delta.sets]
        rw [e] at no; simp only [Spec.clash,no]; rfl
    · have join : deltas (f.updates ++ [⟨t,ks,d⟩]) T K = deltas f.updates T K := by
        simp only [deltas,List.filter_append,List.map_append]
        have : (t == T && ks == K) = false := by simpa using here
        simp [this]
      show Spec.clash (deltas (f.updates ++ [⟨t,ks,d⟩]) T K) = false
      rw [join]; exact was

theorem commit_clear {seen : Seen} {f : Frame} (h : f.Noted seen) : commit (loose p) first f.state f.updates ≠ .stuck := by
  intro stuck
  obtain ⟨_,clash | ⟨_,_,rest⟩⟩ := commit_stuck stuck
  · exact clash (apart_clears.mp fun u _ => h.apart u.table u.keys)
  · rw [h.plain] at rest
    exact rest.2 ⟨(changes_plain h.plain).mpr fun T ks => result_after ..,⟨rest.1,fun _ m => nomatch m⟩,.inr fun _ m => nomatch m⟩

theorem step_clear {st : Step} {f : Frame} {xs : List Act} {next : Frame → Flow} {a b : Seen} (k : st.known = true) (h : st.scan a = some b)
    (noted : f.Noted a) (go : ∀ g ys, g.Noted b → ¬ (next g).Sticks ys) : ¬ (st.run (loose p) first c f next).Sticks xs := by
  have same {g : Frame} {n : Seen} {vs : List Nat} (h : g.Noted n) : (g.bind vs).Noted n := ⟨h.plain,h.among,h.apart⟩
  cases st with
  | bind e =>
    cases (Option.some.inj h : a = b)
    unfold Step.run; dsimp only; split <;> first | exact sticks_fail | exact go _ _ (same noted)
  | choose best test =>
    have : best ≠ .only ∧ a = b := by cases best <;> simp_all [Step.scan]
    obtain ⟨not,rfl⟩ := this
    unfold Step.run; dsimp only
    split
    · exact go _ _ (same noted)
    · split
      · next both => exact (not both.1).elim
      · exact sticks_fail
  | require test why =>
    cases (Option.some.inj h : a = b)
    unfold Step.run; dsimp only; split <;> first | exact sticks_fail | exact go _ _ noted
  | write table keys change =>
    unfold Step.run; dsimp only
    split
    · next ks d ea eb =>
      have facts : d.known = true ∧ d.sets = change.sets := by
        cases change with
        | solve => cases k
        | _ => simp only [Change.eval,Option.map_eq_map,Option.map_eq_some_iff] at eb; obtain ⟨_,_,rfl⟩ := eb; exact ⟨rfl,rfl⟩
      simp only [Step.scan] at h
      split at h
      · cases h
      · next free =>
        cases h
        refine go _ _ ?_
        rw [← facts.2] at free ⊢
        exact noted_write noted facts.1 (match_eval ea) (Bool.eq_false_iff.mpr free)
    · exact sticks_fail
  | emit event es =>
    cases (Option.some.inj h : a = b)
    unfold Step.run; dsimp only
    split
    · split
      · exact go _ _ ⟨noted.plain,noted.among,noted.apart⟩
      · exact sticks_fail
    · exact sticks_fail
  | call target sig es value trust during why =>
    have h := Option.some.inj h
    have answer {g : Frame} {r : Reply} {ys : List Act} {bad : Failure} {said : List UInt8 → Failure} (e : g.Noted b) : ¬ Flow.Sticks
        (match r with | .returned rs => if accepts sig.outputs rs then next (g.bind rs) else .fail bad | .failed data => .fail (said data)) ys := by
      cases r with
      | failed => exact sticks_fail
      | returned rs =>
        dsimp only
        split
        · exact go _ _ ⟨e.plain,e.among,e.apart⟩
        · exact sticks_fail
    unfold Step.run; dsimp only
    split
    · split
      · exact sticks_fail
      split
      · next none_ =>
        subst none_; cases (h : a = b)
        intro stuck
        cases xs with
        | nil => exact stuck.elim
        | cons x xs => exact answer noted stuck.2
      · intro stuck
        cases now : commit (loose p) first f.state f.updates with
        | fail => rw [now] at stuck; exact sticks_fail stuck
        | stuck => exact commit_clear noted now
        | ok t =>
          rw [now] at stuck
          cases xs with
          | nil => exact stuck.elim
          | cons x xs => exact answer (g := {f with state := x.state, updates := []}) (.none rfl) stuck.2
    · exact sticks_fail
  | send target value gas during why =>
    have h := Option.some.inj h
    have answer {g : Frame} {r : Reply} {ys : List Act} (e : g.Noted b) :
        ¬ Flow.Sticks (match r with | .returned _ => next g | .failed said => .fail (why.eval p f c said)) ys := by
      cases r with
      | failed => exact sticks_fail
      | returned rs => exact go _ _ e
    unfold Step.run; dsimp only
    split
    · split
      · exact sticks_fail
      split
      · next none_ =>
        subst none_; cases (h : a = b)
        intro stuck
        cases xs with
        | nil => exact stuck.elim
        | cons x xs => exact answer noted stuck.2
      · intro stuck
        cases now : commit (loose p) first f.state f.updates with
        | fail => rw [now] at stuck; exact sticks_fail stuck
        | stuck => exact commit_clear noted now
        | ok t =>
          rw [now] at stuck
          cases xs with
          | nil => exact stuck.elim
          | cons x xs => exact answer (g := {f with state := x.state, updates := []}) (.none rfl) stuck.2
    · exact sticks_fail
  | create name inputs es value why =>
    cases (Option.some.inj h : a = b)
    unfold Step.run; dsimp only
    split
    · split
      · exact sticks_fail
      · intro stuck
        cases xs with
        | nil => exact stuck.elim
        | cons x xs =>
          have stuck := stuck.2
          revert stuck
          dsimp only
          split
          · split <;> first | exact sticks_fail | exact go _ _ (same noted)
          · exact sticks_fail
    · exact sticks_fail

theorem body_clear {body : Body} {f : Frame} {xs : List Act} {back : List Nat → Frame → Flow} {next : Frame → Flow} {a : Seen} {b : Seen × Seen}
    (k : body.known = true) (h : body.scan a = some b) (noted : f.Noted a) (hb : ∀ vs g ys, g.Noted b.2 → ¬ (back vs g).Sticks ys)
    (hn : ∀ g ys, g.Noted b.1 → ¬ (next g).Sticks ys) : ¬ (body.run (loose p) first c f back next).Sticks xs := by
  induction body generalizing f xs back next a b with
  | stop => cases h; exact hn _ _ noted
  | ret es => cases h; unfold Body.run; split <;> first | exact sticks_fail | exact hb _ _ _ noted
  | step line names s rest ih =>
    simp only [Body.known,Bool.and_eq_true] at k
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    exact step_clear k.1 hx noted fun g ys n => ih k.2 h n hb hn
  | branch line test yes no rest iy inn ir =>
    simp only [Body.known,Bool.and_eq_true] at k
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp h
    have join (g : Frame) (ys : List Act) (n : g.Noted (x.1 ++ y.1)) := ir (f := {g with env := f.env}) (xs := ys) k.2 hz ⟨n.plain,n.among,n.apart⟩
      (fun vs g ys n => hb vs g ys (n.more (List.subset_append_right ..))) hn
    unfold Body.run; dsimp only
    split
    · exact sticks_fail
    · exact inn k.1.2 hy noted (fun vs g ys n => hb vs g ys (n.more ((List.subset_append_right ..).trans (List.subset_append_left ..))))
        fun g ys n => join g ys (n.more (List.subset_append_right ..))
    · exact iy k.1.1 hx noted (fun vs g ys n => hb vs g ys (n.more ((List.subset_append_left ..).trans (List.subset_append_left ..))))
        fun g ys n => join g ys (n.more (List.subset_append_left ..))
  | inline line name names args body rest ib ir =>
    simp only [Body.known,Bool.and_eq_true] at k
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    have after (vs : List Nat) (g : Frame) (ys : List Act) (n : g.Noted (x.1 ++ x.2)) :=
      ir (f := {g with env := f.env ++ vs}) (xs := ys) k.2 h ⟨n.plain,n.among,n.apart⟩ hb hn
    unfold Body.run; dsimp only
    split
    · exact sticks_fail
    · next vs _ =>
      exact ib (f := {f with env := vs}) k.1 hx ⟨noted.plain,noted.among,noted.apart⟩
        (fun vs g ys n => after vs g ys (n.more (List.subset_append_right ..))) fun g ys n => after [] g ys (n.more (List.subset_append_left ..))

theorem method_clear {m : Method} {s : State} {args : List Nat} {xs : List Act} (k : m.body.known = true) (h : (m.body.scan []).isSome = true) :
    ¬ (m.flow (loose p) first s c args).Sticks xs := by
  obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp h
  have ends {n : Seen} {vs : List Nat} {g : Frame} {ys : List Act} (n : g.Noted n) : ¬ (finish (loose p) first m.outputs vs g).Sticks ys := by
    unfold finish
    split
    · exact sticks_fail
    · split
      · exact sticks_done
      · exact sticks_fail
      · next now => exact (commit_clear n now).elim
  unfold Method.flow
  split
  · exact sticks_fail
  split
  · exact sticks_fail
  exact body_clear (f := {state := s, env := args}) k h (.none rfl) (fun _ _ _ n => ends n) fun _ _ n => ends n

theorem free_clear {m : Method} (h : (m.body.known && (m.body.scan []).isSome) = true) : m.Free p first :=
  fun _ _ _ _ _ _ _ => method_clear (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h).2

/-- Without the invariants nothing gets stuck in a source that is clear. -/
theorem free_all (h : clear p = true) : Free p :=
  have each (m : Method) (mem : m ∈ p.creation :: p.methods ++ p.receive.toList) {first} : m.Free p first := free_clear (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 m mem)
  ⟨each _ (by simp),fun m mem => each m (by simp [mem]),fun m (mem : p.receive = some m) => each m (by simp [mem])⟩

/-! ### Fractions that always have a value -/

mutual
/-- No subtraction, no division except by a number that is not zero, and no variable. -/
def Expr.whole : Expr → Bool
  | .lit _ | .ctx _ => true
  | .var _ => false
  | .read _ keys => wholes keys
  | .op .sub _ _ => false
  | .op .div x (.lit n) | .op .mod x (.lit n) => x.whole && n != 0
  | .op .div _ _ | .op .mod _ _ => false
  | .op _ x y => x.whole && y.whole
  | .ite q x y => q.whole && x.whole && y.whole
def wholes : List Expr → Bool
  | [] => true
  | e :: es => e.whole && wholes es
end

mutual
theorem whole_some {s : State} {c : Ctx} {env : List Nat} : ∀ e : Expr, e.whole = true → ∃ n, e.eval s c env = some n
  | .lit n, _ => ⟨n,by simp [Expr.eval]⟩
  | .ctx a, _ => ⟨c.get a,by simp [Expr.eval]⟩
  | .var _, h => by simp [Expr.whole] at h
  | .read t keys, h => by
    obtain ⟨ks,e⟩ := wholes_some (s := s) (c := c) (env := env) keys (by simpa [Expr.whole] using h)
    exact ⟨s t ks,by simp [Expr.eval,e]⟩
  | .ite q x y, h => by
    simp only [Expr.whole,Bool.and_eq_true] at h
    obtain ⟨a,ha⟩ := whole_some (s := s) (c := c) (env := env) q h.1.1
    obtain ⟨b,hb⟩ := whole_some (s := s) (c := c) (env := env) x h.1.2
    obtain ⟨d,hd⟩ := whole_some (s := s) (c := c) (env := env) y h.2
    by_cases z : a = 0
    · exact ⟨d,by simp [Expr.eval,ha,hd,z]⟩
    · exact ⟨b,by simp [Expr.eval,ha,hb,z]⟩
  | .op o x y, h => by
    have plain (hx : x.whole = true) (hy : y.whole = true) (all : ∀ a b, ∃ n, o.apply a b = some n) : ∃ n, (Expr.op o x y).eval s c env = some n := by
      obtain ⟨a,ha⟩ := whole_some (s := s) (c := c) (env := env) x hx
      obtain ⟨b,hb⟩ := whole_some (s := s) (c := c) (env := env) y hy
      obtain ⟨n,hn⟩ := all a b
      exact ⟨n,by simp [Expr.eval,ha,hb,hn]⟩
    cases o with
    | sub => simp [Expr.whole] at h
    | div | mod =>
      cases y with
      | lit n =>
        simp only [Expr.whole,Bool.and_eq_true,bne_iff_ne,ne_eq] at h
        obtain ⟨a,ha⟩ := whole_some (s := s) (c := c) (env := env) x h.1
        simp [Expr.eval,ha,Op.apply,h.2]
      | _ => simp [Expr.whole] at h
    | _ => simp only [Expr.whole,Bool.and_eq_true] at h; exact plain h.1 h.2 fun a b => ⟨_,rfl⟩
theorem wholes_some {s : State} {c : Ctx} {env : List Nat} : ∀ es : List Expr, wholes es = true → ∃ ns, evalAll s c env es = some ns
  | [], _ => ⟨[],by simp [evalAll]⟩
  | e :: es, h => by
    simp only [wholes,Bool.and_eq_true] at h
    obtain ⟨n,hn⟩ := whole_some (s := s) (c := c) (env := env) e h.1
    obtain ⟨ns,hs⟩ := wholes_some (s := s) (c := c) (env := env) es h.2
    exact ⟨n :: ns,by simp [evalAll,hn,hs]⟩
end

def even (p : Core.Spec) : Bool := p.invariants.all fun i => match i.rule with
  | .grows a b => a.whole && b.whole
  | _ => true

theorem steady_even (h : even p = true) : Steady p := by
  intro s _ i m
  have := List.all_eq_true.mp h i m
  cases e : i.rule with
  | grows a b =>
    simp only [e,Bool.and_eq_true] at this
    obtain ⟨x,hx⟩ := whole_some (s := s) (c := nobody) (env := []) a this.1
    obtain ⟨y,hy⟩ := whole_some (s := s) (c := nobody) (env := []) b this.2
    exact ⟨x,y,x,y,hx,hy,hx,hy,Nat.le_refl _⟩
  | _ => trivial

/-- **What the engine has to prove for a source that is clear and even**: its invariants as claims over the source without them. -/
theorem sure_kept (h : (clear p && even p) = true) (kept : Fulfils (loose p) (ruled p)) : Sure p := by
  simp only [Bool.and_eq_true] at h
  have ⟨each,silent⟩ := Bool.and_eq_true_iff.mp h.1
  refine sure_of (Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun m mem => ?_,silent⟩) (steady_even h.2) kept (free_all h.1)
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp each m mem)).1

/-- The same with a proof for each entry, as `hence_keeps` finds them. -/
theorem sure_entries (h : (clear p && even p) = true) (start : p.creation.Starts (loose p) (ruled p))
    (each : ∀ m ∈ p.methods, m.Safe (loose p) (ruled p) m.canonical) (pay : ∀ m ∈ p.receive, m.Safe (loose p) (ruled p) "receive()") : Sure p :=
  sure_kept h (fulfils (p := loose p) start each pay)

/-- The entry `i` keeps the invariants, whatever the requires allow. Each entry can be proved in a file of its own. -/
def KeptAt (p : Core.Spec) (i : Nat) : Prop := match (allEntries p)[i]? with
  | some (_,true,m) => m.Starts (loose p) (ruled p)
  | some (name,false,m) => m.Safe (loose p) (ruled p) name
  | none => True

/-- A flow that changes no table keeps whatever holds of the state. -/
theorem Flow.keeps_still {I : State → Prop} {K : State → State → Prop} (same : ∀ s, K s s) :
    ∀ {f : Flow} {s : State}, (∀ T, f.Leaves T s) → I s → f.Keeps I K s
  | .done r, s, h, i => by
    have e : r.state = s := funext fun T => funext (h T)
    exact ⟨e ▸ i,e ▸ same s⟩
  | .fail _, _, _, _ | .stuck, _, _, _ => trivial
  | .call _ none k, _, h, i => fun t a _ => Flow.keeps_still same (fun T => h T t a) i
  | .call _ (some w) k, s, h, i => by
    have e : w.state = s := funext fun T => funext (h T).1
    exact ⟨e ▸ i,e ▸ same s,fun t a j _ => Flow.keeps_still same (fun T => (h T).2 t a) j⟩

/-- A method that writes nothing keeps every claim, however many there are. -/
theorem Method.safe_still {m : Method} {cs : List Claim} {entry : String} (none_ : m.body.writes = []) : m.Safe p cs entry := by
  intro s c args _ v k fits pays
  have h := Flow.keeps_still (I := fun s => Valid p s ∧ Claimed cs s) (K := Kept cs entry) (fun _ no => absurd rfl no)
    (fun T => Method.same (p := p) (first := false) (c := c) (T := T) (m := m) (by rw [Body.spares,none_]; rfl) s args) ⟨v,k⟩
  unfold Method.flow at h
  rw [ite_eq_right (not_not_intro fits),ite_eq_right (by rcases pays with z | z <;> simp [z])] at h
  exact h

/-- The entry `i` is a method that writes nothing. -/
def still (p : Core.Spec) (i : Nat) : Bool := match (allEntries p)[i]? with
  | some (_,false,m) => m.body.writes.isEmpty
  | _ => false

theorem kept_still {i : Nat} (h : still p i = true) : KeptAt p i := by
  unfold still at h; unfold KeptAt
  split at h
  · next e => rw [e]; exact Method.safe_still (List.isEmpty_iff.mp h)
  · contradiction

theorem kept_none {P : Nat → Prop} : ∀ i, i < 0 → P i := fun _ h => absurd h (Nat.not_lt_zero _)
theorem kept_more {P : Nat → Prop} {n : Nat} (h : ∀ i, i < n → P i) (one : P n) (i : Nat) (lt : i < n + 1) : P i :=
  if e : i = n then e ▸ one else h i (by omega)

/-- All of them together. -/
theorem sure_at (h : (clear p && even p) = true) (all : ∀ i, i < (allEntries p).length → KeptAt p i) : Sure p := by
  have at_ : ∀ e ∈ allEntries p, if e.2.1 then e.2.2.Starts (loose p) (ruled p) else e.2.2.Safe (loose p) (ruled p) e.1 := by
    intro e m
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp m
    have := all i lt
    unfold KeptAt at this
    rw [List.getElem?_eq_getElem lt] at this
    generalize (allEntries p)[i] = e at this ⊢
    obtain ⟨name,_ | _,m⟩ := e <;> simpa using this
  exact sure_entries h (by simpa using at_ ("constructor",true,p.creation) (by simp [allEntries]))
    (fun m k => by simpa using at_ (m.canonical,false,m) (by simp [allEntries,k]))
    (fun m k => by simpa using at_ ("receive()",false,m) (by simp [allEntries,Option.mem_def.mp k]))

/-- The same with the freedom of each method apart, for those that are not clear. -/
theorem sure_each (h : (known p && even p) = true) (creation : p.creation.Free p true) (methods : ∀ m ∈ p.methods, m.Free p false)
    (receive : ∀ m ∈ p.receive, m.Free p false) (start : p.creation.Starts (loose p) (ruled p))
    (each : ∀ m ∈ p.methods, m.Safe (loose p) (ruled p) m.canonical) (pay : ∀ m ∈ p.receive, m.Safe (loose p) (ruled p) "receive()") : Sure p :=
  sure_of (Bool.and_eq_true_iff.mp h).1 (steady_even (Bool.and_eq_true_iff.mp h).2) (fulfils (p := loose p) start each pay)
    ⟨creation,methods,receive⟩

end Hence.Core.Spec
