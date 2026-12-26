import Hence.Core.Spec.Sealed

/-!
A lock that the contract keeps in its own storage. Every method that writes a table first asks for a condition on fields
without keys, such as `unlocked == 1`. While the condition is false, nobody can write the table, and nobody can write the
fields of the condition either. Methods that do not ask may stay open: they write other tables. Like `Spec.sealed` this is
read off the text of the methods, and no word of the language is needed for it.
-/
namespace Hence.Core
namespace Spec

/-- Its value depends on nothing but fields without keys. -/
def Expr.flat : Expr → Bool
  | .lit _ => true
  | .var _ | .ctx _ => false
  | .read _ keys => keys.isEmpty
  | .op _ x y => x.flat && y.flat
  | .ite x y z => x.flat && y.flat && z.flat

/-- The fields that such a condition reads. -/
def Expr.fields : Expr → List String
  | .lit _ | .var _ | .ctx _ => []
  | .read T _ => [T]
  | .op _ x y => x.fields ++ y.fields
  | .ite x y z => x.fields ++ (y.fields ++ z.fields)

theorem Expr.flat_eval {s t : State} {c d : Ctx} {env env' : List Nat} : ∀ e : Expr, e.flat = true →
    (∀ F ∈ e.fields, t F [] = s F []) → e.eval t d env' = e.eval s c env
  | .lit _, _, _ => rfl
  | .read T keys, h, same => by
    obtain rfl := List.isEmpty_iff.mp h
    simp only [Expr.eval,evalAll,Option.pure_def,Option.bind_eq_bind,Option.bind_some,same T List.mem_cons_self]
  | .op _ x y, h, same => by
    simp only [Expr.flat,Bool.and_eq_true] at h
    rw [Expr.eval,Expr.eval,Expr.flat_eval x h.1 fun F m => same F (List.mem_append_left _ m),
      Expr.flat_eval y h.2 fun F m => same F (List.mem_append_right _ m)]
  | .ite x y z, h, same => by
    simp only [Expr.flat,Bool.and_eq_true] at h
    rw [Expr.eval,Expr.eval,Expr.flat_eval x h.1.1 fun F m => same F (List.mem_append_left _ m),
      Expr.flat_eval y h.1.2 fun F m => same F (List.mem_append_right _ (List.mem_append_left _ m)),
      Expr.flat_eval z h.2 fun F m => same F (List.mem_append_right _ (List.mem_append_right _ m))]

/-- The body asks for one of these conditions before anybody else can change the state. -/
def Body.latch (es : List Expr) : Body → Bool
  | .stop | .ret _ => false
  | .step _ _ (.require test _) rest => es.contains test || rest.latch es
  | .step _ _ (.call _ _ _ _ _ during _) rest | .step _ _ (.send _ _ _ during _) rest => during.isEmpty && rest.latch es
  | .step _ _ _ rest => rest.latch es
  | .branch _ _ yes no _ => yes.latch es && no.latch es
  | .inline _ _ _ _ body _ => body.latch es

/-- The conditions on fields without keys that `latch` can find in the body. -/
def Body.latches : Body → List Expr
  | .stop | .ret _ => []
  | .step _ _ (.require test _) rest => if test.flat && !test.fields.isEmpty then test :: rest.latches else rest.latches
  | .step _ _ (.call _ _ _ _ _ during _) rest | .step _ _ (.send _ _ _ during _) rest => if during.isEmpty then rest.latches else []
  | .step _ _ _ rest => rest.latches
  | .branch _ _ yes no _ => yes.latches ++ no.latches
  | .inline _ _ _ _ body _ => body.latches

/-- None of these conditions is true. -/
def Shut (es : List Expr) (s : State) : Prop := ∀ e ∈ es, e.eval s nobody [] = some 0

/-- The flow cannot succeed, whatever the answers are, and it opens nothing. -/
def Flow.Dead : Flow → Prop
  | .done _ => False
  | .fail _ | .stuck => True
  | .call _ none k => ∀ t a, (k t a).Dead
  | .call _ (some _) _ => False

theorem Flow.Dead.leaves {T : String} {s : State} : ∀ {f : Flow}, f.Dead → f.Leaves T s
  | .done _, h => h.elim
  | .fail _, _ | .stuck, _ => trivial
  | .call _ none _, h => fun t a => (h t a).leaves
  | .call _ (some _) _, h => h.elim

variable {p : Core.Spec} {first : Bool} {c : Ctx} {es : List Expr} {s : State}

/-- Not a call that leaves methods open. -/
private def Closed : Step → Prop
  | .call _ _ _ _ _ during _ | .send _ _ _ during _ => during = []
  | _ => True

private abbrev Ends (s : State) (next : Frame → Flow) : Prop := ∀ g : Frame, g.state = s → (next g).Dead

private theorem step_dead {st : Step} (closed : Closed st) {next : Frame → Flow}
    (go : Ends s next) : Ends s fun f => st.run p first c f next := by
  intro f here
  cases st with
  | call target sig as value trust during why =>
    obtain rfl : during = [] := closed
    dsimp only [Step.run]
    repeat' first
      | trivial
      | exact go _ here
      | (intro t a; dsimp only)
      | split
    all_goals contradiction
  | send target value gas during why =>
    obtain rfl : during = [] := closed
    dsimp only [Step.run]
    repeat' first
      | trivial
      | exact go _ here
      | (intro t a; dsimp only)
      | split
    all_goals contradiction
  | bind | choose | require | write | emit | create =>
    dsimp only [Step.run]
    repeat' first
      | trivial
      | exact go _ here
      | (intro t a; dsimp only)
      | split

private theorem body_dead (flat : ∀ e ∈ es, e.flat = true) (shut : Shut es s) (b : Body) (h : b.latch es = true) :
    ∀ {back : List Nat → Frame → Flow} {next : Frame → Flow}, Ends s fun f => b.run p first c f back next := by
  induction b with
  | stop | ret => cases h
  | step line names st rest ih =>
    intro back next f here
    cases st with
    | require test why =>
      simp only [Body.latch,Bool.or_eq_true] at h
      rcases h with h | h
      · have mem : test ∈ es := by simpa using h
        have no : f.eval c test = some 0 := by
          unfold Frame.eval
          rw [Expr.flat_eval (s := s) (c := nobody) (env := []) test (flat test mem) fun F _ => by rw [here]]
          exact shut test mem
        change ((Step.require test why).run p first c f _).Dead
        dsimp only [Step.run]; rw [no]; trivial
      · exact step_dead (st := .require test why) trivial (ih h) f here
    | call target sig as value trust during why =>
      simp only [Body.latch,Bool.and_eq_true,List.isEmpty_iff] at h
      exact step_dead (st := .call target sig as value trust during why) h.1 (ih h.2) f here
    | send target value gas during why =>
      simp only [Body.latch,Bool.and_eq_true,List.isEmpty_iff] at h
      exact step_dead (st := .send target value gas during why) h.1 (ih h.2) f here
    | bind | choose | write | emit | create =>
      refine step_dead ?_ (ih h) f here
      trivial
  | branch line test yes no rest iy in_ ir =>
    intro back next f here
    simp only [Body.latch,Bool.and_eq_true] at h
    dsimp only [Body.run]; split
    · trivial
    · exact in_ h.2 f here
    · exact iy h.1 f here
  | inline line name names args body rest ib ir =>
    intro back next f here
    dsimp only [Body.run]; split
    · trivial
    · next vs _ => exact ib h {f with env := vs} here

theorem Method.dead {m : Method} (flat : ∀ e ∈ es, e.flat = true) (shut : Shut es s) (h : m.body.latch es = true)
    (args : List Nat) : (m.flow p first s c args).Dead := by
  unfold Method.flow; split
  · trivial
  · split
    · trivial
    · exact body_dead flat shut m.body h _ rfl

end Spec

/-- All such conditions of the methods. -/
def Spec.latches (p : Spec) : List Spec.Expr := (p.methods.flatMap (·.body.latches)).eraseDups

/-- The table and the fields of the conditions. -/
def Spec.behind (es : List Spec.Expr) (T : String) : List String := T :: es.flatMap Spec.Expr.fields

/-- While these conditions are false, no entry writes the table or a field of the conditions. -/
def Spec.latched (p : Spec) (es : List Spec.Expr) (T : String) : Bool :=
  let ok := fun (m : Spec.Method) => m.body.latch es || (Spec.behind es T).all m.body.spares
  es.all (·.flat) && p.methods.all ok && p.receive.all ok

theorem Spec.latched_leaves {p : Spec} {es : List Spec.Expr} {T : String} (h : p.latched es T = true) {s : Spec.State}
    (shut : Spec.Shut es s) (c : Spec.Ctx) (i : Spec.Input) : ∀ X ∈ Spec.behind es T, (p.enter s c i).Leaves X s := by
  simp only [Spec.latched,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true] at h
  have one {m : Spec.Method} (ok : m.body.latch es = true ∨ ∀ X ∈ Spec.behind es T, m.body.spares X = true) (args : List Nat) :
      ∀ X ∈ Spec.behind es T, (m.flow p false s c args).Leaves X s := fun X mem =>
    ok.elim (fun a => (Spec.Method.dead h.1.1 shut a args).leaves) fun a => Spec.Method.same (a X mem) s args
  intro X mem
  cases i with
  | invalid => trivial
  | plain =>
    unfold Spec.enter; dsimp only; split
    · next m e => exact one (by have := h.2; rw [e] at this; simpa using this) [] X mem
    · trivial
  | method sig args =>
    unfold Spec.enter; dsimp only; split
    · next m e => exact one (h.1.2 m (List.mem_of_find?_eq_some e)) args X mem
    · trivial

theorem Spec.Shut.same {es : List Spec.Expr} {T : String} (flat : ∀ e ∈ es, e.flat = true) {s t : Spec.State} (h : Spec.Shut es s)
    (same : ∀ X ∈ Spec.behind es T, Spec.Same X s t) : Spec.Shut es t := fun e m =>
  (Spec.Expr.flat_eval (s := s) (c := Spec.nobody) (env := []) e (flat e m) fun F f =>
    same F (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e,m,f⟩)) []).trans (h e m)

/-- What stays the same between two states while the methods `ms` are open: tables that none of them writes, and tables
    behind a lock that is closed in the first state. -/
structure Spec.Stills (p : Spec) (ms : List String) (s t : Spec.State) : Prop where
  sealed : ∀ T, p.sealed ms T = true → Spec.Same T s t
  latched : ∀ es T, p.latched es T = true → Spec.Shut es s → ∀ X ∈ Spec.behind es T, Spec.Same X s t

theorem Spec.Stills.refl (p : Spec) (ms : List String) (s : Spec.State) : p.Stills ms s s :=
  ⟨fun _ _ _ => rfl,fun _ _ _ _ _ _ _ => rfl⟩

end Hence.Core
