import Hence.Core.Theory.Run
import Hence.Core.Theory.Alone

/-!
What a contract can ask others for, read from its source. `Body.requests` goes through every step of every branch, and each kind of step
has its own case: a new one does not compile until somebody has decided what it asks for.
-/
namespace Hence.Core.Spec

/-- The calls in a body: the line, the target, what is called, and who can come in meanwhile. -/
structure Ask where
  line : Nat
  target : Expr
  sig : Signature
  during : List String

def Step.requests (line : Nat) : Step → List Ask
  | .bind _ => [] | .choose .. => [] | .require .. => [] | .write .. => [] | .emit .. => []
  | .call target sig _ _ _ during _ => [⟨line,target,sig,during⟩]
  | .send .. => [] | .create .. => []

def Body.requests : Body → List Ask
  | .stop => [] | .ret _ => []
  | .step line _ s rest => s.requests line ++ rest.requests
  | .branch _ _ yes no rest => yes.requests ++ no.requests ++ rest.requests
  | .inline _ _ _ _ body rest => body.requests ++ rest.requests

/-- Pays ether without calling a method. -/
def Step.pays : Step → Bool
  | .bind _ => false | .choose .. => false | .require .. => false | .write .. => false | .emit .. => false
  | .call .. => false | .send .. => true | .create .. => false

def Body.pays : Body → Bool
  | .stop => false | .ret _ => false
  | .step _ _ s rest => s.pays || rest.pays
  | .branch _ _ yes no rest => yes.pays || no.pays || rest.pays
  | .inline _ _ _ _ body rest => body.pays || rest.pays

/-- The payments in a body that call no method: the line, and who can come in meanwhile. -/
def Step.payments (line : Nat) : Step → List (Nat × List String)
  | .bind _ => [] | .choose .. => [] | .require .. => [] | .write .. => [] | .emit .. => []
  | .call .. => [] | .send _ _ _ during _ => [(line,during)] | .create .. => []

def Body.payments : Body → List (Nat × List String)
  | .stop => [] | .ret _ => []
  | .step line _ s rest => s.payments line ++ rest.payments
  | .branch _ _ yes no rest => yes.payments ++ no.payments ++ rest.payments
  | .inline _ _ _ _ body rest => body.payments ++ rest.payments

/-- Every request on the way has the property `Q`, if every state that others leave behind while they can come in has the property `K`. -/
def Flow.Every (K : State → Prop) (Q : Request → Prop) : Flow → Prop
  | .done _ | .fail _ | .stuck => True
  | .call q w k => Q q ∧ ∀ s r, (w.isSome = true → K s) → (k s r).Every K Q

theorem Flow.Every.goes {K : State → Prop} {Q : Request → Prop} : ∀ {f : Flow} {xs : List Act} {o : Outcome}, f.Every K Q → f.Goes xs o →
    (∀ x ∈ xs, x.left.isSome = true → K x.state) → ∀ x ∈ xs, Q x.request
  | .done _, [], _, _, _, _ => nofun
  | .call q w k, x :: xs, o, e, g, back => by
    intro y m
    rcases List.mem_cons.mp m with rfl | m
    · exact g.1.1 ▸ e.1
    · exact (e.2 _ _ fun some_ => back x List.mem_cons_self (by rw [g.1.2]; simpa using some_)).goes g.2 (fun z k => back z (List.mem_cons_of_mem _ k)) y m
  | .done _, _ :: _, _, _, g, _ | .fail _, _, _, _, g, _ | .stuck, _, _, _, g, _ => by simp [Flow.Goes] at g
  | .call .., [], _, _, g, _ => by simp [Flow.Goes] at g

theorem Flow.Shut.left : ∀ {f : Flow} {xs : List Act} {o : Outcome}, f.Shut → f.Goes xs o → ∀ x ∈ xs, x.left = none
  | .done _, [], _, _, _ => nofun
  | .call q w k, x :: xs, o, e, g => by
    intro y m
    rcases List.mem_cons.mp m with rfl | m
    · rw [g.1.2,e.1]; rfl
    · exact (e.2 _ _).left g.2 y m
  | .done _, _ :: _, _, _, g | .fail _, _, _, _, g | .stuck, _, _, _, g => by simp [Flow.Goes] at g
  | .call .., [], _, _, g => by simp [Flow.Goes] at g

/-- A request comes from one of these calls. Where the source names a field as its target, or an entry of a table by constant keys, it is
    the value there in a state of which `K` is known. -/
def Request.From (K : State → Prop) (as : List Ask) (pays : Bool) : Request → Prop
  | .call to _ sig args _ => ∃ a ∈ as, a.sig = sig ∧ (∃ s, K s ∧ ∀ g ks, a.target = .read g (ks.map .lit) → to = s g ks) ∧ accepts sig.inputs args = true
  | .send .. => pays = true
  | .create .. => True

variable {p : Core.Spec} {first : Bool} {c : Ctx} {Q : Request → Prop} {K : State → Prop}

theorem evalAll_lits {s : State} {c : Ctx} {env : List Nat} : ∀ ks : List Nat, evalAll s c env (ks.map .lit) = some ks
  | [] => rfl
  | k :: ks => by simp [evalAll,Expr.eval,evalAll_lits ks]

private theorem step_every {st : Step} {line : Nat} (all : ∀ q : Request, q.From K (st.requests line) st.pays → Q q) {next : Frame → Flow}
    (go : ∀ g : Frame, K g.state → (next g).Every K Q) :
    ∀ f : Frame, K f.state → (st.run p first c f next).Every K Q := by
  intro f here
  cases st with
  | bind e => dsimp only [Step.run]; split; · exact go _ here
              · trivial
  | choose k test =>
    dsimp only [Step.run]; split
    · exact go _ here
    · split <;> trivial
  | require test why => dsimp only [Step.run]; split; · trivial
                        · trivial
                        · exact go _ here
  | write table keys change => dsimp only [Step.run]; split; · exact go _ here
                               · trivial
  | emit event es =>
    dsimp only [Step.run]; split
    · split
      · exact go _ here
      · trivial
    · trivial
  | call target sig es value trust during why =>
    dsimp only [Step.run]; split
    next to _ _ tos _ _ =>
      have there : ∀ g ks, target = .read g (ks.map .lit) → to = f.state g ks := fun g ks e => by
        subst e; simpa [Frame.eval,Expr.eval,evalAll_lits] using tos.symm
      split
      · trivial
      next ok =>
        have typed := (Classical.not_not.mp ok).1
        split
        · refine ⟨all _ ⟨_,List.mem_singleton.mpr rfl,rfl,⟨f.state,here,there⟩,typed⟩,fun t r _ => ?_⟩
          cases r with
          | failed => trivial
          | returned rs => dsimp only; split; · exact go _ here
                           · trivial
        next shut =>
          split
          · refine ⟨all _ ⟨_,List.mem_singleton.mpr rfl,rfl,⟨f.state,here,there⟩,typed⟩,fun t r back => ?_⟩
            cases r with
            | failed => trivial
            | returned rs => dsimp only; split; · exact go _ (back rfl)
                             · trivial
          · trivial
          · trivial
    · trivial
  | send target value gas during why =>
    dsimp only [Step.run]; split
    · split
      · trivial
      · split
        · refine ⟨all _ (show Step.pays _ = true from rfl),fun t r _ => ?_⟩
          cases r with
          | failed => trivial
          | returned _ => exact go _ here
        · split
          · refine ⟨all _ (show Step.pays _ = true from rfl),fun t r back => ?_⟩
            cases r with
            | failed => trivial
            | returned _ => exact go _ (back rfl)
          · trivial
          · trivial
    · trivial
  | create name inputs es value why =>
    dsimp only [Step.run]; split
    · split
      · trivial
      · refine ⟨all _ trivial,fun t r _ => ?_⟩
        dsimp only
        split
        · split
          · exact go _ here
          · trivial
        · trivial
    · trivial

theorem Request.From.mono {as bs : List Ask} {m n : Bool} (sub : ∀ a ∈ as, a ∈ bs) (pays : m = true → n = true) : ∀ {q : Request}, q.From K as m → q.From K bs n
  | .call .., ⟨a,m,e⟩ => ⟨a,sub a m,e⟩
  | .send .., h => pays h
  | .create .., h => h

private theorem body_every (b : Body) (all : ∀ q : Request, q.From K b.requests b.pays → Q q) :
    ∀ {back : List Nat → Frame → Flow} {next : Frame → Flow}, (∀ vs (g : Frame), K g.state → (back vs g).Every K Q) → (∀ g : Frame, K g.state → (next g).Every K Q) →
      ∀ f : Frame, K f.state → (b.run p first c f back next).Every K Q := by
  induction b with
  | stop => exact fun _ go => go
  | ret es =>
    intro back next ret _ f here
    dsimp only [Body.run]; split
    · exact ret _ f here
    · trivial
  | step line names st rest ih =>
    intro back next ret go
    exact step_every (line := line) (fun q h => all q (h.mono (fun _ m => List.mem_append_left _ m) (by simp +contextual [Body.pays])))
      (ih (fun q h => all q (h.mono (fun _ m => List.mem_append_right _ m) (by simp +contextual [Body.pays]))) ret go)
  | branch line test yes no rest iy in_ ir =>
    intro back next ret go f here
    have join : ∀ g : Frame, K g.state → (rest.run p first c {g with env := f.env} back next).Every K Q :=
      fun g k => ir (fun q h => all q (h.mono (fun _ m => List.mem_append_right _ m) (by simp +contextual [Body.pays]))) ret go _ k
    dsimp only [Body.run]; split
    · trivial
    · exact in_ (fun q h => all q (h.mono (fun _ m => List.mem_append_left _ (List.mem_append_right _ m)) (by simp +contextual [Body.pays]))) ret join f here
    · exact iy (fun q h => all q (h.mono (fun _ m => List.mem_append_left _ (List.mem_append_left _ m)) (by simp +contextual [Body.pays]))) ret join f here
  | inline line name names args body rest ib ir =>
    intro back next ret go f here
    have after (vs : List Nat) : ∀ g : Frame, K g.state → (rest.run p first c {g with env := f.env ++ vs} back next).Every K Q :=
      fun g k => ir (fun q h => all q (h.mono (fun _ m => List.mem_append_right _ m) (by simp +contextual [Body.pays]))) ret go _ k
    dsimp only [Body.run]; split
    · trivial
    · exact ib (fun q h => all q (h.mono (fun _ m => List.mem_append_left _ m) (by simp +contextual [Body.pays]))) after (after []) _ here

private theorem finish_every (outs : List Slot) (vs : List Nat) (f : Frame) : (finish p first outs vs f).Every K Q := by
  unfold finish; split
  · trivial
  · split <;> trivial

theorem Method.every {m : Method} (all : ∀ q : Request, q.From K m.body.requests m.body.pays → Q q)
    (s : State) (here : K s) (args : List Nat) : (m.flow p first s c args).Every K Q := by
  unfold Method.flow; split
  · trivial
  · split
    · trivial
    · exact body_every m.body all (fun vs f _ => finish_every m.outputs vs f) (fun f _ => finish_every m.outputs [] f) _ here

/-- All calls of a contract to others. The constructor makes none. -/
def asks (p : Core.Spec) : List Ask := (p.methods ++ p.receive.toList).flatMap (·.body.requests)
def payments (p : Core.Spec) : List (Nat × List String) := (p.methods ++ p.receive.toList).flatMap (·.body.payments)
def pays (p : Core.Spec) : Bool := (p.methods ++ p.receive.toList).any (·.body.pays)

theorem enter_every {s : State} {i : Input} (here : K s) : (p.enter s c i).Every K (Request.From K (asks p) (pays p)) := by
  have each {m : Method} (mem : m ∈ p.methods ++ p.receive.toList) (args : List Nat) : (m.flow p false s c args).Every K (Request.From K (asks p) (pays p)) :=
    Method.every (fun q h => h.mono (fun a k => List.mem_flatMap.mpr ⟨m,mem,k⟩) fun k => List.any_eq_true.mpr ⟨m,mem,k⟩) s here args
  unfold Spec.enter; split
  · trivial
  · split
    · next e => exact each (by simp [e]) _
    · trivial
  · split
    · next e => exact each (List.mem_append_left _ (List.mem_of_find?_eq_some e)) _
    · trivial

/-- **Every request of a contract comes from a call in its source.** -/
theorem enter_from {s : State} {i : Input} {xs : List Act} {o : Outcome} (here : K s) (h : (p.enter s c i).Goes xs o)
    (back : ∀ x ∈ xs, x.left.isSome = true → K x.state) : ∀ x ∈ xs, x.request.From K (asks p) (pays p) :=
  (enter_every here).goes h back

end Hence.Core.Spec
