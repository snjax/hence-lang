import Hence.Core.Theory.Unknown

/-!
Methods as a reader of a theorem expects them. `Does` speaks about successful
evaluations and lists of updates. `Reads` says the same with the numbers of
`Expr.val`, with the bounds of arguments and results written out, and with the
new value of every entry. Everything here computes on a concrete method, so
`simp` turns it into the conditions of the source. States of the contract
appear only through their entries and through `view`, which gives them the
names of the source.
-/
namespace Hence.Core.Spec

/-! ### Calls to others -/

/-- A call to another contract, and its answer. -/
structure Asked (σ : Type) where
  request : Request
  reply : Reply
  /-- If other methods were open meanwhile: the state that the others found and the one that they left. -/
  between : Option (σ × σ) := none

/-- What was asked and what the answer was. -/
abbrev Asked.said {σ : Type} (x : Asked σ) : Request × Reply := (x.request,x.reply)
@[inherit_doc Asked.said] abbrev Act.said (x : Act) : Request × Reply := (x.request,x.reply)

/-- The call with the states in the words of the source. -/
def Act.seen {σ : Type} (view : State → σ) (x : Act) : Asked σ := ⟨x.request,x.reply,x.left.map fun t => (view t,view x.state)⟩

/-- The first of the calls is this one, with some answer. -/
def Asks {σ : Type} (q : Request) (between : Option (σ × σ)) (ds : List (Asked σ)) (next : Reply → List (Asked σ) → Prop) : Prop :=
  ∃ answer rest, ds = ⟨q,answer,between⟩ :: rest ∧ next answer rest

theorem asks_never {σ : Type} {q : Request} {b : Option (σ × σ)} {ds : List (Asked σ)} : Asks q b ds (fun _ _ => False) ↔ False := by simp [Asks]
theorem named_never {n : String} : Named n (fun _ => False) ↔ False := by simp [Named]

/-! ### The state afterwards -/

/-- What is true of the state `t` that the updates leave. -/
def Results (p : Core.Spec) (first : Bool) (us : List Update) (s t : State) : Prop :=
  match us, first with
  | [], false => Entries [] s t p.tables
  | us, first => Clears us ∧ Funded us s us ∧ (match Plain us with
    | true => Entries us s t p.tables ∧ Holds p t ∧ (first = true ∨ Steps s t p.invariants)
    | false => Finds p first us s t)

theorem commit_results {p : Core.Spec} {first : Bool} {us : List Update} {s t : State} (names : (p.tables.map (·.name)).Nodup)
    (tidy : Tidy p.tables s) (far : Beyond p.tables s t) (i : inside p.tables us = true) :
    commit p first s us = .ok t ↔ Results p first us s t := by
  have full (h : us ≠ [] ∨ first = true) : commit p first s us = .ok t ↔ Clears us ∧ Funded us s us ∧ (match Plain us with
      | true => Entries us s t p.tables ∧ Holds p t ∧ (first = true ∨ Steps s t p.invariants)
      | false => Finds p first us s t) := by
    cases known : Plain us with
    | false => rw [commit_best known,apart_clears,best_here names far tidy i]
    | true =>
      rw [commit_known known h,apart_clears,becomes_entries i,steps_iff,valid_here names far tidy]
      simp [far]
  unfold Results
  split
  · have e := becomes_entries (s := s) (t := t) i
    have same (T ks) : after [] T ks (s T ks) = s T ks := after_elsewhere (by simp)
    rw [commit_none]
    constructor
    · rintro rfl; exact (e.mp fun T ks => (same T ks).symm).1
    · exact fun h => funext fun T => funext fun ks => (e.mpr ⟨h,far⟩ T ks).trans (same T ks)
  · next no =>
    refine full ?_
    cases us with
    | cons => exact .inl (by simp)
    | nil => cases first with
      | true => exact .inr rfl
      | false => exact (no rfl rfl).elim

/-! ### Steps -/

def Change.Def (s : State) (c : Ctx) (env : List Nat) : Change → Prop
  | .set e | .add e | .sub e => e.Def s c env
  | .solve _ => True

def Change.val (s : State) (c : Ctx) (env : List Nat) : Change → Delta
  | .set e => .set (e.val s c env)
  | .add e => .add (e.val s c env)
  | .sub e => .sub (e.val s c env)
  | .solve k => .solve k

theorem Change.eval_val {f : Frame} {c : Ctx} {k : Change} {d : Delta} :
    k.eval f c = some d ↔ k.Def f.state c f.env ∧ d = k.val f.state c f.env := by
  have through (e : Expr) (g : Nat → Delta) (inj : ∀ a b, g a = g b → a = b) :
      (g <$> f.eval c e) = some d ↔ e.Def f.state c f.env ∧ d = g (e.val f.state c f.env) := by
    simp only [Option.map_eq_map,Option.map_eq_some_iff,Frame.eval,e.eval_val]
    constructor
    · rintro ⟨a,⟨h,rfl⟩,rfl⟩; exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩; exact ⟨_,⟨h,rfl⟩,rfl⟩
  cases k with
  | set e => exact through e .set fun _ _ h => by cases h; rfl
  | add e => exact through e .add fun _ _ h => by cases h; rfl
  | sub e => exact through e .sub fun _ _ h => by cases h; rfl
  | solve k => simp [Change.eval,Change.Def,Change.val,eq_comm]

/-- Already a name or a number, so it needs no other name. -/
def Expr.atom : Expr → Bool
  | .lit _ | .var _ | .ctx _ => true
  | .read .. | .op .. | .ite .. => false

/-- `Rest`, for calls in the words of the source. -/
abbrev After (σ : Type) := Frame → List (Asked σ) → Prop

def Step.Reads {σ : Type} (view : State → σ) (p : Core.Spec) (first : Bool) (c : Ctx) (names : List String) (f : Frame) (xs : List (Asked σ))
    (next : After σ) : Step → Prop
  | .bind e => e.Def f.state c f.env ∧ (match e.atom with
    | true => next (f.bind [e.val f.state c f.env]) xs
    | false => Let (label names) (e.val f.state c f.env) fun v => next (f.bind [v]) xs)
  | .choose k test => Named (label names) fun n =>
      k.Picks (fun n => test.Says f.state c (f.env ++ [n])) n ∧ next (f.bind [n]) xs
  | .require test _ => test.Def f.state c f.env ∧ test.Cond f.state c f.env ∧ next f xs
  | .write table keys change => Defs f.state c f.env keys ∧ change.Def f.state c f.env ∧
      next {f with updates := f.updates ++ [⟨table,vals f.state c f.env keys,change.val f.state c f.env⟩]} xs
  | .emit event es => Defs f.state c f.env es ∧ (match p.events.find? (·.name == event) with
      | some d => Sized (flat (d.inputs.map Prod.fst)) (vals f.state c f.env es)
      | none => False) ∧ next {f with logs := f.logs ++ [⟨event,vals f.state c f.env es⟩]} xs
  | .call target sig es value trust during _ => target.Def f.state c f.env ∧ Defs f.state c f.env es ∧
      value.Def f.state c f.env ∧ Sized (flat sig.inputs) (vals f.state c f.env es) ∧ value.val f.state c f.env < 2^256 ∧
      (match during with
      | [] => Asks (.call (target.val f.state c f.env) (value.val f.state c f.env) sig (vals f.state c f.env es) trust)
          none xs fun r ys => Takes (flat sig.outputs) fun rs => r = .returned rs ∧ next (f.bind rs) ys
      | _ :: _ => ∃ seen, Beyond p.tables f.state seen ∧ Results p first f.updates f.state seen ∧
          ∃ left, Beyond p.tables seen left ∧ Holds p left ∧
          Asks (.call (target.val f.state c f.env) (value.val f.state c f.env) sig (vals f.state c f.env es) trust)
            (some (view seen,view left)) xs fun r ys => Takes (flat sig.outputs) fun rs =>
              r = .returned rs ∧ next ({f with state := left, updates := []}.bind rs) ys)
  | .send target value gas during _ => target.Def f.state c f.env ∧ value.Def f.state c f.env ∧ value.val f.state c f.env < 2^256 ∧
      (match during with
      | [] => Asks (.send (target.val f.state c f.env) (value.val f.state c f.env) gas) none xs fun r ys =>
          (∃ rs, r = .returned rs) ∧ next f ys
      | _ :: _ => ∃ seen, Beyond p.tables f.state seen ∧ Results p first f.updates f.state seen ∧
          ∃ left, Beyond p.tables seen left ∧ Holds p left ∧
          Asks (.send (target.val f.state c f.env) (value.val f.state c f.env) gas) (some (view seen,view left)) xs fun r ys =>
            (∃ rs, r = .returned rs) ∧ next {f with state := left, updates := []} ys)
  | .create name inputs es value _ => Defs f.state c f.env es ∧ value.Def f.state c f.env ∧
      Sized (flat inputs) (vals f.state c f.env es) ∧ value.val f.state c f.env < 2^256 ∧
      Asks (.create name inputs (vals f.state c f.env es) (value.val f.state c f.env)) none xs fun r ys =>
        Named (label names) fun a => r = .returned [a] ∧ a ≠ 0 ∧ a < 2^160 ∧ next (f.bind [a]) ys

/-- The step only computes and checks. -/
def Step.sums : Step → Bool
  | .bind _ | .choose .. | .require .. => true
  | .write .. | .emit .. | .call .. | .send .. | .create .. => false

def Body.sums : Body → Bool
  | .stop | .ret _ => true
  | .step _ _ s rest => s.sums && rest.sums
  | .branch _ _ yes no rest => yes.sums && no.sums && rest.sums
  | .inline _ _ _ _ body rest => body.sums && rest.sums

/-- The body can continue in more than one way. -/
def Body.splits : Body → Bool
  | .stop | .ret _ => false
  | .step _ _ _ rest => rest.splits
  | .branch .. => true
  | .inline _ _ _ _ body rest => body.splits || rest.splits

/-- Every way through the body returns `n` numbers. `last` is false in a block that something follows. -/
def Body.gives (n : Nat) (last : Bool) : Body → Bool
  | .stop => !last || n == 0
  | .ret es => es.length == n
  | .step _ _ _ rest => rest.gives n last
  | .branch _ _ yes no rest => yes.gives n false && no.gives n false && rest.gives n last
  | .inline _ _ _ _ _ rest => rest.gives n last

/-- Some numbers with these names. -/
def Names : List String → (List Nat → Prop) → Prop
  | [], q => q []
  | n :: ns, q => Named n fun v => Names ns fun vs => q (v :: vs)

/-- The rest of a method would be written out once for each way through a function. So its results get names if the
    function only computes. -/
def Body.shared (names : List String) (body : Body) : Bool := body.splits && body.sums && body.gives names.length true

def Body.Reads {σ : Type} (view : State → σ) (p : Core.Spec) (first : Bool) (c : Ctx) : Body → Frame → List (Asked σ) →
    (List Nat → After σ) → After σ → Prop
  | .stop, f, xs, _, next => next f xs
  | .ret es, f, xs, back, _ => Defs f.state c f.env es ∧ back (vals f.state c f.env es) f xs
  | .step _ names s rest, f, xs, back, next =>
    s.Reads view p first c names f xs fun g ys => rest.Reads view p first c g ys back next
  | .branch _ test yes no rest, f, xs, back, next =>
    let join : After σ := fun g ys => rest.Reads view p first c {g with env := f.env} ys back next
    test.Def f.state c f.env ∧ (test.Cond f.state c f.env ∧ yes.Reads view p first c f xs back join ∨
      ¬ test.Cond f.state c f.env ∧ no.Reads view p first c f xs back join)
  | .inline _ _ names args body rest, f, xs, back, next =>
    let after : List Nat → After σ := fun vs g ys => rest.Reads view p first c {g with env := f.env ++ vs} ys back next
    Defs f.state c f.env args ∧ (match body.shared names with
      | true => Names names fun rs => body.Reads view p first c {f with env := vals f.state c f.env args} xs
          (fun vs _ _ => rs = vs) (fun _ _ => rs = []) ∧ rest.Reads view p first c {f with env := f.env ++ rs} xs back next
      | false => body.Reads view p first c {f with env := vals f.state c f.env args} xs after (after []))

def Closes (σ : Type) (p : Core.Spec) (first : Bool) (outputs : List Slot) (o : Outcome) (vs : List Nat) : After σ := fun f xs =>
  Sized (flat outputs) vs ∧ xs = [] ∧ Results p first f.updates f.state o.state ∧ o.values = vs ∧ o.logs = f.logs

def Method.Reads {σ : Type} (view : State → σ) (p : Core.Spec) (first : Bool) (m : Method) (s : State) (c : Ctx) (args : List Nat)
    (xs : List (Asked σ)) (o : Outcome) : Prop :=
  Sized (flat m.inputs) args ∧ (match m.payable with | true => True | false => c.value = 0) ∧
    m.body.Reads view p first c {state := s, env := args} xs (Closes σ p first m.outputs o) (Closes σ p first m.outputs o [])

/-! ### Both relations agree -/

variable {p : Core.Spec} {first : Bool} {c : Ctx}

private theorem one {q : Nat → Prop} {f : Frame} {e : Expr} :
    (∃ v, f.eval c e = some v ∧ q v) ↔ e.Def f.state c f.env ∧ q (e.val f.state c f.env) := by
  simp only [Frame.eval,e.eval_val]
  exact ⟨fun ⟨_,⟨d,h⟩,n⟩ => ⟨d,h ▸ n⟩,fun ⟨d,n⟩ => ⟨_,⟨d,rfl⟩,n⟩⟩

private theorem many {q : List Nat → Prop} {f : Frame} {es : List Expr} :
    (∃ vs, f.evalAll c es = some vs ∧ q vs) ↔ Defs f.state c f.env es ∧ q (vals f.state c f.env es) := by
  simp only [Frame.evalAll,evalAll_vals]
  exact ⟨fun ⟨_,⟨d,h⟩,n⟩ => ⟨d,h ▸ n⟩,fun ⟨d,n⟩ => ⟨_,⟨d,rfl⟩,n⟩⟩

/-! What has to be known about a method and its state. All of it is computed or follows from the invariants. -/

/-- The step writes only to places of the tables. -/
def Step.closed (ts : List Table) : Step → Bool
  | .write table keys _ => ts.any fun x => x.name == table && keys.length == x.keys.length
  | _ => true

def Body.closed (ts : List Table) : Body → Bool
  | .stop | .ret _ => true
  | .step _ _ s rest => s.closed ts && rest.closed ts
  | .branch _ _ yes no rest => yes.closed ts && no.closed ts && rest.closed ts
  | .inline _ _ _ _ body rest => body.closed ts && rest.closed ts

/-- `s` is the state at entry, and `view` shows all entries of the tables. -/
structure Setting {σ : Type} (view : State → σ) (p : Core.Spec) (s : State) : Prop where
  names : (p.tables.map (·.name)).Nodup
  tidy : Tidy p.tables s
  exact_ : ∀ {t t' : State}, view t = view t' → Agree t t' p.tables

/-- Outside of the tables the state is still the one at entry, and the updates are inside. -/
structure Frame.Kept (ts : List Table) (s : State) (f : Frame) : Prop where
  state : Beyond ts s f.state
  updates : inside ts f.updates = true

/-- So are the states that others found and left. -/
def Far (p : Core.Spec) (s : State) (xs : List Act) : Prop :=
  ∀ x ∈ xs, ∀ t, x.left = some t → Beyond p.tables s t ∧ Beyond p.tables s x.state ∧ Valid p x.state ∧ Valid p t

theorem vals_length {s : State} {c : Ctx} {env : List Nat} : ∀ es : List Expr, (vals s c env es).length = es.length
  | [] => rfl
  | _ :: es => by simp [vals,vals_length es]

theorem Beyond.symm {ts : List Table} {s t : State} (a : Beyond ts s t) : Beyond ts t s := fun T ks no => (a T ks no).symm

variable {σ : Type} {view : State → σ} {s : State}

theorem Setting.same (w : Setting view p s) {t t' : State} (a : Beyond p.tables s t) (b : Beyond p.tables s t') (h : view t = view t') :
    t = t' := ((agree_eq a b).mpr (w.exact_ h)).symm

theorem Far.tail {x : Act} {xs : List Act} (h : Far p s (x :: xs)) : Far p s xs := fun y m => h y (List.mem_cons_of_mem _ m)

theorem answered_asks {q : Request} {xs : List Act} {n : Reply → List Act → Prop} {n' : Reply → List (Asked σ) → Prop} (far : Far p s xs)
    (h : ∀ r ys, Far p s ys → (n r ys ↔ n' r (ys.map (Act.seen view)))) :
    Answered q none xs (fun r _ ys => n r ys) ↔ Asks q none (xs.map (Act.seen view)) n' := by
  constructor
  · rintro ⟨x,ys,rfl,⟨a,b⟩,g⟩
    exact ⟨x.reply,_,by simp [Act.seen,a,b],(h _ _ far.tail).mp g⟩
  · rintro ⟨d,es,e,g⟩
    cases xs with
    | nil => cases e
    | cons x ys =>
      simp only [List.map_cons,Act.seen,List.cons.injEq,Asked.mk.injEq,Option.map_eq_none_iff] at e
      obtain ⟨⟨a,rfl,b⟩,rfl⟩ := e
      exact ⟨x,ys,rfl,⟨a,b⟩,(h _ _ far.tail).mpr g⟩

theorem answered_open {q : Request} {xs : List Act} {n : Reply → State → List Act → Prop} {n' : Reply → State → List (Asked σ) → Prop} {f : Frame}
    (w : Setting view p s) (kept : f.Kept p.tables s) (far : Far p s xs)
    (h : ∀ r u ys, Beyond p.tables s u → Far p s ys → (n r u ys ↔ n' r u (ys.map (Act.seen view)))) :
    (∃ t, commit p first f.state f.updates = .ok t ∧ Answered q (some t) xs n) ↔
      ∃ t, Beyond p.tables f.state t ∧ Results p first f.updates f.state t ∧ ∃ u, Beyond p.tables t u ∧ Holds p u ∧
        Asks q (some (view t,view u)) (xs.map (Act.seen view)) fun r ys => n' r u ys := by
  have tidy := kept.state.tidy w.names w.tidy
  constructor
  · rintro ⟨t,e,x,ys,rfl,⟨a,b⟩,g⟩
    obtain ⟨st,su,v⟩ := far x List.mem_cons_self t b
    have ft := kept.state.symm.trans st
    exact ⟨t,ft,(commit_results w.names tidy ft kept.updates).mp e,x.state,st.symm.trans su,(valid_tidy (su.tidy w.names w.tidy)).mp v.1,
      x.reply,_,by simp [Act.seen,a,b],(h _ _ _ su far.tail).mp g⟩
  · rintro ⟨t,ft,e,u,tu,_,d,es,m,g⟩
    cases xs with
    | nil => cases m
    | cons x ys =>
      simp only [List.map_cons,Act.seen,List.cons.injEq,Asked.mk.injEq] at m
      obtain ⟨⟨a,rfl,b⟩,rfl⟩ := m
      obtain ⟨t',left⟩ : ∃ t', x.left = some t' := by
        cases l : x.left with
        | none => simp [l] at b
        | some t' => exact ⟨t',rfl⟩
      obtain ⟨st,su,_⟩ := far x List.mem_cons_self t' left
      simp only [left,Option.map_some,Option.some.injEq,Prod.mk.injEq] at b
      have st' := kept.state.trans ft
      cases w.same st st' b.1
      cases w.same su (st'.trans tu) b.2
      exact ⟨t,(commit_results w.names tidy ft kept.updates).mpr e,x,ys,rfl,⟨a,left⟩,(h _ _ _ su far.tail).mpr g⟩

theorem step_reads {step : Step} {names : List String} {f : Frame} {xs : List Act} {next : Rest} {next' : After σ} (w : Setting view p s)
    (shut : step.closed p.tables = true) (kept : f.Kept p.tables s) (far : Far p s xs)
    (go : ∀ g ys, g.Kept p.tables s → Far p s ys → (next g ys ↔ next' g (ys.map (Act.seen view)))) :
    step.Does p first c f xs next ↔ step.Reads view p first c names f (xs.map (Act.seen view)) next' := by
  have same {vs : List Nat} : (f.bind vs).Kept p.tables s := ⟨kept.state,kept.updates⟩
  cases step with
  | bind e =>
    rw [Step.Does,one]
    rw [Step.Reads.eq_def]
    dsimp only
    refine and_congr_right fun _ => ?_
    rw [go _ _ same far]
    cases e.atom
    · exact (let_iff (q := fun v => next' (f.bind [v]) _)).symm
    · exact Iff.rfl
  | choose k test =>
    rw [Step.Does,Step.Reads,Named]
    simp only [Expr.true_says,go _ _ same far]
  | require test why =>
    rw [Step.Does,Step.Reads]
    have := Expr.yes_says (s := f.state) (c := c) (env := f.env) (e := test)
    rw [Frame.eval,this,and_assoc,go _ _ kept far]
  | write table keys change =>
    rw [Step.Does,Step.Reads,many]
    refine and_congr_right fun _ => ?_
    simp only [Change.eval_val]
    have fits (d : Delta) : ({f with updates := f.updates ++ [⟨table,vals f.state c f.env keys,d⟩]} : Frame).Kept p.tables s := by
      refine ⟨kept.state,?_⟩
      have old := kept.updates
      simp only [Step.closed] at shut
      simp only [inside,List.all_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at old ⊢
      exact ⟨old,by rw [vals_length]; exact shut⟩
    simp only [go _ _ (fits _) far]
    exact ⟨fun ⟨_,⟨d,h⟩,n⟩ => ⟨d,h ▸ n⟩,fun ⟨d,n⟩ => ⟨_,⟨d,rfl⟩,n⟩⟩
  | emit event es =>
    rw [Step.Does,Step.Reads,many]
    refine and_congr_right fun _ => ?_
    have logs (l : List Log) : ({f with logs := l} : Frame).Kept p.tables s := ⟨kept.state,kept.updates⟩
    simp only [go _ _ (logs _) far]
    cases p.events.find? (·.name == event) <;> simp [accepts_sized]
  | call target sig es value trust during why =>
    rw [Step.Does,one,many,one]
    simp only [accepts_sized,and_assoc]
    cases during with
    | nil =>
      simp only [ne_eq,not_true_eq_false,false_and,or_false,true_and,Step.Reads,takes_iff]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
      refine answered_asks far fun r ys far => ?_
      simp only [go _ _ same far,and_left_comm]
    | cons m ms =>
      simp only [ne_eq,reduceCtorEq,not_false_eq_true,false_and,false_or,true_and,Step.Reads,takes_iff]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
      refine answered_open w kept far fun r u ys su far => ?_
      have again (rs : List Nat) : (({f with state := u, updates := []} : Frame).bind rs).Kept p.tables s := ⟨su,rfl⟩
      simp only [go _ _ (again _) far,and_left_comm]
  | send target value gas during why =>
    rw [Step.Does,one,one]
    cases during with
    | nil =>
      simp only [ne_eq,not_true_eq_false,false_and,or_false,true_and,Step.Reads]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => answered_asks far fun r ys far => ?_
      rw [go _ _ kept far]
    | cons m ms =>
      simp only [ne_eq,reduceCtorEq,not_false_eq_true,false_and,false_or,true_and,Step.Reads]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
      refine answered_open w kept far fun r u ys su far => ?_
      rw [go _ _ ⟨su,rfl⟩ far]
  | create name inputs es value why =>
    rw [Step.Does,Step.Reads,many,one]
    simp only [accepts_sized,and_assoc,Named]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => answered_asks far fun r ys far => ?_
    simp only [go _ _ same far]

theorem Rest.ext {a b : Rest} (h : ∀ g ys, a g ys ↔ b g ys) : a = b := funext fun g => funext fun ys => propext (h g ys)

/-! A body that only computes ends in one way, whatever comes after it. -/

/-- What such a body does, `none` if it comes to its end without returning. -/
def Body.Out (p : Core.Spec) (first : Bool) (c : Ctx) (body : Body) (f : Frame) (xs : List Act) (r : Option (List Nat)) : Prop :=
  body.Does p first c f xs (fun vs _ _ => r = some vs) (fun _ _ => r = none)

/-- What follows does not see the names of the body. -/
def Blind (n : Rest) : Prop := ∀ (g : Frame) (env : List Nat) ys, n {g with env} ys ↔ n g ys

private def go (r : Option (List Nat)) (f : Frame) (xs : List Act) (b : List Nat → Rest) (n : Rest) : Prop :=
  match r with | some vs => b vs f xs | none => n f xs

private theorem go_env {r : Option (List Nat)} {f : Frame} {env : List Nat} {xs : List Act} {b : List Nat → Rest} {n : Rest}
    (hb : ∀ vs, Blind (b vs)) (hn : Blind n) : go r {f with env} xs b n ↔ go r f xs b n := by
  cases r with
  | none => exact hn f env xs
  | some vs => exact hb vs f env xs

theorem sums_out {body : Body} (q : body.sums = true) {f : Frame} {xs : List Act} {b : List Nat → Rest} {n : Rest}
    (hb : ∀ vs, Blind (b vs)) (hn : Blind n) :
    body.Does p first c f xs b n ↔ ∃ r, body.Out p first c f xs r ∧ go r f xs b n := by
  induction body generalizing f xs b n with
  | stop => simp [Body.Out,Body.Does,go]
  | ret es =>
    simp only [Body.Out,Body.Does]
    constructor
    · rintro ⟨vs,e,h⟩; exact ⟨some vs,⟨vs,e,rfl⟩,h⟩
    · rintro ⟨r,⟨vs,e,rfl⟩,h⟩; exact ⟨vs,e,h⟩
  | step line names s rest ih =>
    simp only [Body.sums,Bool.and_eq_true] at q
    have ih (env : List Nat) := (ih q.2 (f := {f with env}) (xs := xs) hb hn).trans
      (exists_congr fun r => and_congr_right fun _ => go_env hb hn)
    cases s with
    | bind e =>
      simp only [Body.Out,Body.Does,Step.Does]
      constructor
      · rintro ⟨v,e,h⟩; obtain ⟨r,a,g⟩ := (ih _).mp h; exact ⟨r,⟨v,e,a⟩,g⟩
      · rintro ⟨r,⟨v,e,a⟩,g⟩; exact ⟨v,e,(ih _).mpr ⟨r,a,g⟩⟩
    | choose k test =>
      simp only [Body.Out,Body.Does,Step.Does]
      constructor
      · rintro ⟨v,e,h⟩; obtain ⟨r,a,g⟩ := (ih _).mp h; exact ⟨r,⟨v,e,a⟩,g⟩
      · rintro ⟨r,⟨v,e,a⟩,g⟩; exact ⟨v,e,(ih _).mpr ⟨r,a,g⟩⟩
    | require test why =>
      simp only [Body.Out,Body.Does,Step.Does]
      constructor
      · rintro ⟨e,h⟩; obtain ⟨r,a,g⟩ := (ih f.env).mp h; exact ⟨r,⟨e,a⟩,g⟩
      · rintro ⟨r,⟨e,a⟩,g⟩; exact ⟨e,(ih f.env).mpr ⟨r,a,g⟩⟩
    | _ => simp [Step.sums] at q
  | branch line test yes no rest iy inn ir =>
    simp only [Body.sums,Bool.and_eq_true] at q
    have join {b : List Nat → Rest} {n : Rest} : Blind fun g ys => rest.Does p first c {g with env := f.env} ys b n :=
      fun g env ys => Iff.rfl
    have part {side : Body} (is : ∀ {f : Frame} {xs b n}, (∀ vs, Blind (b vs)) → Blind n →
          (side.Does p first c f xs b n ↔ ∃ r, side.Out p first c f xs r ∧ go r f xs b n))
        : side.Does p first c f xs b (fun g ys => rest.Does p first c {g with env := f.env} ys b n) ↔
          ∃ r, side.Does p first c f xs (fun vs _ _ => r = some vs) (fun g ys => rest.Does p first c {g with env := f.env} ys
            (fun vs _ _ => r = some vs) (fun _ _ => r = none)) ∧ go r f xs b n := by
      rw [is hb join]
      have is' (r : Option (List Nat)) := is (f := f) (xs := xs) (b := fun vs _ _ => r = some vs) (n := fun g ys =>
        rest.Does p first c {g with env := f.env} ys (fun vs _ _ => r = some vs) (fun _ _ => r = none)) (fun _ _ _ _ => Iff.rfl) join
      simp only [is']
      constructor
      · rintro ⟨r,o,g⟩
        cases r with
        | some vs => exact ⟨some vs,⟨some vs,o,rfl⟩,g⟩
        | none => obtain ⟨r,a,g⟩ := (ir q.2 hb hn).mp g; exact ⟨r,⟨none,o,a⟩,g⟩
      · rintro ⟨r,⟨r',o,a⟩,g⟩
        cases r' with
        | some vs => cases a; exact ⟨some vs,o,g⟩
        | none => exact ⟨none,o,(ir q.2 hb hn).mpr ⟨r,a,g⟩⟩
    simp only [Body.Out,Body.Does,part (iy q.1.1),part (inn q.1.2)]
    constructor
    · rintro ⟨v,e,⟨z,r,a,g⟩ | ⟨z,r,a,g⟩⟩
      · exact ⟨r,⟨v,e,.inl ⟨z,a⟩⟩,g⟩
      · exact ⟨r,⟨v,e,.inr ⟨z,a⟩⟩,g⟩
    · rintro ⟨r,⟨v,e,⟨z,a⟩ | ⟨z,a⟩⟩,g⟩
      · exact ⟨v,e,.inl ⟨z,r,a,g⟩⟩
      · exact ⟨v,e,.inr ⟨z,r,a,g⟩⟩
  | inline line name names args body rest ib ir =>
    simp only [Body.sums,Bool.and_eq_true] at q
    have join {vs} {b : List Nat → Rest} {n : Rest} : Blind fun g ys => rest.Does p first c {g with env := f.env ++ vs} ys b n :=
      fun g env ys => Iff.rfl
    have ir (env : List Nat) := (ir q.2 (f := {f with env}) (xs := xs) hb hn).trans
      (exists_congr fun r => and_congr_right fun _ => go_env hb hn)
    simp only [Body.Out,Body.Does]
    simp only [ib q.1 (fun _ => join) join]
    constructor
    · rintro ⟨vs,e,r,o,g⟩
      cases r with
      | some ws => obtain ⟨r,a,g⟩ := (ir _).mp g; exact ⟨r,⟨vs,e,some ws,o,a⟩,g⟩
      | none => obtain ⟨r,a,g⟩ := (ir _).mp g; exact ⟨r,⟨vs,e,none,o,a⟩,g⟩
    · rintro ⟨r,⟨vs,e,r',o,a⟩,g⟩
      cases r' with
      | some ws => exact ⟨vs,e,some ws,o,(ir _).mpr ⟨r,a,g⟩⟩
      | none => exact ⟨vs,e,none,o,(ir _).mpr ⟨r,a,g⟩⟩

theorem names_iff : ∀ {ns : List String} {q : List Nat → Prop}, Names ns q ↔ ∃ vs, vs.length = ns.length ∧ q vs
  | [], q => by simp [Names]
  | n :: ns, q => by
    simp only [Names,Named,names_iff]
    constructor
    · rintro ⟨v,vs,l,h⟩; exact ⟨v :: vs,by simp [l],h⟩
    · rintro ⟨vs,l,h⟩
      cases vs with
      | nil => cases l
      | cons v vs => exact ⟨v,vs,by simpa using l,h⟩

/-- The length of what a body returns. -/
theorem gives_length {k : Nat} {body : Body} {last : Bool} (g : body.gives k last = true) (q : body.sums = true) {f : Frame}
    {xs : List Act} {b : List Nat → Rest} {n : Rest} {P : Prop} (hb : ∀ vs g ys, vs.length = k → b vs g ys → P)
    (hn : (last = true → k = 0) → ∀ g ys, n g ys → P) (h : body.Does p first c f xs b n) : P := by
  induction body generalizing f xs b n last with
  | stop =>
    refine hn (fun l => ?_) _ _ h
    simpa [Body.gives,l] using g
  | ret es =>
    obtain ⟨vs,e,h⟩ := h
    refine hb vs _ _ ?_ h
    rw [Frame.evalAll,evalAll_vals] at e
    have len : ∀ es : List Expr, (vals f.state c f.env es).length = es.length := by
      intro es; induction es with
      | nil => rfl
      | cons e es ih => simp [vals,ih]
    rw [e.2,len]; simpa [Body.gives] using g
  | step line names s rest ih =>
    simp only [Body.sums,Bool.and_eq_true] at q
    cases s with
    | bind e => obtain ⟨v,_,h⟩ := h; exact ih g q.2 hb hn h
    | choose k test => obtain ⟨v,_,h⟩ := h; exact ih g q.2 hb hn h
    | require test why => exact ih g q.2 hb hn h.2
    | _ => simp [Step.sums] at q
  | branch line test yes no rest iy inn ir =>
    simp only [Body.sums,Body.gives,Bool.and_eq_true] at q g
    obtain ⟨v,_,⟨_,h⟩ | ⟨_,h⟩⟩ := h
    · exact iy g.1.1 q.1.1 hb (fun _ _ _ h => ir g.2 q.2 hb hn h) h
    · exact inn g.1.2 q.1.2 hb (fun _ _ _ h => ir g.2 q.2 hb hn h) h
  | inline line name names args body rest ib ir =>
    simp only [Body.sums,Body.gives,Bool.and_eq_true] at q g
    obtain ⟨vs,_,h⟩ := h
    obtain ⟨r,_,h⟩ := (sums_out q.1 (fun _ _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)).mp h
    cases r <;> exact ir g q.2 hb hn h

/-- The results of a function that only computes, once and for all that follows. -/
theorem shared_iff {names : List String} {body : Body} (h : body.shared names = true) {f : Frame} {xs : List Act}
    {b : List Nat → Rest} (hb : ∀ vs, Blind (b vs)) (env : List Nat) :
    body.Does p first c {f with env} xs b (b []) ↔ Names names fun rs =>
      body.Does p first c {f with env} xs (fun vs _ _ => rs = vs) (fun _ _ => rs = []) ∧ b rs f xs := by
  simp only [Body.shared,Bool.and_eq_true] at h
  have ⟨⟨_,q⟩,g⟩ := h
  rw [names_iff,sums_out q hb (hb [])]
  simp only [sums_out q (b := fun vs _ _ => _ = vs) (n := fun _ _ => _ = []) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)]
  constructor
  · rintro ⟨r,o,a⟩
    have a := (go_env hb (hb [])).mp a
    have len : (r.getD []).length = names.length := by
      refine gives_length g q ?_ ?_ o
      · rintro vs _ _ l e; simp [e,l]
      · rintro l _ _ e; simp [e,l rfl]
    refine ⟨r.getD [],len,⟨r,o,?_⟩,?_⟩ <;> cases r <;> first | exact rfl | exact a
  · rintro ⟨rs,_,⟨r,o,e⟩,a⟩
    refine ⟨r,o,(go_env hb (hb [])).mpr ?_⟩
    cases r with
    | none => cases (show rs = [] from e); exact a
    | some vs => cases (show rs = vs from e); exact a

theorem body_reads {body : Body} {f : Frame} {xs : List Act} {back : List Nat → Rest} {next : Rest} {back' : List Nat → After σ}
    {next' : After σ} (w : Setting view p s) (shut : body.closed p.tables = true) (kept : f.Kept p.tables s) (far : Far p s xs)
    (hb : ∀ vs g ys, g.Kept p.tables s → Far p s ys → (back vs g ys ↔ back' vs g (ys.map (Act.seen view))))
    (hn : ∀ g ys, g.Kept p.tables s → Far p s ys → (next g ys ↔ next' g (ys.map (Act.seen view)))) :
    body.Does p first c f xs back next ↔ body.Reads view p first c f (xs.map (Act.seen view)) back' next' := by
  induction body generalizing f xs back next back' next' with
  | stop => exact hn _ _ kept far
  | ret es => rw [Body.Does,Body.Reads,many,hb _ _ _ kept far]
  | step line names st rest ih =>
    simp only [Body.closed,Bool.and_eq_true] at shut
    rw [Body.Does,Body.Reads]
    exact step_reads w shut.1 kept far fun g ys kept far => ih shut.2 kept far hb hn
  | branch line test yes no rest iy inn ir =>
    simp only [Body.closed,Bool.and_eq_true] at shut
    have join (g : Frame) (ys : List Act) (k : g.Kept p.tables s) (far : Far p s ys) :=
      ir (f := {g with env := f.env}) shut.2 ⟨k.state,k.updates⟩ far hb hn
    have iy := iy (next' := fun g ys => rest.Reads view p first c {g with env := f.env} ys back' next') shut.1.1 kept far hb join
    have inn := inn (next' := fun g ys => rest.Reads view p first c {g with env := f.env} ys back' next') shut.1.2 kept far hb join
    rw [Body.Does,Body.Reads,one,iy,inn,test.cond_val]
    simp
  | inline line name names args body rest ib ir =>
    simp only [Body.closed,Bool.and_eq_true] at shut
    have after (vs : List Nat) (g : Frame) (ys : List Act) (k : g.Kept p.tables s) (far : Far p s ys) :=
      ir (f := {g with env := f.env ++ vs}) shut.2 ⟨k.state,k.updates⟩ far hb hn
    have inner : ({f with env := vals f.state c f.env args} : Frame).Kept p.tables s := ⟨kept.state,kept.updates⟩
    rw [Body.Does,Body.Reads]
    dsimp only
    rw [many]
    refine and_congr_right fun _ => ?_
    cases h : body.shared names with
    | false =>
      exact ib (back' := fun vs g ys => rest.Reads view p first c {g with env := f.env ++ vs} ys back' next')
        (next' := fun g ys => rest.Reads view p first c {g with env := f.env ++ []} ys back' next') shut.1 inner far after (after [])
    | true =>
      dsimp only
      refine (shared_iff (b := fun vs g ys => rest.Does p first c {g with env := f.env ++ vs} ys back next) h
        (fun _ _ _ _ => Iff.rfl) _).trans ?_
      rw [names_iff,names_iff]
      refine exists_congr fun rs => and_congr_right fun _ => and_congr ?_ (after rs f xs kept far)
      exact ib shut.1 inner far (fun _ _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)

theorem method_reads {m : Method} {args : List Nat} {xs : List Act} {o : Outcome} (w : Setting view p s) (shut : m.body.closed p.tables = true)
    (far : Far p s xs) (last : Beyond p.tables s o.state) :
    (m.flow p first s c args).Goes xs o ↔ m.Reads view p first s c args (xs.map (Act.seen view)) o := by
  have ends (vs : List Nat) (g : Frame) (ys : List Act) (k : g.Kept p.tables s) (_ : Far p s ys) :
      Finish p first m.outputs o vs g ys ↔ Closes σ p first m.outputs o vs g (ys.map (Act.seen view)) := by
    rw [Finish,Closes,accepts_sized,commit_results w.names (k.state.tidy w.names w.tidy) (k.state.symm.trans last) k.updates,
      eq_comm (a := vs),eq_comm (a := g.logs),List.map_eq_nil_iff]
  rw [method_does,Method.Does,Method.Reads,accepts_sized,
    body_reads (f := {state := s, env := args}) w shut ⟨.refl _ _,rfl⟩ far ends (ends [])]
  cases m.payable <;> simp

/-- The same as a computation. -/
def names (p : Core.Spec) (sig : String) (m : Method) : Bool := decide (p.methods.find? (·.canonical == sig) = some m)

theorem enter_named {m : Method} {sig : String} (h : names p sig m = true) (s : State) (c : Ctx) (args : List Nat) :
    p.enter s c (.method sig args) = m.flow p false s c args := by
  unfold Spec.enter; dsimp only; rw [of_decide_eq_true h]

theorem enter_plain {m : Method} (h : p.receive = some m) (s : State) (c : Ctx) : p.enter s c .plain = m.flow p false s c [] := by
  unfold Spec.enter; dsimp only; rw [h]

/-! ### Methods that call nobody -/

def Step.alone : Step → Bool
  | .call .. | .send .. | .create .. => false
  | .bind _ | .choose .. | .require .. | .write .. | .emit .. => true

/-- The body calls no other contract and sends no ether. -/
def Body.alone : Body → Bool
  | .stop | .ret _ => true
  | .step _ _ s rest => s.alone && rest.alone
  | .branch _ _ yes no rest => yes.alone && no.alone && rest.alone
  | .inline _ _ _ _ body rest => body.alone && rest.alone

theorem body_alone {body : Body} {f : Frame} {ds : List (Asked σ)} {back : List Nat → After σ} {next : After σ} (q : body.alone = true)
    (hb : ∀ vs g ys, back vs g ys → ys = []) (hn : ∀ g ys, next g ys → ys = []) (h : body.Reads view p first c f ds back next) : ds = [] := by
  induction body generalizing f ds back next with
  | stop => exact hn _ _ h
  | ret es => exact hb _ _ _ h.2
  | step line names st rest ih =>
    simp only [Body.alone,Bool.and_eq_true] at q
    rw [Body.Reads] at h
    cases st with
    | bind e =>
      rw [Step.Reads.eq_def] at h
      dsimp only at h
      cases a : e.atom
      · rw [a] at h; obtain ⟨_,_,_,h⟩ := h; exact ih q.2 hb hn h
      · rw [a] at h; exact ih q.2 hb hn h.2
    | choose k test => obtain ⟨_,_,h⟩ := h; exact ih q.2 hb hn h
    | require test why => exact ih q.2 hb hn h.2.2
    | write table keys change => exact ih q.2 hb hn h.2.2
    | emit event es => exact ih q.2 hb hn h.2.2
    | _ => simp [Step.alone] at q
  | branch line test yes no rest iy inn ir =>
    simp only [Body.alone,Bool.and_eq_true] at q
    rcases h.2 with h | h
    · exact iy q.1.1 hb (fun _ _ h => ir q.2 hb hn h) h.2
    · exact inn q.1.2 hb (fun _ _ h => ir q.2 hb hn h) h.2
  | inline line name names args body rest ib ir =>
    simp only [Body.alone,Bool.and_eq_true] at q
    rw [Body.Reads] at h
    dsimp only at h
    cases e : body.shared names with
    | false => rw [e] at h; exact ib q.1 (fun _ _ _ h => ir q.2 hb hn h) (fun _ _ h => ir q.2 hb hn h) h.2
    | true => rw [e] at h; obtain ⟨_,_,_,h⟩ := names_iff.mp h.2; exact ir q.2 hb hn h

/-- Such a method has the empty list of calls, so its relation need not mention it. -/
theorem method_alone {m : Method} {args : List Nat} {ds : List (Asked σ)} {o : Outcome} (q : m.body.alone = true)
    (h : m.Reads view p first s c args ds o) : ds = [] :=
  body_alone q (fun _ _ _ h => h.2.1) (fun _ _ h => h.2.1) h.2.2

end Hence.Core.Spec
