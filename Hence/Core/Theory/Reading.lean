import Hence.Core.Theory.Relation
import Hence.Core.Theory.Expression
import Hence.Core.Theory.Change
import Hence.Core.Spec.Explained

/-!
The relation of a method in the words of its source. `Method.Reads` has a
number where `Method.Does` has an evaluation, a proposition where it has a
condition, and the change of each place where it has a list of updates. For a
given method it unfolds to a statement that no longer mentions the syntax.
`reads_method` proves that it says the same as the flow.
-/
namespace Hence.Core.Spec

/-! ### Values that travel -/

/-- The numbers are as many as the slots and each one fits its slot. -/
def Sized : List Slot → List Nat → Prop
  | [], [] => True
  | s :: ss, v :: vs => (match s.limit with | some n => v < n | none => True) ∧ Sized ss vs
  | _, _ => False

theorem accepts_sized {slots : List Slot} {vs : List Nat} : accepts slots vs = true ↔ Sized (flat slots) vs := by
  unfold accepts
  generalize flat slots = ss
  induction ss generalizing vs with
  | nil => cases vs <;> simp [Sized]
  | cons s ss ih =>
    cases vs with
    | nil => simp [Sized]
    | cons v vs =>
      have here : s.accepts v = true ↔ (match s.limit with | some n => v < n | none => True) := by
        rw [Slot.accepts_iff,Below]; cases s.limit <;> simp
      rw [Sized,← ih,← here]
      simp only [List.length_cons,List.zip_cons_cons,List.all_cons,Bool.and_eq_true,beq_iff_eq,Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨a,b,d⟩; exact ⟨b,a,d⟩
      · rintro ⟨b,a,d⟩; exact ⟨a,b,d⟩

/-- Some numbers that fit the slots, one after the other. -/
def Takes : List Slot → (List Nat → Prop) → Prop
  | [], q => q []
  | s :: ss, q => ∃ v, (match s.limit with | some n => v < n | none => True) ∧ Takes ss fun vs => q (v :: vs)

theorem takes_iff : ∀ {ss : List Slot} {q : List Nat → Prop}, Takes ss q ↔ ∃ vs, Sized ss vs ∧ q vs
  | [], q => by
    refine ⟨fun h => ⟨[],trivial,h⟩,fun ⟨vs,f,h⟩ => ?_⟩
    cases vs with
    | nil => exact h
    | cons => exact f.elim
  | s :: ss, q => by
    simp only [Takes,takes_iff]
    constructor
    · rintro ⟨v,a,vs,b,h⟩; exact ⟨v :: vs,⟨a,b⟩,h⟩
    · rintro ⟨vs,f,h⟩
      cases vs with
      | nil => exact f.elim
      | cons v vs => exact ⟨v,f.1,vs,f.2,h⟩

/-! ### Names -/

/-- A number with the name that the source gives it. -/
def Named (_ : String) (q : Nat → Prop) : Prop := ∃ v, q v

/-- `let name = v`. -/
def Let (name : String) (v : Nat) (q : Nat → Prop) : Prop := Named name fun x => x = v ∧ q x

theorem let_iff {name : String} {v : Nat} {q : Nat → Prop} : Let name v q ↔ q v := by simp [Let,Named]

def label (names : List String) : String := names.headD "x"

/-! ### Updates -/

def Update.sets (u : Update) : Bool := match u.delta with | .set _ => true | .add _ | .sub _ | .solve _ => false

/-- `u` and `v` are at different places, or none of them is an assignment. -/
def Update.Clear (u v : Update) : Prop := u.table = v.table → (u.sets || v.sets) = true → u.keys ≠ v.keys

def Clears : List Update → Prop
  | [] => True
  | u :: us => ClearOf u us ∧ Clears us
where
  ClearOf (u : Update) : List Update → Prop
    | [] => True
    | v :: vs => u.Clear v ∧ ClearOf u vs

theorem clears_pairwise : ∀ {us : List Update}, Clears us ↔ us.Pairwise Update.Clear
  | [] => by simp [Clears]
  | u :: us => by
    have all : ∀ vs, Clears.ClearOf u vs ↔ ∀ v ∈ vs, u.Clear v := by
      intro vs; induction vs with
      | nil => simp [Clears.ClearOf]
      | cons v vs ih => simp [Clears.ClearOf,ih]
    rw [Clears,List.pairwise_cons,all,clears_pairwise]

private theorem clash_free (us : List Update) : clash (us.map (·.delta)) = false ↔
    us.Pairwise fun u v => (u.sets || v.sets) = false := by
  have sets (vs : List Update) : (assigned (vs.map (·.delta))).isEmpty = true ↔ ∀ v ∈ vs, v.sets = false := by
    induction vs with
    | nil => simp [assigned]
    | cons v vs ih =>
      obtain ⟨T,ks,d⟩ := v
      cases d <;> simp_all [assigned,Update.sets]
  unfold clash
  simp only [Bool.and_eq_false_iff,Bool.not_eq_false',sets,bne_eq_false_iff_eq,List.length_map]
  constructor
  · rintro (h | h)
    · exact List.pairwise_of_forall_mem_list fun a ma b mb => by simp [h a ma,h b mb]
    · match us, h with
      | [u], _ => simp
  · intro h
    match us, h with
    | [], _ => simp
    | [u], _ => simp
    | u :: v :: us, h =>
      refine .inl fun w m => ?_
      have ⟨a,b⟩ := List.pairwise_cons.mp h
      rcases List.mem_cons.mp m with rfl | m
      · exact (Bool.or_eq_false_iff.mp (a v List.mem_cons_self)).1
      · exact (Bool.or_eq_false_iff.mp (a w m)).2

theorem apart_clears {us : List Update} : Apart us ↔ Clears us := by
  rw [clears_pairwise]
  constructor
  · intro h
    refine List.pairwise_iff_forall_sublist.mpr fun {u v} sub same some_ keys => ?_
    have free := (clash_free _).mp (h u (sub.subset List.mem_cons_self))
    have both : [u,v].Sublist (us.filter fun w => w.table == u.table && w.keys == u.keys) := by
      have := sub.filter fun w => w.table == u.table && w.keys == u.keys
      simpa [same,keys] using this
    have := List.pairwise_iff_forall_sublist.mp free both
    simp_all
  · intro h u m
    refine (clash_free _).mpr ?_
    refine ((h.sublist List.filter_sublist).imp_of_mem) fun {a b} ma mb clear => ?_
    simp only [List.mem_filter,Bool.and_eq_true,beq_iff_eq] at ma mb
    exact Bool.eq_false_iff.mpr fun x => clear (ma.2.1.trans mb.2.1.symm) x (ma.2.2.trans mb.2.2.symm)

/-- For all lists of `n` numbers, one number after the other. -/
def Each : Nat → (List Nat → Prop) → Prop
  | 0, q => q []
  | n+1, q => ∀ k, Each n fun ks => q (k :: ks)

theorem each_iff : ∀ {n : Nat} {q : List Nat → Prop}, Each n q ↔ ∀ ks, ks.length = n → q ks
  | 0, q => by simp [Each]
  | n+1, q => by
    simp only [Each,each_iff]
    constructor
    · intro h ks len
      cases ks with
      | nil => cases len
      | cons k ks => exact h k ks (by simpa using len)
    · exact fun h k ks len => h (k :: ks) (by simp [len])

/-- The entry belongs to a table of the contract. -/
def Table.owns (x : Table) (T : String) (ks : List Nat) : Prop := x.name = T ∧ ks.length = x.keys.length

/-- The states agree wherever no table of the contract has an entry. No method reads such a place. -/
def Beyond (ts : List Table) (s t : State) : Prop := ∀ T ks, (∀ x ∈ ts, ¬ x.owns T ks) → t T ks = s T ks

/-- The new value of every entry of these tables. -/
def Entries (us : List Update) (s t : State) : List Table → Prop
  | [] => True
  | x :: ts => Each x.keys.length (fun ks => t x.name ks = after us x.name ks (s x.name ks)) ∧ Entries us s t ts

def inside (ts : List Table) (us : List Update) : Bool :=
  us.all fun u => ts.any fun x => x.name == u.table && u.keys.length == x.keys.length

theorem entries_iff {us : List Update} {s t : State} : ∀ {ts : List Table}, Entries us s t ts ↔
    ∀ x ∈ ts, ∀ ks, ks.length = x.keys.length → t x.name ks = after us x.name ks (s x.name ks)
  | [] => by simp [Entries]
  | x :: ts => by simp [Entries,entries_iff,each_iff]

theorem after_elsewhere {us : List Update} {T : String} {ks : List Nat} {old : Nat}
    (h : ∀ u ∈ us, ¬ (u.table = T ∧ ks = u.keys)) : after us T ks old = old := by
  have none : deltas us T ks = [] := by
    simp only [deltas,List.map_eq_nil_iff,List.filter_eq_nil_iff,Bool.and_eq_true,beq_iff_eq]
    exact fun u m e => h u m ⟨e.1,e.2.symm⟩
  rw [← result_after,none]; simp [result,assigned,debits,credits]

theorem becomes_entries {ts : List Table} {us : List Update} {s t : State} (h : inside ts us = true) :
    Becomes us s t ↔ Entries us s t ts ∧ Beyond ts s t := by
  have outside {T ks} (no : ∀ x ∈ ts, ¬ x.owns T ks) : after us T ks (s T ks) = s T ks := by
    refine after_elsewhere fun u m e => ?_
    obtain ⟨x,mx,hx⟩ := List.any_eq_true.mp (List.all_eq_true.mp h u m)
    simp only [Bool.and_eq_true,beq_iff_eq] at hx
    exact no x mx ⟨hx.1.trans e.1,e.2 ▸ hx.2⟩
  rw [entries_iff]
  constructor
  · exact fun b => ⟨fun x _ ks _ => b x.name ks,fun T ks no => (b T ks).trans (outside no)⟩
  · rintro ⟨e,b⟩ T ks
    by_cases x : ∃ x ∈ ts, x.owns T ks
    · obtain ⟨x,m,rfl,len⟩ := x; exact e x m ks len
    · have no : ∀ x ∈ ts, ¬ x.owns T ks := fun y m o => x ⟨y,m,o⟩
      rw [b T ks no,outside no]

/-- No line compares the states before and after. -/
def Rule.single : Rule → Bool
  | .grows .. => false
  | _ => true

/-- What is true of the state `t` that the updates leave. -/
def Results (p : Core.Spec) (first : Bool) (us : List Update) (s t : State) : Prop :=
  match us, first with
  | [], false => Entries [] s t p.tables ∧ Beyond p.tables s t
  | us, first => Clears us ∧ Funded us s us ∧
    (match Plain us with
    | true => (match inside p.tables us with
      | true => Entries us s t p.tables ∧ Beyond p.tables s t
      | false => Becomes us s t) ∧ Valid p t ∧ (first = true ∨ ∀ i ∈ p.invariants, i.rule.Keeps s t)
    | false => Best p first us s t)

theorem commit_results {p : Core.Spec} {first : Bool} {us : List Update} {s t : State} :
    commit p first s us = .ok t ↔ Results p first us s t := by
  have full (h : us ≠ [] ∨ first = true) : commit p first s us = .ok t ↔ Clears us ∧ Funded us s us ∧
    (match Plain us with
    | true => (match inside p.tables us with
      | true => Entries us s t p.tables ∧ Beyond p.tables s t
      | false => Becomes us s t) ∧ Valid p t ∧ (first = true ∨ ∀ i ∈ p.invariants, i.rule.Keeps s t)
    | false => Best p first us s t) := by
    cases known : Plain us with
    | false => rw [commit_best known,apart_clears]
    | true =>
      rw [commit_known known h,apart_clears]
      cases i : inside p.tables us with
      | false => exact Iff.rfl
      | true => rw [becomes_entries i]
  unfold Results
  split
  · rw [commit_none,← becomes_entries (by rfl)]
    have same (T ks) : after [] T ks (s T ks) = s T ks := after_elsewhere (by simp)
    constructor
    · rintro rfl T ks; exact (same T ks).symm
    · exact fun h => funext fun T => funext fun ks => (h T ks).trans (same T ks)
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

def Step.Reads (p : Core.Spec) (first : Bool) (c : Ctx) (names : List String) (f : Frame) (xs : List Act) (next : Rest) :
    Step → Prop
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
  | .call target sig es value trust during => target.Def f.state c f.env ∧ Defs f.state c f.env es ∧
      value.Def f.state c f.env ∧ Sized (flat sig.inputs) (vals f.state c f.env es) ∧ value.val f.state c f.env < 2^256 ∧
      (match during with
      | [] => Answered (.call (target.val f.state c f.env) (value.val f.state c f.env) sig (vals f.state c f.env es) trust)
          none xs fun r _ ys => Takes (flat sig.outputs) fun rs =>
            r = .returned rs ∧ next (f.bind rs) ys
      | _ :: _ => ∃ t, Results p first f.updates f.state t ∧
          Answered (.call (target.val f.state c f.env) (value.val f.state c f.env) sig (vals f.state c f.env es) trust)
            (some t) xs fun r s ys => Takes (flat sig.outputs) fun rs =>
              r = .returned rs ∧ next ({f with state := s, updates := []}.bind rs) ys)
  | .send target value => target.Def f.state c f.env ∧ value.Def f.state c f.env ∧ value.val f.state c f.env < 2^256 ∧
      Answered (.send (target.val f.state c f.env) (value.val f.state c f.env)) none xs fun r _ ys =>
        (∃ rs, r = .returned rs) ∧ next f ys
  | .create name inputs es value => Defs f.state c f.env es ∧ value.Def f.state c f.env ∧
      Sized (flat inputs) (vals f.state c f.env es) ∧ value.val f.state c f.env < 2^256 ∧
      Answered (.create name inputs (vals f.state c f.env es) (value.val f.state c f.env)) none xs fun r _ ys =>
        Named (label names) fun a => r = .returned [a] ∧ a ≠ 0 ∧ a < 2^160 ∧ next (f.bind [a]) ys

def Body.Reads (p : Core.Spec) (first : Bool) (c : Ctx) : Body → Frame → List Act → (List Nat → Rest) → Rest → Prop
  | .stop, f, xs, _, next => next f xs
  | .ret es, f, xs, back, _ => Defs f.state c f.env es ∧ back (vals f.state c f.env es) f xs
  | .step _ names s rest, f, xs, back, next =>
    s.Reads p first c names f xs fun g ys => rest.Reads p first c g ys back next
  | .branch _ test yes no rest, f, xs, back, next =>
    let join : Rest := fun g ys => rest.Reads p first c {g with env := f.env} ys back next
    test.Def f.state c f.env ∧ (test.Cond f.state c f.env ∧ yes.Reads p first c f xs back join ∨
      ¬ test.Cond f.state c f.env ∧ no.Reads p first c f xs back join)
  | .inline _ _ _ args body rest, f, xs, back, next =>
    let after : List Nat → Rest := fun vs g ys => rest.Reads p first c {g with env := f.env ++ vs} ys back next
    Defs f.state c f.env args ∧ body.Reads p first c {f with env := vals f.state c f.env args} xs after (after [])

def Closes (p : Core.Spec) (first : Bool) (outputs : List Slot) (o : Outcome) (vs : List Nat) : Rest := fun f xs =>
  Sized (flat outputs) vs ∧ xs = [] ∧ Results p first f.updates f.state o.state ∧ o.values = vs ∧ o.logs = f.logs

def Method.Reads (p : Core.Spec) (first : Bool) (m : Method) (s : State) (c : Ctx) (args : List Nat) (xs : List Act)
    (o : Outcome) : Prop :=
  Sized (flat m.inputs) args ∧ (match m.payable with | true => True | false => c.value = 0) ∧
    m.body.Reads p first c {state := s, env := args} xs (Closes p first m.outputs o) (Closes p first m.outputs o [])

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

theorem step_reads {step : Step} {names : List String} {f : Frame} {xs : List Act} {next : Rest} :
    step.Does p first c f xs next ↔ step.Reads p first c names f xs next := by
  cases step with
  | bind e =>
    rw [Step.Does,one]
    rw [Step.Reads.eq_def]
    dsimp only
    refine and_congr_right fun _ => ?_
    cases e.atom
    · exact (let_iff (q := fun v => next (f.bind [v]) xs)).symm
    · exact Iff.rfl
  | choose k test =>
    rw [Step.Does,Step.Reads,Named]
    simp only [Expr.true_says]
  | require test why =>
    rw [Step.Does,Step.Reads]
    have := Expr.yes_says (s := f.state) (c := c) (env := f.env) (e := test)
    rw [Frame.eval,this,and_assoc]
  | write table keys change =>
    rw [Step.Does,Step.Reads,many]
    refine and_congr_right fun _ => ?_
    simp only [Change.eval_val]
    exact ⟨fun ⟨_,⟨d,h⟩,n⟩ => ⟨d,h ▸ n⟩,fun ⟨d,n⟩ => ⟨_,⟨d,rfl⟩,n⟩⟩
  | emit event es =>
    rw [Step.Does,Step.Reads,many]
    refine and_congr_right fun _ => ?_
    cases p.events.find? (·.name == event) <;> simp [accepts_sized]
  | call target sig es value trust during =>
    rw [Step.Does,one,many,one]
    simp only [accepts_sized,commit_results,and_assoc]
    cases during <;> simp [Step.Reads,takes_iff,and_left_comm]
  | send target value =>
    rw [Step.Does,Step.Reads,one,one]
  | create name inputs es value =>
    rw [Step.Does,Step.Reads,many,one]
    simp only [accepts_sized,and_assoc,Named]

theorem Rest.ext {a b : Rest} (h : ∀ g ys, a g ys ↔ b g ys) : a = b := funext fun g => funext fun ys => propext (h g ys)

theorem body_reads {body : Body} {f : Frame} {xs : List Act} {back : List Nat → Rest} {next : Rest} :
    body.Does p first c f xs back next ↔ body.Reads p first c f xs back next := by
  induction body generalizing f xs back next with
  | stop => exact Iff.rfl
  | ret es => rw [Body.Does,Body.Reads,many]
  | step line names s rest ih =>
    rw [Body.Does,Body.Reads,← step_reads,Rest.ext fun g ys => ih]
  | branch line test yes no rest iy inn ir =>
    rw [Body.Does,Body.Reads,one,iy,inn,Rest.ext fun g ys => ir,test.cond_val]
    simp
  | inline line name names args body rest ib ir =>
    rw [Body.Does,Body.Reads]
    dsimp only
    rw [many,ib]
    have same : (fun vs g ys => rest.Does p first c {g with env := f.env ++ vs} ys back next) =
      (fun vs g ys => rest.Reads p first c {g with env := f.env ++ vs} ys back next : List Nat → Rest) :=
      funext fun vs => Rest.ext fun g ys => ir
    rw [same,Rest.ext fun g ys => ir]

theorem method_reads {m : Method} {s : State} {args : List Nat} {xs : List Act} {o : Outcome} :
    (m.flow p first s c args).Goes xs o ↔ m.Reads p first s c args xs o := by
  have ends (vs : List Nat) : Finish p first m.outputs o vs = Closes p first m.outputs o vs := Rest.ext fun g ys => by
    rw [Finish,Closes,accepts_sized,commit_results,eq_comm (a := vs),eq_comm (a := g.logs)]
  rw [method_does,Method.Does,Method.Reads,accepts_sized,body_reads,funext ends]
  cases m.payable <;> simp

/-- The method that a signature names. -/
theorem enter_reads {m : Method} {sig : String} {s : State} {args : List Nat} {xs : List Act} {o : Outcome}
    (h : p.methods.find? (·.canonical == sig) = some m) :
    (p.enter s c (.method sig args)).Goes xs o ↔ m.Reads p false s c args xs o := by
  rw [← method_reads]; unfold Spec.enter; dsimp only; rw [h]

/-- The same as a computation. -/
def names (p : Core.Spec) (sig : String) (m : Method) : Bool := decide (p.methods.find? (·.canonical == sig) = some m)

theorem enter_named {m : Method} {sig : String} (h : names p sig m = true) (s : State) (c : Ctx) (args : List Nat)
    (xs : List Act) (o : Outcome) : (p.enter s c (.method sig args)).Goes xs o ↔ m.Reads p false s c args xs o :=
  enter_reads (of_decide_eq_true h)

theorem pay_reads {m : Method} (h : p.receive = some m) (s : State) (c : Ctx) (xs : List Act) (o : Outcome) :
    (p.enter s c .plain).Goes xs o ↔ m.Reads p false s c [] xs o := by
  rw [← method_reads]; unfold Spec.enter; dsimp only; rw [h]

theorem create_reads {args : List Nat} {xs : List Act} {o : Outcome} :
    (p.create c args).Goes xs o ↔ p.creation.Reads p true .empty c args xs o := method_reads

end Hence.Core.Spec
