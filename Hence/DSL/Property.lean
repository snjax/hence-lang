import Hence.DSL.Property.Order
import Hence.DSL.Source
import Hence.DSL.Semantics

namespace Hence.DSL.Property

/-- Only the contract's declarations are in scope, including for a contract
    with deployment parameters. -/
def observable (d : Source.Declarations) (query : List Nat) : Except String Expr := do
  let (v,[]) ← Source.value d.types d.env (← Source.tokenize query)
    | throw "unexpected trailing input"
  v.nat

def parse (raw query : List Nat) : Except String Expr := do
  let (d,_,_) ← Source.elaborate raw
  observable d query

variable {ord : Order}

def Ordered (measure : Expr) (a b : State) (order : Order := .nondecreasing) : Prop :=
  ∃ x y, measure.eval {read := a} = some x ∧ measure.eval {read := b} = some y ∧ order.holds x y

def Monotone (d : Contract) (measure : Expr) (order : Order := .nondecreasing) : Prop :=
  ∀ name c replies out b, d.admits name c replies out b → Ordered measure c.read b order

def Claim (raw query : List Nat) (order : Order := .nondecreasing) : Prop :=
  ∃ p e, Source.Translation raw p ∧ (parse raw query).toOption = some e ∧
    (∀ s, Ordered e s s order) ∧ Monotone p.contract e order

theorem Ordered.trans {e : Expr} {a b c : State} (x : Ordered e a b ord) (y : Ordered e b c ord) :
    Ordered e a c ord := by
  obtain ⟨i,j,hi,hj,h⟩ := x
  obtain ⟨k,l,hk,hl,q⟩ := y
  obtain rfl := Option.some.inj (hj.symm.trans hk)
  refine ⟨i,l,hi,hl,?_⟩
  cases ord <;> simp only [Order.holds] at * <;> omega

/-- Arbitrary finite histories, including nested or unsuccessful calls if the
model admits them. No concrete ABI encoding or EVM semantics is involved. -/
inductive History (d : Contract) (s : State) : State → Prop where
  | nil : History d s s
  | next {name ctx replies outcome t} : History d s ctx.read →
      d.admits name ctx replies outcome t → History d s t

theorem History.ordered {d : Contract} {e : Expr}
    (total : ∀ s, Ordered e s s ord) (steps : Monotone d e ord)
    {a b : State} (h : History d a b) : Ordered e a b ord := by
  induction h with
  | nil => exact total _
  | next _ step ih => exact ih.trans (steps _ _ _ _ _ step)

theorem Claim.histories {raw query : List Nat} (proof : Claim raw query ord)
    {p : Source.Program} (source : Source.Translation raw p)
    {e : Expr} (queryOk : (parse raw query).toOption = some e)
    {a b : State} (h : History p.contract a b) : Ordered e a b ord := by
  obtain ⟨q,f,hq,hf,total,steps⟩ := proof
  obtain rfl := source.unique hq
  obtain rfl := Option.some.inj (queryOk.symm.trans hf)
  exact History.ordered total steps h

variable {d : Contract} {e : Expr} {c : Context} {rs : List Rule} {us : List Update}
  {f g : Frame}

/-- Guard facts are available only after proving that the method returned
success. A skipped require contributes no fact. -/
def Condition (c : Context) : Rule → Prop
  | ⟨gs,.require p _⟩ => enabled {c with responses := []} gs = some true →
      p.eval {c with responses := []} = some 1
  | ⟨gs,.check p⟩ => enabled {c with responses := []} gs = some true →
      (p.eval {c with responses := []}).isSome = true
  | _ => True

def Conditions (c : Context) : List Rule → Prop
  | [] => True
  | r::rs => Condition c r ∧ Conditions c rs

/-- A successful exit accounts for these update equations. Domain failures
and explicit reverts are handled by the frame rule on the original state. -/
def Writes (c : Context) (rs : List Rule) (us : List Update) : Prop :=
  ∀ f g : Frame, f.responses = [] → rs.foldlM (Frame.step c) f = some g →
    g.stopped = none → g.updates = f.updates ++ us ∧ Conditions c rs

theorem Writes.nil : Writes c [] [] := by
  intro a b _ h _
  simp at h
  simp [h,Conditions]

private theorem live (run : rs.foldlM (Frame.step c) f = some g)
    (ok : g.stopped = none) : f.stopped = none := by
  induction rs with
  | nil => simp at run; exact run ▸ ok
  | cons r rs ih =>
    by_cases h : f.stopped = none
    · exact h
    simp [List.foldlM_cons, Frame.step, Option.isSome_iff_ne_none, h] at run
    exact ih run

def One (c : Context) (r : Rule) (us : List Update) : Prop :=
  ∀ f g : Frame, f.responses = [] → Frame.step c f r = some g →
    g.stopped = none → g.responses = [] ∧ g.updates = f.updates ++ us ∧ Condition c r

theorem Writes.cons {r : Rule} {vs : List Update} (head : One c r vs)
    (tail : Writes c rs us) : Writes c (r::rs) (vs ++ us) := by
  intro a b ha run hb
  rw [List.foldlM_cons] at run
  cases eq : Frame.step c a r with
  | none => simp [eq] at run
  | some x =>
    simp only [eq,bind,Option.bind] at run
    obtain ⟨hx,q,holds⟩ := head a x ha eq (live run hb)
    obtain ⟨finish,rest⟩ := tail x b hx run hb
    exact ⟨by rw [finish,q,List.append_assoc],holds,rest⟩

theorem Writes.guard {p : Expr} {why : Option Notice} (t : Writes c rs us) :
    Writes c (⟨[],.require p why⟩::rs) us := by
  apply cons (vs := []) _ t
  intro a b ha run hb
  simp [Frame.step,enabled,Frame.apply,ha] at run
  repeat' split at run
  all_goals simp only [Option.some.injEq] at run <;> subst b <;> simp_all [Frame.fail,Condition,enabled]

theorem Writes.check {p : Expr} (t : Writes c rs us) :
    Writes c (⟨[],.check p⟩::rs) us := by
  apply cons (vs := []) _ t
  intro a b ha run hb
  simp [Frame.step,enabled,Frame.apply,ha] at run
  repeat' split at run
  all_goals simp only [Option.some.injEq] at run <;> subst b <;> simp_all [Frame.fail,Condition]

theorem Writes.emit {n : Notice} (t : Writes c rs us) :
    Writes c (⟨[],.emit n⟩::rs) us := by
  apply cons (vs := []) _ t
  intro a b ha run hb
  simp [Frame.step,enabled,Frame.apply,ha] at run
  repeat' split at run
  all_goals simp only [Option.some.injEq] at run <;> subst b <;> simp_all [Frame.fail,Condition]

theorem Writes.write {k : String} {eff : Change} {u : Update}
    (compute : ∀ x, eff.update {c with responses := []} (.scalar k) = some x → x = u)
    (t : Writes c rs us) : Writes c (⟨[],.write (.scalar k) eff⟩::rs) (u::us) := by
  apply cons (vs := [u]) _ t
  intro a b ha run hb
  simp [Frame.step,enabled,Frame.apply,Expr.key,ha] at run
  repeat' split at run
  all_goals simp only [Option.some.injEq] at run <;> subst b <;> simp_all [Frame.fail,Condition]


/-- Split on the very same entry predicate as Frame.step. A failed
evaluation cannot contribute updates to a successful execution. -/
theorem Writes.skip {gs : List Expr} {op : Clause}
    (off : enabled {c with responses := []} gs ≠ some true)
    (tail : Writes c rs us) : Writes c (⟨gs,op⟩::rs) us := by
  apply cons (vs := []) _ tail
  intro a b ha run hb
  have same : b = a := by
    simp only [Frame.step,ha] at run
    split at run
    · exact (Option.some.inj run).symm
    split at run <;> simp_all [Frame.fail] <;> subst b <;> contradiction
  subst b
  exact ⟨ha, by simp, by cases op <;> simp [Condition,off]⟩

theorem Writes.take {gs : List Expr} {op : Clause}
    (on : enabled {c with responses := []} gs = some true)
    (active : Writes c (⟨[],op⟩::rs) us) : Writes c (⟨gs,op⟩::rs) us := by
  intro a b ha run hb
  have eq : Frame.step c a ⟨gs,op⟩ = Frame.step c a ⟨[],op⟩ := by
    simp only [Frame.step,ha,on,enabled]
  rw [List.foldlM_cons,eq,← List.foldlM_cons] at run
  obtain ⟨updates,first,rest⟩ := active a b ha run hb
  exact ⟨updates, by cases op <;> simp_all [Condition,enabled], rest⟩

theorem enabled_cons {g : Expr} {gs : List Expr} :
    enabled c (g::gs) = some true ↔ g.eval c = some 1 ∧ enabled c gs = some true := by
  simp only [enabled]
  split <;> simp_all

/-- Successful evaluation pins a natural value even for partial operators.
The choice of fallback for a missing argument has no bearing on a successful
evaluation. No proof obligation may be discharged by assuming total division. -/
def Projects (c : Context) (e : Expr) (n : Nat) : Prop :=
  ∀ v, e.eval c = some v → v = n

namespace Projects

variable {a b : Expr} {x y : Nat} {k : Key}

theorem arg {i : Nat} : Projects c (.arg i) (c.args[i]?.getD 0) := by
  intro v h
  simp [Expr.eval] at h
  simp [h]

theorem lit {n : Nat} : Projects c (.lit n) n := by
  simp [Projects,Expr.eval]

theorem addr {n : Nat} : Projects c (.addr n) n := by simp [Projects,Expr.eval]
theorem boolean {b : Bool} : Projects c (.boolean b) (if b then 1 else 0) := by
  simp [Projects,Expr.eval]
theorem sender : Projects c .sender c.sender := by simp [Projects,Expr.eval]

theorem scalar {s : String} : Projects c (.scalar s) (c.read (.scalar s)) := by
  simp [Projects,Expr.eval]

theorem field {e : Expr} {i : Nat} {s : String} (h : Projects c e i) :
    Projects c (.field s e) (c.read (.field s i)) := by
  intro v hv
  cases he : e.eval c <;> simp [Expr.eval,he] at hv
  rw [← hv, h _ he]

theorem add (ha : Projects c a x) (hb : Projects c b y) :
    Projects c (.add a b) (x + y) := by
  simp only [Projects,Expr.eval,bind,Option.bind,pure] at *
  grind

theorem sub (ha : Projects c a x) (hb : Projects c b y) :
    Projects c (.sub a b) (x - y) := by
  simp only [Projects,Expr.eval,bind,Option.bind] at *
  grind

theorem mul (ha : Projects c a x) (hb : Projects c b y) :
    Projects c (.mul a b) (x * y) := by
  simp only [Projects,Expr.eval,bind,Option.bind,pure] at *
  grind

theorem div (ha : Projects c a x) (hb : Projects c b y) :
    Projects c (.div a b) (x / y) := by
  simp only [Projects,Expr.eval,bind,Option.bind] at *
  grind


theorem lt (ha : Projects c a x) (hb : Projects c b y)
    (h : (Expr.lt a b).eval c = some 1) : x < y := by
  simp only [Projects,Expr.eval,bind,Option.bind,pure] at *
  grind

theorem le (ha : Projects c a x) (hb : Projects c b y)
    (h : (Expr.le a b).eval c = some 1) : x ≤ y := by
  simp only [Projects,Expr.eval,bind,Option.bind,pure] at *
  grind

theorem eq (ha : Projects c a x) (hb : Projects c b y)
    (h : (Expr.eq a b).eval c = some 1) : x = y := by
  simp only [Projects,Expr.eval,bind,Option.bind,pure] at *
  grind

theorem ne (ha : Projects c a x) (hb : Projects c b y)
    (h : (Expr.ne a b).eval c = some 1) : x ≠ y := by
  simp only [Projects,Expr.eval,bind,Option.bind,pure] at *
  grind

theorem credit (h : Projects c a x) :
    ∀ u, Change.update c k (.credit a) = some u → u = .credit k x := by
  intro u hu
  simp [Change.update] at hu
  obtain ⟨n, hn, rfl⟩ := hu
  rw [h n hn]

theorem debit (h : Projects c a x) :
    ∀ u, Change.update c k (.debit a) = some u → u = .debit k x := by
  intro u hu
  simp [Change.update] at hu
  obtain ⟨n, hn, rfl⟩ := hu
  rw [h n hn]

theorem assign (h : Projects c a x) :
    ∀ u, Change.update c k (.assign a) = some u → u = .assign k x := by
  intro u hu
  simp [Change.update] at hu
  obtain ⟨n, hn, rfl⟩ := hu
  rw [h n hn]

/-- Project only successfully evaluated entry snapshots, keeping partial
    arithmetic outside the post-state predicate. -/
def captures (c : Context) (es : List Expr) (ns : List Nat) : Prop :=
  ∀ vs, es.mapM (fun e : Expr => e.eval c) = some vs → vs = ns

theorem captures_nil : captures c [] [] := by simp [captures]

theorem captures_cons {es : List Expr} {ns : List Nat} (h : Projects c a x) (tail : captures c es ns) :
    captures c (a :: es) (x :: ns) := by
  intro vs hv
  cases h₁ : a.eval c <;> cases h₂ : es.mapM (fun e : Expr => e.eval c) <;>
    simp [List.mapM_cons,h₁,h₂] at hv
  rw [← hv, h _ h₁, tail _ h₂]

theorem constrain {es : List Expr} {ns : List Nat} {p : Expr} (h : captures c es ns) :
    ∀ u, Change.update c k (.constrain es p) = some u → u = .constrain k ns p := by
  intro u hu
  simp [Change.update] at hu
  obtain ⟨vs, hv, rfl⟩ := hu
  rw [h vs hv]

theorem unknown : ∀ u, Change.update c k .unknown = some u → u = .unknown k := by
  simp [Change.update]

end Projects

theorem Writes.field {k : String} {e : Expr} {owner : Nat} {eff : Change} {u : Update}
    (ho : Projects {c with responses := []} e owner)
    (compute : ∀ x, eff.update {c with responses := []} (.field k owner) = some x → x = u)
    (t : Writes c rs us) : Writes c (⟨[],.write (.field k e) eff⟩::rs) (u::us) := by
  apply cons (vs := [u]) _ t
  intro a b ha run hb
  cases he : e.eval {c with responses := []} with
  | none =>
    simp [Frame.step,enabled,Frame.apply,Expr.key,ha,he] at run
    repeat' split at run
    all_goals simp only [Option.some.injEq] at run <;> subst b <;> simp_all [Frame.fail]
  | some who =>
    obtain rfl := ho _ he
    simp [Frame.step,enabled,Frame.apply,Expr.key,ha,he] at run
    repeat' split at run
    all_goals simp only [Option.some.injEq] at run <;> subst b <;> simp_all [Frame.fail,Condition]

def StepCheck (d : Contract) (rel : State → State → Prop) (m : Method) : Prop :=
  ∀ (ctx : Context) (b : State), d.invariant ctx.read → d.invariant b →
    ∃ us, Writes ctx m.body us ∧
      (Conditions ctx m.body → Equations us ctx.read b → rel ctx.read b)

def Check (d : Contract) (e : Expr) (m : Method) (order : Order := .nondecreasing) : Prop :=
  StepCheck d (fun a b => Ordered e a b order) m

theorem Writes.success {m : Method} {rs : List Reply} {p : Plan} {n : Nat}
    (run : m.execute c rs = some p) (ok : p.result = .success n)
    (h : Writes c m.body us) : p.updates = us ∧ Conditions c m.body := by
  unfold Method.execute at run
  split at run
  · split at run <;> simp at run; subst p; contradiction
  cases hx : m.body.foldlM (Frame.step c) {pending := rs} with
  | none => simp [hx] at run
  | some q =>
    simp only [hx,bind,Option.bind] at run
    split at run
    · simp only [pure,Option.some.injEq] at run
      subst p
      have live : q.stopped = none := by
        cases hf : q.stopped with
        | none => rfl
        | some why => simp [Frame.close,hf] at ok
      simpa [Frame.close] using h _ _ rfl hx live
    · contradiction

theorem step_sound {rel : State → State → Prop} (same : ∀ s, rel s s)
    (methods : ∀ m ∈ d.methods, StepCheck d rel m) :
    ∀ name ctx replies out b, d.admits name ctx replies out b → rel ctx.read b := by
  intro name ctx replies out b admitted
  obtain ⟨_,_,inv,admitted⟩ := admitted
  cases hm : d.method name with
  | none =>
    rw [hm] at admitted
    exact admitted.2.2 ▸ same _
  | some m =>
    rw [hm] at admitted
    obtain ⟨p,run,_,exit⟩ := admitted
    unfold Plan.realizes at exit
    cases ok : p.result with
    | failure reason =>
      rw [ok] at exit
      exact exit ▸ same _
    | success n =>
      rw [ok] at exit
      obtain ⟨equations,post⟩ := exit
      obtain ⟨us,writes,proof⟩ := methods m (List.mem_of_find?_eq_some hm) ctx b inv post
      obtain ⟨updates,facts⟩ := Writes.success run ok writes
      rw [updates] at equations
      exact proof facts equations

theorem sound (same : ∀ s, Ordered e s s ord)
    (methods : ∀ m ∈ d.methods, Check d e m ord) : Monotone d e ord :=
  step_sound (rel := fun a b => Ordered e a b ord) same methods

theorem history_sound {rel : State → State → Prop} (same : ∀ s, rel s s)
    (chain : ∀ {a b c}, rel a b → rel b c → rel a c)
    (methods : ∀ m ∈ d.methods, StepCheck d rel m) :
    ∀ a b, History d a b → rel a b := by
  intro a b path
  induction path with
  | nil => exact same _
  | next _ call ih => exact chain ih (step_sound same methods _ _ _ _ _ call)

end Hence.DSL.Property
