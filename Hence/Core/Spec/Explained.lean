import Hence.Core.Spec.Real
import Hence.Core.Spec.Reverts
import Hence.Core.Spec.Source

/-!
The list of revert conditions is complete, for every specification.

`Step.trace` and `Body.trace` are the runs of `Meaning` that also remember the
statement where they fail, and `method_flow` proves that they are the same runs.
`method_explained` shows that every such statement has a row whose condition is
true there. `Spec.enter_listed` and `Spec.create_listed` state it for a call and
for a creation.

It is assumed that the source was accepted by the parser, that addresses are
below 2^160 and the other facts about the call below 2^256, and that stored
values have their declared types. Three reasons lie outside of a flow: a static
call (`Spec.static_listed`, `Spec.view_quiet`), an entry during a call (`Spec.reentry_listed`) and running out of gas, which is not listed.
-/
namespace Hence.Core.Spec

variable {p : Core.Spec} {f : Frame} {c : Ctx} {k : Known}

/- ## Expressions -/

/-- The condition has a value and it is true (`yes`) or false. -/
def Truth (f : Frame) (c : Ctx) (e : Expr) (yes : Bool) : Prop :=
  ∃ v, f.eval c e = some v ∧ (v ≠ 0 ↔ yes = true)

def Lacks (f : Frame) (c : Ctx) (o : Op) (x y : Expr) : Prop :=
  ∃ a b, f.eval c x = some a ∧ f.eval c y = some b ∧ o.apply a b = none

def AllTrue (f : Frame) (c : Ctx) (path : List Branch) : Prop := ∀ b ∈ path, Truth f c b.test b.taken

mutual
theorem partial_expr (f : Frame) (c : Ctx) (k : Known) : ∀ (e : Expr), e.scoped f.env.length = true →
    f.eval c e = none → ∃ path o x y, (path,.undefined o x y) ∈ e.partials k ∧ AllTrue f c path ∧ Lacks f c o x y
  | .lit n, _, h => by simp [Frame.eval,Expr.eval] at h
  | .ctx a, _, h => by simp [Frame.eval,Expr.eval] at h
  | .var i, s, h => by simp [Frame.eval,Expr.eval,Expr.scoped] at h s; omega
  | .read t keys, s, h => by
    have h : f.evalAll c keys = none := by
      cases e : f.evalAll c keys with
      | none => rfl
      | some vs => simp [Frame.eval,Frame.evalAll,Expr.eval] at h e; simp [e] at h
    simpa [Expr.partials] using partial_all f c k keys (by simpa [Expr.scoped] using s) h
  | .op o x y, s, h => by
    simp only [Expr.scoped,Bool.and_eq_true] at s
    cases ex : f.eval c x with
    | none =>
      obtain ⟨path,o,a,b,m,r⟩ := partial_expr f c k x s.1 ex
      exact ⟨path,o,a,b,by simp [Expr.partials,m],r⟩
    | some a => cases ey : f.eval c y with
      | none =>
        obtain ⟨path,o,a,b,m,r⟩ := partial_expr f c k y s.2 ey
        exact ⟨path,o,a,b,by simp [Expr.partials,m],r⟩
      | some b =>
        have lack : o.apply a b = none := by
          simp only [Frame.eval,Expr.eval] at h ex ey; simpa [ex,ey] using h
        refine ⟨[],o,x,y,?_,by simp [AllTrue],a,b,ex,ey,lack⟩
        cases o <;> simp [Op.apply,Expr.partials] at lack ⊢
  | .ite t x y, s, h => by
    simp only [Expr.scoped,Bool.and_eq_true] at s
    cases et : f.eval c t with
    | none =>
      obtain ⟨path,o,a,b,m,r⟩ := partial_expr f c k t s.1.1 et
      exact ⟨path,o,a,b,by simp [Expr.partials,m],r⟩
    | some v =>
      by_cases z : v = 0
      · have ey : f.eval c y = none := by
          simp only [Frame.eval,Expr.eval] at h et ⊢; simpa [et,z] using h
        obtain ⟨path,o,a,b,m,r,l⟩ := partial_expr f c k y s.2 ey
        refine ⟨⟨k,t,false⟩ :: path,o,a,b,?_,?_,l⟩
        · simp [Expr.partials,m]
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact ⟨v,et,by simp [z]⟩
          · exact r b hb
      · have ex : f.eval c x = none := by
          simp only [Frame.eval,Expr.eval] at h et ⊢; simpa [et,z] using h
        obtain ⟨path,o,a,b,m,r,l⟩ := partial_expr f c k x s.1.2 ex
        refine ⟨⟨k,t,true⟩ :: path,o,a,b,?_,?_,l⟩
        · simp [Expr.partials,m]
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact ⟨v,et,by simp [z]⟩
          · exact r b hb
theorem partial_all (f : Frame) (c : Ctx) (k : Known) : ∀ (es : List Expr), scopedAll f.env.length es = true →
    f.evalAll c es = none → ∃ path o x y, (path,.undefined o x y) ∈ partialsAll k es ∧ AllTrue f c path ∧ Lacks f c o x y
  | [], _, h => by simp [Frame.evalAll,Spec.evalAll] at h
  | e :: es, s, h => by
    simp only [scopedAll,Bool.and_eq_true] at s
    cases ee : f.eval c e with
    | none =>
      obtain ⟨path,o,a,b,m,r⟩ := partial_expr f c k e s.1 ee
      exact ⟨path,o,a,b,by simp [partialsAll,m],r⟩
    | some v =>
      have ees : f.evalAll c es = none := by
        cases e2 : f.evalAll c es with
        | none => rfl
        | some vs => simp only [Frame.eval,Frame.evalAll,Spec.evalAll] at h ee e2; simp [ee,e2] at h
      obtain ⟨path,o,a,b,m,r⟩ := partial_all f c k es s.2 ees
      exact ⟨path,o,a,b,by simp [partialsAll,m],r⟩
end

theorem truth_facts (f : Frame) (c : Ctx) (e : Expr) (b : Bool) (h : Truth f c e b) :
    ∀ q ∈ e.facts b, Truth f c q.1 q.2 := by
  fun_induction Expr.facts e b with
  | case1 x b ih =>
    apply ih
    obtain ⟨v,ev,iff⟩ := h
    simp only [Frame.eval,Expr.eval] at ev
    cases ex : x.eval f.state c f.env with
    | none => simp [ex] at ev
    | some w =>
      simp [ex] at ev
      refine ⟨w,ex,?_⟩
      by_cases z : w = 0 <;> simp [z] at ev ⊢ <;> cases b <;> simp_all
  | case2 x y ix iy =>
    obtain ⟨v,ev,iff⟩ := h
    simp only [Frame.eval,Expr.eval] at ev
    cases ex : x.eval f.state c f.env with
    | none => simp [ex] at ev
    | some w =>
      by_cases z : w = 0
      · simp [ex,z] at ev; simp [← ev] at iff
      · simp [ex,z] at ev
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact ix ⟨w,ex,by simp [z]⟩ q hq
        · exact iy ⟨v,ev,iff⟩ q hq
  | case3 x y ix iy =>
    obtain ⟨v,ev,iff⟩ := h
    simp only [Frame.eval,Expr.eval] at ev
    cases ex : x.eval f.state c f.env with
    | none => simp [ex] at ev
    | some w =>
      by_cases z : w = 0
      · simp [ex,z] at ev
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact ix ⟨w,ex,by simp [z]⟩ q hq
        · exact iy ⟨v,ev,iff⟩ q hq
      · simp [ex,z] at ev; simp [← ev] at iff
  | case4 e b => intro q hq; simp at hq; subst hq; exact h

theorem Truth.unique {f : Frame} {c : Ctx} {e : Expr} {a b : Bool} (x : Truth f c e a) (y : Truth f c e b) : a = b := by
  obtain ⟨v,ev,h⟩ := x
  obtain ⟨w,ew,g⟩ := y
  rw [ev] at ew
  cases ew
  cases a <;> cases b <;> simp_all

def FactsTrue (f : Frame) (c : Ctx) (facts : List (Expr × Bool)) : Prop := ∀ q ∈ facts, Truth f c q.1 q.2

theorem positive_eval (f : Frame) (c : Ctx) : ∀ (y : Expr) (v : Nat), y.positive = true → f.eval c y = some v → v ≠ 0
  | .lit n, v, h, e => by simp [Expr.positive,Frame.eval,Expr.eval] at h e; omega
  | .ite t x y, v, h, e => by
    simp only [Expr.positive,Bool.and_eq_true] at h
    simp only [Frame.eval,Expr.eval] at e
    cases et : t.eval f.state c f.env with
    | none => simp [et] at e
    | some w =>
      by_cases z : w = 0
      · simp [et,z] at e; exact positive_eval f c y v h.2 e
      · simp [et,z] at e; exact positive_eval f c x v h.1 e
  | .var _, _, h, _ | .ctx _, _, h, _ | .read .., _, h, _ | .op .., _, h, _ => by simp [Expr.positive] at h

/-- Facts exclude an undefined operation only if it is defined. -/
theorem not_excluded {f : Frame} {c : Ctx} {facts : List (Expr × Bool)} {o : Op} {x y : Expr}
    (known : FactsTrue f c facts) (lack : Lacks f c o x y) : (Cause.undefined o x y).excluded facts = false := by
  obtain ⟨a,b,ex,ey,none⟩ := lack
  have cmp : ∀ (o : Op) (u v : Expr) (m n : Nat) (t : Bool), f.eval c u = some m → f.eval c v = some n →
      facts.contains (.op o u v,t) = true → ∃ w, o.apply m n = some w ∧ (w ≠ 0 ↔ t = true) := by
    intro o u v m n t eu ev mem
    obtain ⟨w,ew,iff⟩ := known _ (List.contains_iff_mem.mp mem)
    simp only [Frame.eval,Expr.eval] at ew eu ev
    simp [eu,ev] at ew
    exact ⟨w,ew,iff⟩
  have zero : f.eval c (.lit 0) = some 0 := rfl
  have order : b > a → orders facts y x = false := by
    intro lt
    simp only [orders,Bool.or_eq_false_iff]
    refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩ <;> refine Bool.eq_false_iff.mpr fun m => ?_
    · obtain ⟨w,ew,iff⟩ := cmp _ _ _ _ _ _ ey ex m; simp [Op.apply] at ew iff; split at ew <;> omega
    · obtain ⟨w,ew,iff⟩ := cmp _ _ _ _ _ _ ey ex m; simp [Op.apply] at ew iff; split at ew <;> omega
    · obtain ⟨w,ew,iff⟩ := cmp _ _ _ _ _ _ ey ex m; simp [Op.apply] at ew iff; split at ew <;> omega
    · obtain ⟨w,ew,iff⟩ := cmp _ _ _ _ _ _ ex ey m; simp [Op.apply] at ew iff; split at ew <;> omega
    · obtain ⟨w,ew,iff⟩ := cmp _ _ _ _ _ _ ex ey m; simp [Op.apply] at ew iff; split at ew <;> omega
    · obtain ⟨w,ew,iff⟩ := cmp _ _ _ _ _ _ ex ey m; simp [Op.apply] at ew iff; split at ew <;> omega
  have non : b = 0 → nonzero facts y = false := by
    intro z
    simp only [nonzero,Bool.or_eq_false_iff]
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩ <;> refine Bool.eq_false_iff.mpr fun m => ?_
    · exact positive_eval f c y b m ey z
    · obtain ⟨w,ew,iff⟩ := cmp _ _ _ _ _ _ zero ey m; simp [Op.apply] at ew iff; split at ew <;> omega
    · obtain ⟨w,ew,iff⟩ := cmp _ _ _ _ _ _ ey zero m; simp [Op.apply] at ew iff; split at ew <;> omega
    · obtain ⟨w,ew,iff⟩ := cmp _ _ _ _ _ _ ey zero m; simp [Op.apply] at ew iff; split at ew <;> omega
  cases o <;> simp [Op.apply] at none <;> simp only [Cause.excluded]
  · rw [order (by omega),Bool.or_false]
    refine Bool.eq_false_iff.mpr fun e => ?_
    rw [eq_of_beq e,zero] at ey
    cases ey; omega
  · exact non none
  · exact non none

/-- Every undefined expression leaves a row. -/
theorem undefineds_complete {f : Frame} {c : Ctx} (k : Known) {facts : List (Expr × Bool)} {es : List Expr}
    (known : FactsTrue f c facts) (sc : scopedAll f.env.length es = true) (h : f.evalAll c es = none) :
    ∃ path o x y, (path,.undefined o x y) ∈ undefineds k facts es ∧ AllTrue f c path ∧ Lacks f c o x y := by
  obtain ⟨path,o,x,y,mem,true_,lack⟩ := partial_all f c k es sc h
  let rows := (partialsAll k es).filter fun (path,c) =>
    !c.excluded (facts ++ path.flatMap fun b => b.test.facts b.taken)
  -- The shortest path to this operation is kept.
  suffices ∀ n (path : List Branch), path.length = n → (path,Cause.undefined o x y) ∈ rows → AllTrue f c path →
      ∃ path', (path',Cause.undefined o x y) ∈ undefineds k facts es ∧ AllTrue f c path' by
    obtain ⟨path',m,t⟩ := this _ path rfl (by
      refine List.mem_filter.mpr ⟨mem,?_⟩
      have all : FactsTrue f c (facts ++ path.flatMap fun b => b.test.facts b.taken) := by
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact known q hq
        · obtain ⟨b,hb,hq⟩ := List.mem_flatMap.mp hq
          exact truth_facts f c _ _ (true_ b hb) q hq
      simp [not_excluded all lack]) true_
    exact ⟨path',o,x,y,m,t,lack⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro path len mem true_
    by_cases short : rows.any (fun (path',c') => Cause.undefined o x y == c' &&
        path'.length < path.length && path'.isPrefixOf path) = true
    · obtain ⟨⟨path',c'⟩,mem',h⟩ := List.any_eq_true.mp short
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      obtain ⟨⟨rfl,lt⟩,pre⟩ := h
      exact ih path'.length (len ▸ lt) path' rfl mem' fun b hb =>
        true_ b ((List.isPrefixOf_iff_prefix.mp pre).subset hb)
    · refine ⟨path,?_,true_⟩
      simp only [undefineds]
      refine List.mem_filter.mpr ⟨List.mem_eraseDups.mpr mem,?_⟩
      rw [Bool.eq_false_iff.mpr short]
      rfl

/- ## Bounds -/

theorem Ctx.Real.limit (real : c.Real) : ∀ a : Ambient, c.get a < a.limit
  | .sender => real.sender
  | .self => real.self
  | .value => real.value
  | .balance => real.balance
  | .time => real.time

def Below (b : Option Nat) (v : Nat) : Prop := ∀ n, b = some n → v < n

/-- The bounds describe these values, one by one. -/
def Bounded (k : List (Option Nat)) (env : List Nat) : Prop :=
  k.length = env.length ∧ ∀ (i : Nat) (b : Option Nat) (v : Nat), k[i]? = some b → env[i]? = some v → Below b v

theorem Ty.has_iff (t : Ty) (n : Nat) : t.has n = true ↔ Below t.bound n := by
  unfold Ty.has Below
  cases t.bound <;> simp

theorem Bounded.nil : Bounded [] [] := ⟨rfl,by simp⟩

theorem Bounded.cons {b : Option Nat} {k : List (Option Nat)} {v : Nat} {vs : List Nat} (h : Below b v)
    (t : Bounded k vs) : Bounded (b :: k) (v :: vs) := by
  refine ⟨by simp [t.1],fun i a w ha hw => ?_⟩
  cases i with
  | zero => simp only [List.getElem?_cons_zero,Option.some.injEq] at ha hw; subst ha hw; exact h
  | succ i => exact t.2 i a w (by simpa using ha) (by simpa using hw)

/-- The bounds of the tables are true in this state. -/
def Low (cap : Caps) (s : State) : Prop := ∀ t us ks, Bounded us ks → Below (cap t us) (s t ks)

/-- The sums over the table count the entry at this place. -/
def Placed (p : Spec) (u : Update) : Prop := ∀ i ∈ p.invariants, ∀ tys total, i.rule = .whole u.table tys total → keysFit tys u.keys

/-- What `l` claims is true in all states of `G` for updates of `K`. -/
structure Fine (p : Spec) (first : Bool) (l : Limits) (G : State → Prop) (K : Update → Prop) : Prop where
  typed : ∀ {s}, G s → Typed p.tables s
  low : ∀ {s}, G s → Low l.caps s
  solves : l.solves = true → ∀ {s us}, G s → (∀ u ∈ us, K u) → (∃ u ∈ us, (∃ k, u.delta = .solve k) ∧ Placed p u) →
    (∀ u ∈ us, clash (deltas us u.table u.keys) = false ∧ funded (deltas us u.table u.keys) (s u.table u.keys) = true) →
    ∃ t, Solution p first us s t

/-- Every value of such an update is in `K`. -/
def Allows (K : Update → Prop) (writes : List (String × Delta)) : Prop :=
  ∀ w ∈ writes, ∀ keys d, d.kind = w.2 → K ⟨w.1,keys,d⟩

theorem Allows.left {K : Update → Prop} {a b} (h : Allows K (a ++ b)) : Allows K a :=
  fun w m => h w (List.mem_append_left _ m)

theorem Allows.right {K : Update → Prop} {a b} (h : Allows K (a ++ b)) : Allows K b :=
  fun w m => h w (List.mem_append_right _ m)

theorem Change.eval_kind {ch : Change} {f : Frame} {d : Delta} (h : ch.eval f c = some d) : d.kind = ch.kind := by
  cases ch with
  | solve => cases h; rfl
  | set e | add e | sub e =>
    simp only [Change.eval] at h
    cases ev : f.eval c e <;> simp [ev] at h
    subst h; rfl

theorem Low.declared {s : State} (typed : Typed p.tables s) : Low p.declared s := by
  intro t us ks _ m hm
  simp only [Spec.declared] at hm
  cases e : p.tables.find? (·.name == t) with
  | none => simp [e] at hm
  | some row =>
    simp only [e,Option.bind_some] at hm
    have name : row.name = t := by simpa using List.find?_some e
    exact name ▸ (Ty.has_iff _ _).mp (typed row (List.mem_of_find?_eq_some e) ks) m hm

mutual
theorem upper_sound {s : State} {env : List Nat} {k : List (Option Nat)} (real : c.Real)
    (low : Low cap s) (known : Bounded k env) : ∀ (e : Expr) (v : Nat),
    e.eval s c env = some v → Below (e.upper cap k) v
  | .lit n, v, h => by simp [Expr.eval] at h; intro m hm; simp [Expr.upper] at hm; omega
  | .var i, v, h => by
    intro m hm
    rw [Expr.eval] at h
    rw [Expr.upper] at hm
    cases e : k[i]? with
    | none => rw [e] at hm; cases hm
    | some b => rw [e] at hm; exact known.2 i b v e h m hm
  | .ctx a, v, h => by
    intro m hm
    rw [Expr.eval] at h
    rw [Expr.upper] at hm
    cases h
    cases hm
    exact real.limit a
  | .read t keys, v, h => by
    intro m hm
    simp only [Expr.upper] at hm
    simp only [Expr.eval] at h
    cases ek : evalAll s c env keys with
    | none => simp [ek] at h
    | some ks =>
      simp [ek] at h
      exact h ▸ low t _ ks (uppers_sound real low known keys ks ek) m hm
  | .ite t x y, v, h => by
    intro m hm
    simp only [Expr.eval] at h
    simp only [Expr.upper] at hm
    split at hm
    · next a b ea eb =>
      cases hm
      cases et : t.eval s c env with
      | none => simp [et] at h
      | some w =>
        by_cases z : w = 0
        · simp [et,z] at h; have := upper_sound real low known y v h b eb; omega
        · simp [et,z] at h; have := upper_sound real low known x v h a ea; omega
    · cases hm
  | .op o x y, v, h => by
    intro m hm
    simp only [Expr.eval] at h
    cases ex : x.eval s c env with
    | none => simp [ex] at h
    | some a => cases ey : y.eval s c env with
      | none => simp [ex,ey] at h
      | some b =>
        simp only [ex,ey,Option.bind_eq_bind,Option.bind_some] at h
        have hx := upper_sound real low known x a ex
        have hy := upper_sound real low known y b ey
        simp only [Expr.upper] at hm
        cases o with
        | add | mul =>
          cases ux : x.upper cap k <;> cases uy : y.upper cap k <;>
            simp only [ux,uy,Option.some.injEq,reduceCtorEq] at hm
          have hx := hx _ ux
          have hy := hy _ uy
          simp only [Op.apply,Option.some.injEq] at h
          subst h hm
          first | omega | exact Nat.lt_succ_of_le (Nat.mul_le_mul (Nat.le_pred_of_lt hx) (Nat.le_pred_of_lt hy))
        | sub | div | mod =>
          have hx := hx m (by simpa using hm)
          simp only [Op.apply] at h
          split at h <;> simp only [Option.some.injEq,reduceCtorEq] at h
          first
            | omega
            | exact h ▸ Nat.lt_of_le_of_lt (Nat.div_le_self a b) hx
            | exact h ▸ Nat.lt_of_le_of_lt (Nat.mod_le a b) hx
        | eq | lt | le =>
          simp only [Op.apply,Option.some.injEq] at h
          simp only [Option.some.injEq] at hm
          split at h <;> omega
        | pow => cases x.upper cap k <;> cases y.upper cap k <;> simp at hm
theorem uppers_sound {s : State} {env : List Nat} {k : List (Option Nat)} (real : c.Real)
    (low : Low cap s) (known : Bounded k env) : ∀ (es : List Expr) (vs : List Nat),
    evalAll s c env es = some vs → Bounded (uppers cap k es) vs
  | [], vs, h => by simp [evalAll] at h; subst h; exact .nil
  | e :: es, vs, h => by
    simp only [evalAll] at h
    cases e1 : e.eval s c env with
    | none => simp [e1] at h
    | some v => cases e2 : evalAll s c env es with
      | none => simp [e1,e2] at h
      | some us =>
        simp [e1,e2] at h; subst h
        exact .cons (upper_sound real low known e v e1) (uppers_sound real low known es us e2)
end

theorem uppers_map (k : List (Option Nat)) : ∀ es : List Expr, uppers cap k es = es.map (·.upper cap k)
  | [] => rfl
  | e :: es => by simp [uppers,uppers_map k es]

/- ## Runs that remember where they fail -/

/-- A branch that was taken, with the values at that moment. -/
structure Taken where
  frame : Frame
  test : Expr
  yes : Bool

/-- A statement that was reached and made the run fail. -/
structure Point where
  line : Nat
  /-- All branches that lead to the statement. -/
  path : List Taken
  frame : Frame
  /-- The whole change, if it cannot be committed. -/
  updates : List Update := []
  /-- The answer of the other contract, if that is the reason. -/
  reply : Option Reply := none

/-- What the other contract said when it failed. -/
def Point.said (pt : Point) : List UInt8 := (pt.reply.map Reply.said).getD []

/-- A flow whose failures carry the statements that caused them. -/
inductive Trace where
  | done (result : Outcome)
  | fail (why : Failure) (points : List Point)
  | stuck
  | call (request : Request) (window : Option Window) (resume : State → Reply → Trace)

def Trace.flow : Trace → Flow
  | .done r => .done r
  | .fail why _ => .fail why
  | .stuck => .stuck
  | .call q w k => .call q w fun s r => (k s r).flow

structure Here where
  line : Nat
  path : List Taken := []

def Here.point (h : Here) (f : Frame) : Point := ⟨h.line,h.path,f,[],none⟩

/-- `writes` holds the statement of every update. -/
structure Track extends Frame where
  writes : List Point := []

def Track.bind (t : Track) (vs : List Nat) : Track := {t with env := t.env ++ vs}
def Track.blame (t : Track) : List Point := t.writes.map ({· with updates := t.updates})

open Classical in
noncomputable def Step.trace (p : Spec) (first : Bool) (c : Ctx) (h : Here) (t : Track) (next : Track → Trace) :
    Step → Trace
  | .bind e => match t.toFrame.eval c e with
    | some v => next (t.bind [v])
    | none => .fail .empty [h.point t.toFrame]
  | .choose k test =>
    let holds := fun n => test.True t.state c (t.env ++ [n])
    if e : ∃ n, k.Picks holds n then next (t.bind [e.choose])
    else if k = .only ∧ ∃ n, holds n then .stuck else .fail .empty [h.point t.toFrame]
  | .require test why => match t.toFrame.eval c test with
    | none => .fail .empty [h.point t.toFrame]
    | some 0 => .fail (why.eval p t.toFrame c []) [h.point t.toFrame]
    | some _ => next t
  | .write table keys change => match t.toFrame.evalAll c keys, change.eval t.toFrame c with
    | some ks, some d => next {t with
        updates := t.updates ++ [⟨table,ks,d⟩], writes := t.writes ++ [h.point t.toFrame]}
    | _, _ => .fail .empty [h.point t.toFrame]
  | .emit event es => match t.toFrame.evalAll c es, p.events.find? (·.name == event) with
    | some vs, some d =>
      if accepts (d.inputs.map Prod.fst) vs then next {t with logs := t.logs ++ [⟨event,vs⟩]}
      else .fail .empty [h.point t.toFrame]
    | _, _ => .fail .empty [h.point t.toFrame]
  | .call target sig es value trust during why =>
    match t.toFrame.eval c target, t.toFrame.evalAll c es, t.toFrame.eval c value with
    | some a, some vs, some v =>
      if ¬ (accepts sig.inputs vs ∧ v < 2^256) then .fail .empty [h.point t.toFrame] else
      let answer (g : Track) (r : Reply) : Trace := match r with
        | .returned rs => if accepts sig.outputs rs then next (g.bind rs)
          else .fail (why.eval p t.toFrame c []) [{h.point t.toFrame with reply := some (.returned rs)}]
        | .failed said => .fail (why.eval p t.toFrame c said) [{h.point t.toFrame with reply := some (.failed said)}]
      if during = [] then
        .call (.call a v sig vs trust) none fun _ r => answer t r
      else match commit p first t.state t.updates with
        | .ok u => .call (.call a v sig vs trust) (some ⟨u,during⟩) fun s r =>
            answer {t with state := s, updates := [], writes := []} r
        | .fail => .fail .empty t.blame
        | .stuck => .stuck
    | _, _, _ => .fail .empty [h.point t.toFrame]
  | .send target value gas during why => match t.toFrame.eval c target, t.toFrame.eval c value with
    | some a, some v =>
      if 2^256 ≤ v then .fail .empty [h.point t.toFrame] else
      let answer (g : Track) (r : Reply) : Trace := match r with
        | .returned _ => next g
        | .failed said => .fail (why.eval p t.toFrame c said) [{h.point t.toFrame with reply := some (.failed said)}]
      if during = [] then .call (.send a v gas) none fun _ r => answer t r
      else match commit p first t.state t.updates with
        | .ok u => .call (.send a v gas) (some ⟨u,during⟩) fun s r =>
            answer {t with state := s, updates := [], writes := []} r
        | .fail => .fail .empty t.blame
        | .stuck => .stuck
    | _, _ => .fail .empty [h.point t.toFrame]
  | .create name inputs es value why => match t.toFrame.evalAll c es, t.toFrame.eval c value with
    | some vs, some v =>
      if ¬ (accepts inputs vs ∧ v < 2^256) then .fail .empty [h.point t.toFrame] else
      .call (.create name inputs vs v) none fun _ r => match r with
        | .returned [a] => if a ≠ 0 ∧ a < 2^160 then next (t.bind [a])
          else .fail (why.eval p t.toFrame c r.said) [{h.point t.toFrame with reply := some r}]
        | _ => .fail (why.eval p t.toFrame c r.said) [{h.point t.toFrame with reply := some r}]
    | _, _ => .fail .empty [h.point t.toFrame]

noncomputable def Body.trace (p : Spec) (first : Bool) (c : Ctx) :
    Body → Here → Track → (Point → List Nat → Track → Trace) → (Track → Trace) → Trace
  | .stop, _, t, _, next => next t
  | .ret es, h, t, back, _ => match t.toFrame.evalAll c es with
    | some vs => back (h.point t.toFrame) vs t
    | none => .fail .empty [h.point t.toFrame]
  | .step line _ s rest, h, t, back, next =>
    s.trace p first c {h with line} t fun g => rest.trace p first c {h with line} g back next
  | .branch line test yes no rest, h, t, back, next =>
    let join := fun g : Track => rest.trace p first c {h with line} {g with env := t.env} back next
    match t.toFrame.eval c test with
    | none => .fail .empty [(Here.mk line h.path).point t.toFrame]
    | some 0 => no.trace p first c ⟨line,h.path ++ [⟨t.toFrame,test,false⟩]⟩ t back join
    | some _ => yes.trace p first c ⟨line,h.path ++ [⟨t.toFrame,test,true⟩]⟩ t back join
  | .inline line _ _ args body rest, h, t, back, next =>
    let after := fun vs (g : Track) =>
      rest.trace p first c {h with line} {g with env := t.env ++ vs} back next
    match t.toFrame.evalAll c args with
    | none => .fail .empty [(Here.mk line h.path).point t.toFrame]
    | some vs => body.trace p first c {h with line} {t with env := vs} (fun _ => after) (after [])

/-- The end of a run. If the results do not fit and the changes cannot be booked either, the changes are blamed:
a caller can do something about a debit that is not covered. -/
noncomputable def ending (p : Spec) (first : Bool) (outputs : List Slot) (at' : List Point) (vs : List Nat)
    (t : Track) : Trace :=
  if ¬ accepts outputs vs then .fail .empty (match commit p first t.state t.updates with | .fail => t.blame | _ => at')
  else match commit p first t.state t.updates with
    | .ok u => .done ⟨u,vs,t.logs⟩
    | .fail => .fail .empty t.blame
    | .stuck => .stuck

noncomputable def Method.trace (p : Spec) (first : Bool) (m : Method) (s : State) (c : Ctx)
    (args : List Nat) : Trace :=
  let t : Track := {state := s, env := args}
  if ¬ accepts m.inputs args then .fail .empty [(Here.mk 0 []).point t.toFrame]
  else if c.value ≠ 0 ∧ m.payable = false then .fail .empty [(Here.mk 0 []).point t.toFrame]
  else m.body.trace p first c ⟨m.line,[]⟩ t (fun pt => ending p first m.outputs [pt])
    (ending p first m.outputs [] [])

/- ### They are the runs of the semantics -/

theorem step_flow {first : Bool} (st : Step) {h : Here} {t : Track} {next : Track → Trace} {next' : Frame → Flow}
    (same : ∀ g : Track, (next g).flow = next' g.toFrame) :
    (st.trace p first c h t next).flow = st.run p first c t.toFrame next' := by
  cases st <;> unfold Step.trace Step.run <;> dsimp only
  case bind e => cases t.toFrame.eval c e <;> first | rfl | exact same _
  case choose k test =>
    split
    · exact same _
    · split <;> rfl
  case require test why =>
    cases t.toFrame.eval c test with
    | none => rfl
    | some v => cases v <;> first | rfl | exact same _
  case write table keys change =>
    cases t.toFrame.evalAll c keys <;> cases change.eval t.toFrame c <;> first | rfl | exact same _
  case emit event es =>
    cases t.toFrame.evalAll c es <;> cases p.events.find? (·.name == event) <;> try rfl
    dsimp only
    split <;> first | rfl | exact same _
  case send target value gas during why =>
    cases t.toFrame.eval c target <;> cases t.toFrame.eval c value <;> try rfl
    dsimp only
    split
    · rfl
    · split
      · simp only [Trace.flow]
        congr 1
        funext _ r
        cases r <;> first | rfl | exact same _
      · cases commit p first t.state t.updates <;> try rfl
        simp only [Trace.flow]
        congr 1
        funext _ r
        cases r <;> first | rfl | exact same _
  case create name inputs es value why =>
    cases t.toFrame.evalAll c es <;> cases t.toFrame.eval c value <;> try rfl
    dsimp only
    split
    · rfl
    · simp only [Trace.flow]
      congr 1
      funext _ r
      match r with
      | .failed _ | .returned [] | .returned (_ :: _ :: _) => rfl
      | .returned [a] => dsimp only; split <;> first | rfl | exact same _
  case call target sig es value trust during why =>
    cases t.toFrame.eval c target <;> cases t.toFrame.evalAll c es <;> cases t.toFrame.eval c value <;> try rfl
    dsimp only
    split
    · rfl
    · split
      · simp only [Trace.flow]
        congr 1
        funext _ r
        cases r <;> dsimp only
        · rfl
        · split <;> first | rfl | exact same _
      · cases commit p first t.state t.updates <;> try rfl
        simp only [Trace.flow]
        congr 1
        funext s r
        cases r <;> dsimp only
        · rfl
        · split <;> first | rfl | exact same _

theorem body_flow {first : Bool} (b : Body) : ∀ {h : Here} {t : Track} {back : Point → List Nat → Track → Trace}
    {next : Track → Trace} {back' : List Nat → Frame → Flow} {next' : Frame → Flow},
    (∀ pt vs g, (back pt vs g).flow = back' vs g.toFrame) → (∀ g, (next g).flow = next' g.toFrame) →
    (b.trace p first c h t back next).flow = b.run p first c t.toFrame back' next' := by
  induction b with
  | stop => intro h t back next back' next' _ hn; exact hn t
  | ret es =>
    intro h t back next back' next' hb _
    unfold Body.trace Body.run
    cases t.toFrame.evalAll c es <;> first | rfl | exact hb _ _ _
  | step _ _ st rest ih =>
    intro h t back next back' next' hb hn
    exact step_flow st fun g => ih hb hn
  | branch _ test yes no rest iy ino ir =>
    intro h t back next back' next' hb hn
    unfold Body.trace Body.run
    dsimp only
    cases t.toFrame.eval c test with
    | none => rfl
    | some v => cases v with
      | zero => exact ino hb fun g => ir hb hn
      | succ => exact iy hb fun g => ir hb hn
  | inline _ _ _ args body rest ib ir =>
    intro h t back next back' next' hb hn
    unfold Body.trace Body.run
    dsimp only
    cases t.toFrame.evalAll c args with
    | none => rfl
    | some vs => exact ib (fun _ vs g => ir hb hn) fun g => ir hb hn

theorem method_flow {first : Bool} (m : Method) (s : State) (args : List Nat) :
    (m.trace p first s c args).flow = m.flow p first s c args := by
  have done : ∀ pts vs (g : Track), (ending p first m.outputs pts vs g).flow =
      finish p first m.outputs vs g.toFrame := by
    intro pts vs g
    unfold ending finish
    split
    · rfl
    · cases commit p first g.state g.updates <;> rfl
  unfold Method.trace Method.flow
  dsimp only
  split
  · rfl
  · split
    · rfl
    · exact body_flow m.body (fun pt vs g => done _ vs g) (done _ _)

/- ## What a row says -/

/-- The condition of a row is true at this statement. A choice is judged where it is made and not
where its value is written or used, also on the same line. In the same way the width of a number is judged where the number leaves the method and
not at an update on the same line. An unknown is blamed only if all debits are covered. -/
def Cause.Holds (p : Spec) (first : Bool) (c : Ctx) (m : Method) (input : List Nat) (pt : Point) : Cause → Prop
  | .arguments _ => accepts m.inputs input = false
  | .ether => c.value ≠ 0 ∧ m.payable = false
  | .require test => Truth pt.frame c test false
  | .undefined o x y => Lacks pt.frame c o x y
  | .unsolvable k _ vars test =>
    pt.updates = [] ∧ pt.frame.env.length = vars ∧ ¬ ∃ n, k.Picks (fun n => test.True pt.frame.state c (pt.frame.env ++ [n])) n
  | .large _ _ limit e => pt.updates = [] ∧ ∃ v, pt.frame.eval c e = some v ∧ limit ≤ v
  | .call sig _ => ∃ r, pt.reply = some r ∧ ∀ vs, r = .returned vs → accepts sig.outputs vs = false
  | .send .. => ∃ said, pt.reply = some (.failed said)
  | .create _ => ∃ r, pt.reply = some r ∧ ∀ a, r = .returned [a] → a = 0 ∨ 2^160 ≤ a
  | .uncovered table keys _ => ∃ ks, pt.frame.evalAll c keys = some ks ∧
      pt.frame.state table ks < debits (deltas pt.updates table ks)
  | .outside table keys ty => ∃ ks, pt.frame.evalAll c keys = some ks ∧
      ty.has (pt.frame.state.update pt.updates table ks) = false
  | .unbalanced .. =>
    (∀ u ∈ pt.updates, debits (deltas pt.updates u.table u.keys) ≤ pt.frame.state u.table u.keys) ∧
      ¬ ∃ t, Solution p first pt.updates pt.frame.state t
  -- A method called from outside never fails for these reasons.
  | .static | .reentry _ => False

def Taken.True (c : Ctx) (b : Taken) : Prop := Truth b.frame c b.test b.yes

/-- The row names this statement and this reason, its branches are those that
    were taken, and its condition is true. -/
structure Revert.Holds (p : Spec) (first : Bool) (c : Ctx) (m : Method) (input : List Nat) (pt : Point)
    (why : Failure) (r : Revert) : Prop where
  line : r.line = pt.line
  data : why = r.data.eval p pt.frame c pt.said
  /-- The last branches can lie inside the failing expression. -/
  path : ∃ inner, r.path.map (fun b => (b.test,b.taken)) =
      pt.path.map (fun b => (b.test,b.yes)) ++ inner.map (fun b => (b.test,b.taken)) ∧
    (∀ b ∈ pt.path, b.True c) ∧ AllTrue pt.frame c inner
  cause : r.cause.Holds p first c m input pt

/-- Some answers of the other contracts lead to this failure. An open window
    lets them change the state, but only to one with values of the declared types. -/
inductive Trace.ReachesIn (G : State → Prop) (why : Failure) (points : List Point) : Trace → Prop
  | now : ReachesIn G why points (.fail why points)
  | later {q w k} (s : State) (r : Reply) (good : w ≠ none → G s) (rest : ReachesIn G why points (k s r)) :
      ReachesIn G why points (.call q w k)

section
variable {G : State → Prop} {K : Update → Prop} {l : Limits} {cap : Caps} {R : List Revert} {first : Bool} {m : Method} {input : List Nat}

def Explained (p : Spec) (G : State → Prop) (first : Bool) (c : Ctx) (m : Method) (input : List Nat) (R : List Revert) (t : Trace) : Prop :=
  ∀ why points, t.ReachesIn G why points → ∃ r ∈ R, ∃ pt ∈ points, r.Holds p first c m input pt why

theorem explained_fail {why : Failure} {points : List Point}
    (h : ∃ r ∈ R, ∃ pt ∈ points, r.Holds p first c m input pt why) : Explained p G first c m input R (.fail why points) := by
  intro why' points' reach
  cases reach
  exact h

theorem explained_call {q w k} (h : ∀ s r, (w ≠ none → G s) → Explained p G first c m input R (k s r)) :
    Explained p G first c m input R (.call q w k) := by
  intro why points reach
  cases reach with
  | later s r typed rest => exact h s r typed _ _ rest

theorem explained_done {r : Outcome} : Explained p G first c m input R (.done r) := by
  intro why points reach; cases reach

theorem explained_stuck : Explained p G first c m input R .stuck := by
  intro why points reach; cases reach

/-- What the listing knows about a place is true when the run gets there. -/
structure Fits (c : Ctx) (w : Site) (h : Here) (f : Frame) : Prop where
  line : w.line = h.line
  path : w.path.map (fun b => (b.test,b.taken)) = h.path.map (fun b => (b.test,b.yes))
  taken : ∀ b ∈ h.path, b.True c
  known : Bounded w.tops f.env
  facts : FactsTrue f c w.facts

theorem Fits.row {w : Site} {h : Here} {f : Frame} (fit : Fits c w h f) {cause : Cause} {data : Reason}
    (mem : w.row cause data ∈ R) (pt : Point) (line : pt.line = h.line) (path : pt.path = h.path)
    (frame : pt.frame = f) (holds : cause.Holds p first c m input pt) :
    ∃ r ∈ R, r.Holds p first c m input pt (data.eval p f c pt.said) :=
  ⟨_,mem,by rw [line]; exact fit.line,by rw [frame]; rfl,
    ⟨[],by simp [Site.row,path,fit.path],by rw [path]; exact fit.taken,by simp [AllTrue]⟩,holds⟩

theorem Fits.values {w : Site} {h : Here} {f : Frame} (fit : Fits c w h f) {es : List Expr}
    (sc : scopedAll f.env.length es = true) (none : f.evalAll c es = none) (rows : w.values es ⊆ R) :
    Explained p G first c m input R (.fail .empty [h.point f]) := by
  obtain ⟨path,o,x,y,mem,all,lack⟩ := undefineds_complete w.known fit.facts sc none
  refine explained_fail ⟨_,rows (List.mem_map.mpr ⟨_,mem,rfl⟩),_,List.mem_singleton.mpr rfl,?_⟩
  exact ⟨fit.line,rfl,⟨path,by simp [Site.row,Here.point,fit.path],fit.taken,all⟩,lack⟩

theorem Fits.single {w : Site} {h : Here} {f : Frame} (fit : Fits c w h f) {cause : Cause} {data : Reason}
    (mem : w.row cause data ∈ R) (reply : Option Reply)
    (holds : cause.Holds p first c m input {h.point f with reply}) :
    Explained p G first c m input R (.fail (data.eval p f c ({h.point f with reply} : Point).said) [{h.point f with reply}]) := by
  obtain ⟨r,hr,k⟩ := fit.row (data := data) mem {h.point f with reply} rfl rfl rfl holds
  exact explained_fail ⟨r,hr,_,List.mem_singleton.mpr rfl,k⟩

/- ### Values that do not fit -/

set_option exponentiation.threshold 512 in
theorem Slot.accepts_iff (s : Slot) (v : Nat) : s.accepts v = true ↔ Below s.limit v := by
  have carry : s.wire.carries v = true ↔ Below s.wire.limit v := by
    unfold Wire.carries Wire.limit Below
    cases s.wire <;> simp only [Option.some.injEq,forall_eq',decide_eq_true_eq,reduceCtorEq,false_implies,implies_true]
  rw [Slot.accepts,Bool.and_eq_true,Ty.has_iff,carry]
  unfold Slot.limit Below
  cases s.wire.limit <;> cases s.ty.bound <;> simp <;> omega

theorem dominates_le {f : Frame} {y : Expr} {v : Nat} (ev : f.eval c y = some v) : ∀ (x : Expr) (n : Nat),
    x.dominates y = true → f.eval c x = some n → v ≤ n
  | x, n, h, ex => by
    unfold Expr.dominates at h
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · rw [beq_iff_eq.mp h,ev] at ex; cases ex; exact Nat.le_refl _
    · split at h
      · next x y' _ =>
        simp only [Frame.eval,Expr.eval] at ex
        cases ea : x.eval f.state c f.env with
        | none => simp [ea] at ex
        | some i => cases eb : y'.eval f.state c f.env with
          | none => simp [ea,eb] at ex
          | some j =>
            simp [ea,eb,Op.apply] at ex
            rcases Bool.or_eq_true _ _ ▸ h with h | h
            · have := dominates_le ev x i h ea; omega
            · have := dominates_le ev y' j h eb; omega
      · cases h

theorem Expr.exceeds_of {f : Frame} {k : List (Option Nat)} (real : c.Real) (low : Low cap f.state)
    (known : Bounded k f.env) {e : Expr} {v n : Nat} (ev : f.eval c e = some v) (big : n ≤ v) :
    e.exceeds cap k n = true := by
  unfold Expr.exceeds
  cases u : e.upper cap k with
  | none => rfl
  | some b => have := upper_sound real low known e v ev b u; simp; omega

theorem Fits.exceeds {w : Site} {h : Here} {f : Frame} (fit : Fits c w h f) (real : c.Real) (low : Low cap f.state)
    {e : Expr} {v n : Nat} (ev : f.eval c e = some v) (big : n ≤ v) : w.exceeds cap e n = true := by
  rw [Site.exceeds,Expr.exceeds_of real low fit.known ev big,Bool.true_and,Bool.not_eq_true']
  refine Bool.eq_false_iff.mpr fun bad => ?_
  obtain ⟨q,hq,hit⟩ := List.any_eq_true.mp bad
  have true_ := fit.facts q hq
  split at hit
  all_goals first | cases hit | skip
  all_goals
    next x m =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
    obtain ⟨n',hn,z⟩ := true_
    simp only [Frame.eval,Expr.eval] at hn
    cases ex : x.eval f.state c f.env with
    | none => simp [ex] at hn
    | some a =>
      have := dominates_le ev x a hit.2 ex
      simp [ex,Op.apply] at hn
      split at hn <;> simp_all <;> omega

/-- `accepts` without the comparison of lengths. -/
def allFit (ss : List Slot) (vs : List Nat) : Bool := (ss.zip vs).all fun (s,n) => s.accepts n

theorem refused {f : Frame} : ∀ {ss : List Slot} {es : List Expr} {vs : List Nat}, f.evalAll c es = some vs →
    ss.length = es.length → allFit ss vs = false →
    ∃ s e v n, (s,e) ∈ ss.zip es ∧ f.eval c e = some v ∧ s.limit = some n ∧ n ≤ v
  | [], [], vs, ev, _, h => by
    simp [Frame.evalAll,evalAll] at ev; subst ev; simp [allFit] at h
  | s :: ss, e :: es, vs, ev, len, h => by
    simp only [Frame.evalAll,evalAll] at ev
    cases e1 : e.eval f.state c f.env with
    | none => simp [e1] at ev
    | some v => cases e2 : evalAll f.state c f.env es with
      | none => simp [e1,e2] at ev
      | some us =>
        simp [e1,e2] at ev; subst ev
        cases ok : s.accepts v with
        | false =>
          have : ¬ Below s.limit v := fun b => by simp [(s.accepts_iff v).mpr b] at ok
          simp only [Below,Classical.not_forall] at this
          obtain ⟨n,hn,big⟩ := this
          exact ⟨s,e,v,n,List.mem_cons_self,e1,hn,by omega⟩
        | true =>
          obtain ⟨s',e',v',n,mem,r⟩ := refused (ss := ss) (es := es) (vs := us) e2 (by simpa using len)
            (by simpa [allFit,ok] using h)
          exact ⟨s',e',v',n,List.mem_cons_of_mem _ mem,r⟩

theorem evalAll_length {f : Frame} : ∀ {es : List Expr} {vs : List Nat}, f.evalAll c es = some vs →
    vs.length = es.length
  | [], vs, h => by simp [Frame.evalAll,evalAll] at h; simp [← h]
  | e :: es, vs, h => by
    simp only [Frame.evalAll,evalAll] at h
    cases e1 : e.eval f.state c f.env with
    | none => simp [e1] at h
    | some v => cases e2 : evalAll f.state c f.env es with
      | none => simp [e1,e2] at h
      | some us => simp [e1,e2] at h; subst h; simp [evalAll_length (f := f) (es := es) e2]

theorem Fits.slots {w : Site} {h : Here} {f : Frame} (fit : Fits c w h f) (real : c.Real)
    (low : Low cap f.state) {use : String} {slots : List Slot} {es : List Expr} {vs : List Nat}
    (ev : f.evalAll c es = some vs) (len : (flat slots).length = es.length) (bad : accepts slots vs = false)
    (rows : w.fits cap use slots es ⊆ R) : Explained p G first c m input R (.fail .empty [h.point f]) := by
  have : allFit (flat slots) vs = false := by
    rw [accepts,evalAll_length ev,len] at bad
    simpa [allFit] using bad
  obtain ⟨s,e,v,n,mem,e1,lim,big⟩ := refused ev len this
  refine fit.single (data := .empty) (cause := .large use s.wire.abi n e) (rows ?_) none ⟨rfl,v,e1,big⟩
  exact List.mem_flatMap.mpr ⟨(s,e),mem,by simp [Site.large,lim,fit.exceeds real low e1 big]⟩

theorem Fits.ether {w : Site} {h : Here} {f : Frame} (fit : Fits c w h f) (real : c.Real)
    (low : Low cap f.state) {use abi : String} {e : Expr} {v : Nat} (ev : f.eval c e = some v)
    (big : 2^256 ≤ v) (rows : w.large cap use abi (some (2^256)) e ⊆ R) :
    Explained p G first c m input R (.fail .empty [h.point f]) :=
  fit.single (data := .empty) (cause := .large use abi (2^256) e)
    (rows (by simp only [Site.large,fit.exceeds real low ev big]; simp)) none ⟨rfl,v,ev,big⟩

/- ### Changes that cannot be committed -/

theorem mem_deltas {us : List Update} {t : String} {ks : List Nat} {d : Delta} :
    d ∈ deltas us t ks ↔ ∃ u ∈ us, u.table = t ∧ u.keys = ks ∧ u.delta = d := by
  simp [deltas,and_assoc]

theorem debits_pos : ∀ {ds : List Delta}, 0 < debits ds → ∃ n, Delta.sub n ∈ ds
  | [], h => by simp [debits] at h
  | d :: ds, h => by
    cases d with
    | sub n => exact ⟨n,List.mem_cons_self⟩
    | _ =>
      obtain ⟨n,hn⟩ := debits_pos (ds := ds) (by simpa [debits] using h)
      exact ⟨n,List.mem_cons_of_mem _ hn⟩

theorem credits_pos : ∀ {ds : List Delta}, 0 < credits ds → ∃ n, Delta.add n ∈ ds
  | [], h => by simp [credits] at h
  | d :: ds, h => by
    cases d with
    | add n => exact ⟨n,List.mem_cons_self⟩
    | _ =>
      obtain ⟨n,hn⟩ := credits_pos (ds := ds) (by simpa [credits] using h)
      exact ⟨n,List.mem_cons_of_mem _ hn⟩

/-- An update whose value leaves the type is an assignment of a large value or a credit. -/
theorem outgrown {ds : List Delta} {ty : Ty} {start : Nat} (before : ty.has start = true)
    (after : ty.has (result ds start) = false) :
    (∃ n, Delta.set n ∈ ds ∧ result ds start = n) ∨ ∃ n, Delta.add n ∈ ds := by
  unfold result at after ⊢
  cases a : assigned ds with
  | cons v vs =>
    refine .inl ⟨v,?_,rfl⟩
    have : v ∈ assigned ds := by simp [a]
    obtain ⟨d,hd,e⟩ := List.mem_filterMap.mp this
    cases d <;> simp at e
    exact e ▸ hd
  | nil =>
    simp only [a] at after
    refine .inr (credits_pos ?_)
    refine Nat.pos_of_ne_zero fun z => ?_
    have : ¬ Below ty.bound (start - debits ds + credits ds) := fun b => by
      simp [(Ty.has_iff _ _).mpr b] at after
    exact this fun n hn => by have := (Ty.has_iff _ _).mp before n hn; omega

/-- What `Site.placed` computes. -/
theorem Fits.placed {w : Site} {h : Here} {f : Frame} (fit : Fits c w h f) (real : c.Real) (low : Low cap f.state)
    {keys : List Expr} {u : Update} (ev : f.evalAll c keys = some u.keys) (ok : w.placed p cap u.table keys = true) : Placed p u := by
  intro i hi tys _ rule
  have := List.all_eq_true.mp ok i hi
  simp only [rule,Rule.whole?_whole,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at this
  obtain ⟨len,each⟩ := this
  revert ev len each
  generalize u.keys = vs
  clear rule ok
  induction tys generalizing keys vs with
  | nil => intro ev len _; cases keys <;> simp_all [Frame.evalAll,evalAll,keysFit]
  | cons ty tys ih =>
    intro ev len each
    cases keys with
    | nil => cases len
    | cons e keys =>
      simp only [Frame.evalAll,evalAll,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ev
      obtain ⟨v,hv,vs',hvs,rfl⟩ := ev
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at each
      refine ⟨(Ty.has_iff _ _).mpr fun n hn => Nat.lt_of_not_le fun big => ?_,ih vs' hvs (Nat.succ.inj len) each.2⟩
      have := each.1
      rw [hn,Option.all_some,fit.exceeds real low hv big] at this
      cases this

theorem commit_fail {s : State} {us : List Update} (typed : Typed p.tables s)
    (h : commit p first s us = .fail) :
    (∃ u ∈ us, ∃ n, u.delta = .sub n ∧ s u.table u.keys < debits (deltas us u.table u.keys)) ∨
    (∃ u ∈ us, (∃ k, u.delta = .solve k) ∧ (¬ ∃ t, Solution p first us s t) ∧
      ∀ u ∈ us, clash (deltas us u.table u.keys) = false ∧ funded (deltas us u.table u.keys) (s u.table u.keys) = true) ∨
    (∃ u ∈ us, ∃ row ∈ p.tables, row.name = u.table ∧
      row.value.has (s.update us u.table u.keys) = false ∧
      ((∃ n, u.delta = .set n ∧ s.update us u.table u.keys = n) ∨ ∃ n, u.delta = .add n)) := by
  unfold commit at h
  split at h
  · cases h
  split at h
  · cases h
  next calm =>
  split at h
  · next bad =>
    simp only [Bool.not_eq_true,List.all_eq_false] at bad
    obtain ⟨u,_,low⟩ := bad
    have low := Nat.not_le.mp (of_decide_eq_false low)
    obtain ⟨n,hn⟩ := debits_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) low)
    obtain ⟨v,hv,t,k,d⟩ := mem_deltas.mp hn
    exact .inl ⟨v,hv,n,d,by rw [t,k]; exact low⟩
  next paid =>
  split at h
  · next some_ =>
    obtain ⟨u,_,sol⟩ := List.any_eq_true.mp some_
    obtain ⟨d,hd,e⟩ := List.any_eq_true.mp sol
    obtain ⟨v,hv,_,_,dv⟩ := mem_deltas.mp hd
    split at h
    · cases h
    · split at h
      · cases h
      · next none_ =>
        refine .inr (.inl ⟨v,hv,?_,none_,fun u hu => ⟨by simpa using fun e => calm (List.any_eq_true.mpr ⟨u,hu,e⟩),
          List.all_eq_true.mp (Classical.not_not.mp paid) u hu⟩⟩)
        cases d <;> simp at e
        exact ⟨_,dv⟩
  · dsimp only at h
    split at h
    · next bad =>
      simp only [Typed,Classical.not_forall] at bad
      obtain ⟨row,hrow,ks,out⟩ := bad
      have out : row.value.has (result (deltas us row.name ks) (s row.name ks)) = false :=
        Bool.eq_false_iff.mpr out
      refine .inr (.inr ?_)
      rcases outgrown (typed row hrow ks) out with ⟨n,hn,e⟩ | ⟨n,hn⟩
      · obtain ⟨v,hv,t,k,d⟩ := mem_deltas.mp hn
        exact ⟨v,hv,row,hrow,t.symm,by rw [t,k]; exact out,.inl ⟨n,d,by rw [t,k]; exact e⟩⟩
      · obtain ⟨v,hv,t,k,d⟩ := mem_deltas.mp hn
        exact ⟨v,hv,row,hrow,t.symm,by rw [t,k]; exact out,.inr ⟨n,d⟩⟩
    · split at h <;> cases h

/-- Where an update was written, and that its rows are in the list. -/
def Origin (p : Spec) (l : Limits) (c : Ctx) (R : List Revert) (s : State) (u : Update) (pt : Point) : Prop :=
  ∃ w keys change, Fits c w ⟨pt.line,pt.path⟩ pt.frame ∧ pt.frame.state = s ∧
    pt.frame.evalAll c keys = some u.keys ∧ change.eval pt.frame c = some u.delta ∧
    w.update p l u.table keys change ⊆ R

structure Held (p : Spec) (G : State → Prop) (K : Update → Prop) (l : Limits) (c : Ctx) (R : List Revert) (t : Track) : Prop where
  good : G t.state
  kinds : ∀ u ∈ t.updates, K u
  origin : ∀ u ∈ t.updates, ∃ pt ∈ t.writes, Origin p l c R t.state u pt

theorem Held.blame (fine : Fine p first l G K) {t : Track} (held : Held p G K l c R t) (real : c.Real)
    (h : commit p first t.state t.updates = .fail) : Explained p G first c m input R (.fail .empty t.blame) := by
  suffices ∃ u ∈ t.updates, ∀ pt, Origin p l c R t.state u pt →
      ∃ r ∈ R, r.Holds p first c m input {pt with updates := t.updates} .empty by
    obtain ⟨u,hu,k⟩ := this
    obtain ⟨pt,hpt,o⟩ := held.origin u hu
    obtain ⟨r,hr,holds⟩ := k pt o
    exact explained_fail ⟨r,hr,_,List.mem_map.mpr ⟨pt,hpt,rfl⟩,holds⟩
  rcases commit_fail (fine.typed held.good) h with ⟨u,hu,n,d,low⟩ | ⟨u,hu,⟨k,d⟩,none_,calm⟩ | ⟨u,hu,row,hrow,name,out,how⟩
  · refine ⟨u,hu,fun pt ⟨w,keys,change,fit,st,ks,dv,rows⟩ => ?_⟩
    cases change with
    | sub e =>
      refine fit.row (cause := .uncovered u.table keys e) (data := .empty) (rows (by simp [Site.update]))
        {pt with updates := t.updates} rfl rfl rfl ⟨u.keys,ks,?_⟩
      rw [st]; exact low
    | set e | add e => simp [Change.eval,d] at dv
    | solve k => simp [Change.eval,d] at dv
  · refine ⟨u,hu,fun pt ⟨w,keys,change,fit,st,ks,dv,rows⟩ => ?_⟩
    cases change with
    | solve k' =>
      have open_ : (l.solves && w.placed p l.caps u.table keys) = false := Bool.eq_false_iff.mpr fun yes =>
        have ⟨yes,placed⟩ := (Bool.and_eq_true _ _).mp yes
        none_ (fine.solves yes held.good held.kinds ⟨u,hu,⟨k,d⟩,fit.placed real (st ▸ fine.low held.good) ks placed⟩ calm)
      refine fit.row (cause := .unbalanced u.table keys k') (data := .empty) (rows (by simp [Site.update,open_]))
        {pt with updates := t.updates} rfl rfl rfl ?_
      show (∀ u ∈ t.updates, debits (deltas t.updates u.table u.keys) ≤ pt.frame.state u.table u.keys) ∧
        ¬ ∃ s', Solution p first t.updates pt.frame.state s'
      rw [st]; exact ⟨fun u hu => of_decide_eq_true (calm u hu).2,none_⟩
    | set e | add e | sub e => simp [Change.eval,d] at dv
  · refine ⟨u,hu,fun pt ⟨w,keys,change,fit,st,ks,dv,rows⟩ => ?_⟩
    have typ : row.value ∈ (p.tables.filter (·.name == u.table)).map (·.value) :=
      List.mem_map.mpr ⟨row,List.mem_filter.mpr ⟨hrow,by simp [name]⟩,rfl⟩
    have finite : ∃ b, row.value.bound = some b ∧ b ≤ t.state.update t.updates u.table u.keys := by
      have : ¬ Below row.value.bound (t.state.update t.updates u.table u.keys) := fun b => by
        simp [(Ty.has_iff _ _).mpr b] at out
      simp only [Below,Classical.not_forall] at this
      obtain ⟨b,hb,big⟩ := this
      exact ⟨b,hb,by omega⟩
    obtain ⟨b,hb,big⟩ := finite
    have holds : (Cause.outside u.table keys row.value).Holds p first c m input {pt with updates := t.updates} :=
      ⟨u.keys,ks,by rw [st]; exact out⟩
    refine fit.row (cause := .outside u.table keys row.value) (data := .empty) (rows ?_)
      {pt with updates := t.updates} rfl rfl rfl holds
    rcases how with ⟨n,d,e⟩ | ⟨n,d⟩
    · cases change with
      | set x =>
        have ev : pt.frame.eval c x = some n := by simpa [Change.eval,d] using dv
        have := fit.exceeds real (st ▸ fine.low held.good) ev (e ▸ big)
        exact List.mem_flatMap.mpr ⟨_,typ,by simp [hb,this]⟩
      | add x | sub x => simp [Change.eval,d] at dv
      | solve k => simp [Change.eval,d] at dv
    · cases change with
      | add x => exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨typ,by simp [hb]⟩,rfl⟩
      | set x | sub x => simp [Change.eval,d] at dv
      | solve k => simp [Change.eval,d] at dv

/- ### Moving on -/

mutual
/-- More variables do not change a value. -/
theorem eval_more (s : State) (c : Ctx) (env vs : List Nat) : ∀ (e : Expr) (v : Nat),
    e.eval s c env = some v → e.eval s c (env ++ vs) = some v
  | .lit _, _, h | .ctx _, _, h => by simpa [Expr.eval] using h
  | .var i, v, h => by
    rw [Expr.eval] at h ⊢
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.getElem?_append_left lt,h]
  | .read t keys, v, h => by
    simp only [Expr.eval] at h ⊢
    cases e : evalAll s c env keys with
    | none => simp [e] at h
    | some ks => rw [evalAll_more s c env vs keys ks e]; simpa [e] using h
  | .op o x y, v, h => by
    simp only [Expr.eval] at h ⊢
    cases ex : x.eval s c env with
    | none => simp [ex] at h
    | some a => cases ey : y.eval s c env with
      | none => simp [ex,ey] at h
      | some b =>
        rw [eval_more s c env vs x a ex,eval_more s c env vs y b ey]
        simpa [ex,ey] using h
  | .ite t x y, v, h => by
    simp only [Expr.eval] at h ⊢
    cases et : t.eval s c env with
    | none => simp [et] at h
    | some a =>
      rw [eval_more s c env vs t a et]
      by_cases z : a = 0
      · simp only [et,z] at h ⊢; exact eval_more s c env vs y v (by simpa using h)
      · simp only [et] at h ⊢
        have := eval_more s c env vs x v (by simpa [z] using h)
        simpa [z] using this
theorem evalAll_more (s : State) (c : Ctx) (env vs : List Nat) : ∀ (es : List Expr) (ks : List Nat),
    evalAll s c env es = some ks → evalAll s c (env ++ vs) es = some ks
  | [], _, h => by simpa [evalAll] using h
  | e :: es, ks, h => by
    simp only [evalAll] at h ⊢
    cases e1 : e.eval s c env with
    | none => simp [e1] at h
    | some a => cases e2 : evalAll s c env es with
      | none => simp [e1,e2] at h
      | some bs =>
        rw [eval_more s c env vs e a e1,evalAll_more s c env vs es bs e2]
        simpa [e1,e2] using h
end

theorem FactsTrue.more {f g : Frame} {facts : List (Expr × Bool)} (h : FactsTrue f c facts)
    (state : g.state = f.state) {vs : List Nat} (env : g.env = f.env ++ vs) : FactsTrue g c facts := by
  intro q hq
  obtain ⟨v,ev,iff⟩ := h q hq
  exact ⟨v,by simp only [Frame.eval,state,env]; exact eval_more _ _ _ _ _ _ ev,iff⟩

theorem Bounded.append {k l : List (Option Nat)} {env vs : List Nat} (a : Bounded k env) (b : Bounded l vs) :
    Bounded (k ++ l) (env ++ vs) := by
  refine ⟨by simp [a.1,b.1],fun i x v hx hv => ?_⟩
  by_cases lt : i < k.length
  · rw [List.getElem?_append_left lt] at hx
    rw [List.getElem?_append_left (a.1 ▸ lt)] at hv
    exact a.2 i x v hx hv
  · rw [List.getElem?_append_right (by omega)] at hx
    rw [List.getElem?_append_right (by have := a.1; omega),← a.1] at hv
    exact b.2 _ x v hx hv

theorem Bounded.one {b : Option Nat} {v : Nat} (h : Below b v) : Bounded [b] [v] := by
  refine ⟨rfl,fun i x w hx hw => ?_⟩
  cases i with
  | zero => simp at hx hw; exact hx ▸ hw ▸ h
  | succ i => simp at hx

theorem Below.none {v : Nat} : Below none v := by intro n h; cases h

theorem accepts_bounded {slots : List Slot} {vs : List Nat} (h : accepts slots vs = true) :
    Bounded (answers slots) vs := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  refine ⟨by simp [answers,h.1],fun i b v hb hv => ?_⟩
  simp only [answers,List.getElem?_map,Option.map_eq_some_iff] at hb
  obtain ⟨s,hs,rfl⟩ := hb
  refine (s.accepts_iff v).mp (h.2 (s,v) (List.mem_of_getElem? (i := i) ?_))
  simp [List.getElem?_zip_eq_some,hs,hv]

theorem all_upper {f : Frame} {k : List (Option Nat)} (real : c.Real) (low : Low cap f.state)
    (known : Bounded k f.env) {es : List Expr} {vs : List Nat} (h : f.evalAll c es = some vs) :
    Bounded (es.map (·.upper cap k)) vs := uppers_map (cap := cap) k es ▸ uppers_sound real low known es vs h

theorem Site.tops_bind (w : Site) (names : List String) (other : Nat → String) (bs : List (Option Nat)) :
    (w.bind names other bs).tops = w.tops ++ bs := by
  simp only [Site.bind,Site.tops,List.map_append,List.map_map]
  congr 1
  exact List.zipIdx_map_fst 0 bs

theorem evalAll_none {f : Frame} : ∀ {es : List Expr}, (∃ e ∈ es, f.eval c e = none) → f.evalAll c es = none
  | [], h => by simp at h
  | e :: es, ⟨x,mem,hx⟩ => by
    simp only [Frame.evalAll,evalAll]
    rcases List.mem_cons.mp mem with rfl | mem
    · simp only [Frame.eval] at hx; simp [hx]
    · have := evalAll_none (f := f) (es := es) ⟨x,mem,hx⟩
      simp only [Frame.evalAll] at this
      cases e.eval f.state c f.env <;> simp [this]

theorem scopedAll_iff {n : Nat} : ∀ {es : List Expr}, scopedAll n es = true ↔ ∀ e ∈ es, e.scoped n = true
  | [] => by simp [scopedAll]
  | e :: es => by simp [scopedAll,scopedAll_iff (es := es)]

theorem evalAll_none' {f : Frame} : ∀ {es : List Expr}, f.evalAll c es = none → ∃ e ∈ es, f.eval c e = none
  | [], h => by simp [Frame.evalAll,evalAll] at h
  | e :: es, h => by
    cases e1 : f.eval c e with
    | none => exact ⟨e,List.mem_cons_self,e1⟩
    | some v =>
      have : f.evalAll c es = none := by
        cases e2 : f.evalAll c es with
        | none => rfl
        | some us => simp only [Frame.eval,Frame.evalAll,evalAll] at h e1 e2; simp [e1,e2] at h
      obtain ⟨x,mem,hx⟩ := evalAll_none' (es := es) this
      exact ⟨x,List.mem_cons_of_mem _ mem,hx⟩

theorem after_tops (st : Step) (names : List String) (w : Site) :
    (st.after l.caps names w).tops = w.tops ++ st.tops l.caps w.tops := Site.tops_bind _ _ _ _

theorem tops_length (st : Step) (k : List (Option Nat)) : (st.tops cap k).length = st.width := by
  cases st <;> simp [Step.tops,Step.width,answers]

/- ### Statements -/

theorem step_explained (fine : Fine p first l G K) (real : c.Real) (st : Step) (mild : Allows K st.writes) {names : List String} {w : Site}
    {h : Here} {t : Track} {next : Track → Trace} (held : Held p G K l c R t) (fit : Fits c w h t.toFrame)
    (formed : st.formed p t.env.length = true) (rows : st.reverts p l names w ⊆ R)
    (go : ∀ g : Track, Held p G K l c R g → Fits c (st.after l.caps names w) h g.toFrame →
      (st.opens = false → g.state = t.state) → g.env.length = t.env.length + st.width →
      Explained p G first c m input R (next g)) :
    Explained p G first c m input R (st.trace p first c h t next) := by
  -- Usually the state stays and only new variables appear.
  have on : ∀ (g : Track) (vs : List Nat), Held p G K l c R g → g.state = t.state → g.env = t.env ++ vs →
      Bounded (st.tops l.caps w.tops) vs →
      (FactsTrue g.toFrame c w.facts → FactsTrue g.toFrame c (st.after l.caps names w).facts) →
      Explained p G first c m input R (next g) := fun g vs hg hs he hb hf =>
    go g hg ⟨fit.line,fit.path,fit.taken,by rw [after_tops,he]; exact fit.known.append hb,hf (fit.facts.more hs he)⟩
      (fun _ => hs) (by rw [he,List.length_append,← hb.1,tops_length])
  cases st with
  | bind e =>
    simp only [Step.formed] at formed
    unfold Step.trace
    dsimp only
    cases ev : t.toFrame.eval c e with
    | none =>
      exact fit.values (es := [e]) (by simpa [scopedAll] using formed)
        (evalAll_none ⟨e,by simp,ev⟩) rows
    | some v =>
      exact on _ [v] ⟨held.good,held.kinds,held.origin⟩ rfl rfl
        (.one (upper_sound real (fine.low held.good) fit.known e v ev)) id
  | choose k test =>
    unfold Step.trace
    dsimp only
    split
    · next e =>
      exact on _ [e.choose] ⟨held.good,held.kinds,held.origin⟩ rfl rfl (.one .none) id
    · next none_ =>
      split
      · exact explained_stuck
      · refine explained_fail ⟨_,rows List.mem_cons_self,_,List.mem_singleton.mpr rfl,?_⟩
        exact ⟨fit.line,rfl,⟨[],by simp [Site.row,Site.bind,Here.point,fit.path],fit.taken,by simp [AllTrue]⟩,⟨rfl,fit.known.1.symm,none_⟩⟩
  | require test why =>
    simp only [Step.formed] at formed
    simp only [Step.reverts,List.append_subset] at rows
    unfold Step.trace
    dsimp only
    cases ev : t.toFrame.eval c test with
    | none =>
      exact fit.values (es := [test]) (by simpa [scopedAll] using formed)
        (evalAll_none ⟨test,by simp,ev⟩) rows.1
    | some v => cases v with
      | zero =>
        obtain ⟨r,hr,k⟩ := fit.row (data := why) (rows.2 List.mem_cons_self) (h.point t.toFrame) rfl rfl rfl
          (p := p) (first := first) (m := m) (cause := .require test) ⟨0,ev,by simp⟩
        exact explained_fail ⟨r,hr,_,List.mem_singleton.mpr rfl,k⟩
      | succ v =>
        refine on _ [] held rfl (by simp) .nil fun known q hq => ?_
        rcases List.mem_append.mp hq with hq | hq
        · exact known q hq
        · exact truth_facts _ _ _ _ ⟨v+1,ev,by simp⟩ q hq
  | write table keys change =>
    simp only [Step.formed,Bool.and_eq_true] at formed
    simp only [Step.reverts,List.append_subset] at rows
    have sc : scopedAll t.env.length (keys ++ change.exprs) = true := by
      rw [scopedAll_iff]
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact scopedAll_iff.mp formed.1 e he
      · cases change <;> simp [Change.exprs] at he <;> subst he <;> exact formed.2
    unfold Step.trace
    dsimp only
    cases ek : t.toFrame.evalAll c keys with
    | none =>
      obtain ⟨e,he,hn⟩ := evalAll_none' ek
      exact fit.values sc (evalAll_none ⟨e,List.mem_append_left _ he,hn⟩) rows.1
    | some ks => cases ed : change.eval t.toFrame c with
      | none =>
        refine fit.values sc (evalAll_none ?_) rows.1
        cases change with
        | set e | add e | sub e =>
          exact ⟨e,by simp [Change.exprs],by simpa [Change.eval] using ed⟩
        | solve k => simp [Change.eval] at ed
      | some d =>
        refine on _ [] ⟨held.good,?_,?_⟩ rfl (by simp) .nil id
        · intro u hu
          rcases List.mem_append.mp hu with hu | hu
          · exact held.kinds u hu
          · cases List.mem_singleton.mp hu
            exact mild _ (List.mem_singleton.mpr rfl) ks d (Change.eval_kind ed)
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · obtain ⟨pt,hpt,o⟩ := held.origin u hu
          exact ⟨pt,List.mem_append_left _ hpt,o⟩
        · simp only [List.mem_singleton] at hu
          subst hu
          exact ⟨_,List.mem_append_right _ (List.mem_singleton.mpr rfl),w,keys,change,fit,rfl,ek,ed,rows.2⟩
  | emit event es =>
    simp only [Step.formed,Bool.and_eq_true] at formed
    simp only [Step.reverts,List.append_subset] at rows
    unfold Step.trace
    dsimp only
    cases ev : t.toFrame.evalAll c es with
    | none => exact fit.values formed.1 ev rows.1
    | some vs => cases ed : p.events.find? (·.name == event) with
      | none => simp [ed] at formed
      | some d =>
        dsimp only
        have len : (flat (d.inputs.map Prod.fst)).length = es.length := by simpa [ed] using formed.2
        split
        · exact on _ [] ⟨held.good,held.kinds,held.origin⟩ rfl (by simp) .nil id
        · next bad =>
          have slots : Event.slots p event = d.inputs.map Prod.fst := by simp [Event.slots,ed]
          exact fit.slots real (fine.low held.good) ev len (by simpa using bad) (slots ▸ rows.2)
  | call target sig es value trust during why =>
    simp only [Step.formed,Bool.and_eq_true,beq_iff_eq] at formed
    simp only [Step.reverts,List.append_subset] at rows
    obtain ⟨⟨⟨sct,sce⟩,scv⟩,len⟩ := formed
    obtain ⟨⟨⟨rv,rf⟩,rl⟩,rc⟩ := rows
    have sc : scopedAll t.env.length (target :: es ++ [value]) = true := by
      rw [scopedAll_iff]
      intro e he
      simp only [List.cons_append,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at he
      rcases he with rfl | he | rfl
      · exact sct
      · exact scopedAll_iff.mp sce e he
      · exact scv
    have undef : (∃ e ∈ target :: es ++ [value], t.toFrame.eval c e = none) →
        Explained p G first c m input R (.fail .empty [h.point t.toFrame]) := fun e => fit.values sc (evalAll_none e) rv
    unfold Step.trace
    dsimp only
    cases et : t.toFrame.eval c target with
    | none => exact undef ⟨target,by simp,et⟩
    | some a => cases ee : t.toFrame.evalAll c es with
      | none =>
        obtain ⟨e,he,hn⟩ := evalAll_none' ee
        exact undef ⟨e,by simp [he],hn⟩
      | some vs => cases ev : t.toFrame.eval c value with
        | none => exact undef ⟨value,by simp,ev⟩
        | some v =>
          dsimp only
          split
          · next bad =>
            by_cases big : 2^256 ≤ v
            · exact fit.ether real (fine.low held.good) ev big rl
            · refine fit.slots real (fine.low held.good) ee len ?_ rf
              refine Bool.eq_false_iff.mpr fun ok => bad ⟨ok,by omega⟩
          · have failed : ∀ r : Reply, (∀ us, r = .returned us → accepts sig.outputs us = false) →
                Explained p G first c m input R (.fail (why.eval p t.toFrame c r.said) [{h.point t.toFrame with reply := some r}]) :=
              fun r bad => fit.single (cause := .call sig target) (rc List.mem_cons_self) _ ⟨r,rfl,bad⟩
            split
            · next empty =>
              refine explained_call fun _ r _ => ?_
              cases r with
              | failed said => exact failed (.failed said) nofun
              | returned rs =>
                dsimp only
                split
                · next ok =>
                  refine on _ rs ⟨held.good,held.kinds,held.origin⟩ rfl rfl (accepts_bounded ok) fun known => ?_
                  simpa [Step.after,Step.opens,empty,Site.bind] using known
                · next bad => exact failed (.returned rs) fun us e => by cases e; simpa using bad
            · next open_ =>
              cases committed : commit p first t.state t.updates with
              | ok u =>
                refine explained_call fun s r good => ?_
                have good := good nofun
                cases r with
                | failed said => exact failed (.failed said) nofun
                | returned rs =>
                  dsimp only
                  split
                  · next ok =>
                    have opens : (Step.call target sig es value trust during why).opens = true := by
                      cases during <;> simp [Step.opens] at open_ ⊢
                    have bounds := accepts_bounded ok
                    refine go _ ⟨good,by simp [Track.bind],by simp [Track.bind]⟩ ⟨fit.line,fit.path,fit.taken,?_,?_⟩
                      (fun e => by simp [opens] at e) ?_
                    · rw [after_tops]; exact fit.known.append bounds
                    · simp only [Step.after,opens,Site.bind,ite_true]; intro q hq; cases hq
                    · have := bounds.1; simp [answers] at this; simp [Track.bind,Step.width,this]
                  · next bad => exact failed (.returned rs) fun us e => by cases e; simpa using bad
              | fail => exact held.blame fine real committed
              | stuck => exact explained_stuck
  | send target value gas during why =>
    simp only [Step.formed,Bool.and_eq_true] at formed
    simp only [Step.reverts,List.append_subset] at rows
    obtain ⟨⟨rv,rl⟩,rs⟩ := rows
    have undef : (∃ e ∈ [target,value], t.toFrame.eval c e = none) →
        Explained p G first c m input R (.fail .empty [h.point t.toFrame]) := fun e =>
      fit.values (by simp [scopedAll,formed.1,formed.2]) (evalAll_none e) rv
    unfold Step.trace
    dsimp only
    cases et : t.toFrame.eval c target with
    | none => exact undef ⟨target,by simp,et⟩
    | some a => cases ev : t.toFrame.eval c value with
      | none => exact undef ⟨value,by simp,ev⟩
      | some v =>
        dsimp only
        split
        · next big => exact fit.ether real (fine.low held.good) ev big rl
        · have failed (said : List UInt8) : Explained p G first c m input R
              (.fail (why.eval p t.toFrame c said) [{h.point t.toFrame with reply := some (.failed said)}]) :=
            fit.single (cause := .send target gas) (rs List.mem_cons_self) _ ⟨said,rfl⟩
          split
          · next empty =>
            subst empty
            refine explained_call fun _ r _ => ?_
            cases r with
            | failed said => exact failed said
            | returned _ => exact on _ [] held rfl (by simp) .nil id
          · next open_ =>
            cases committed : commit p first t.state t.updates with
            | ok u =>
              refine explained_call fun s r good => ?_
              have good := good nofun
              cases r with
              | failed said => exact failed said
              | returned _ =>
                have opens : (Step.send target value gas during why).opens = true := by
                  cases during <;> simp [Step.opens] at open_ ⊢
                refine go _ ⟨good,by simp,by simp⟩ ⟨fit.line,fit.path,fit.taken,?_,?_⟩ (fun e => by simp [opens] at e) ?_
                · rw [after_tops]
                  show Bounded (w.tops ++ []) t.env
                  rw [List.append_nil]; exact fit.known
                · simp only [Step.after,opens,Site.bind,ite_true]; intro q hq; cases hq
                · simp [Step.width]
            | fail => exact held.blame fine real committed
            | stuck => exact explained_stuck
  | create name inputs es value why =>
    simp only [Step.formed,Bool.and_eq_true,beq_iff_eq] at formed
    simp only [Step.reverts,List.append_subset] at rows
    obtain ⟨⟨sce,scv⟩,len⟩ := formed
    obtain ⟨⟨⟨rv,rf⟩,rl⟩,rc⟩ := rows
    have undef : (∃ e ∈ es ++ [value], t.toFrame.eval c e = none) →
        Explained p G first c m input R (.fail .empty [h.point t.toFrame]) := fun e => by
      refine fit.values (scopedAll_iff.mpr fun e he => ?_) (evalAll_none e) rv
      simp only [List.mem_append,List.mem_singleton] at he
      rcases he with he | rfl
      · exact scopedAll_iff.mp sce e he
      · exact scv
    unfold Step.trace
    dsimp only
    cases ee : t.toFrame.evalAll c es with
    | none =>
      obtain ⟨e,he,hn⟩ := evalAll_none' ee
      exact undef ⟨e,by simp [he],hn⟩
    | some vs => cases ev : t.toFrame.eval c value with
      | none => exact undef ⟨value,by simp,ev⟩
      | some v =>
        dsimp only
        split
        · next bad =>
          by_cases big : 2^256 ≤ v
          · exact fit.ether real (fine.low held.good) ev big rl
          · refine fit.slots real (fine.low held.good) ee len ?_ rf
            exact Bool.eq_false_iff.mpr fun ok => bad ⟨ok,by omega⟩
        · have failed : ∀ r : Reply, (∀ a, r = .returned [a] → a = 0 ∨ 2^160 ≤ a) →
              Explained p G first c m input R (.fail (why.eval p t.toFrame c r.said) [{h.point t.toFrame with reply := some r}]) :=
            fun r bad => fit.single (cause := .create name) (rc List.mem_cons_self) _ ⟨r,rfl,bad⟩
          refine explained_call fun _ r _ => ?_
          split
          · next a =>
            split
            · next ok =>
              exact on _ [a] ⟨held.good,held.kinds,held.origin⟩ rfl rfl
                (.one fun n hn => Option.some.inj hn ▸ ok.2) id
            · next bad => exact failed _ fun x e => by cases e; omega
          · next other => exact failed _ fun x e => absurd e (other x)

/- ### Blocks -/

theorem join_length {n : Nat} : ∀ {a b : Option (List (Option Nat))}, (∀ x, a = some x → x.length = n) →
    (∀ x, b = some x → x.length = n) → ∀ x, join a b = some x → x.length = n
  | none, none, _, _, _, h => by cases h
  | none, some b, _, hb, x, h => hb x (by simpa [join] using h)
  | some a, none, ha, _, x, h => ha x (by simpa [join] using h)
  | some a, some b, ha, hb, x, h => by
    simp only [join,Option.some.injEq] at h
    subst h
    simp [ha a rfl,hb b rfl]

theorem bounds_length (b : Body) : ∀ {n r : Nat} {k ks : List (Option Nat)}, b.formed p n r = true →
    b.bounds cap k = some ks → ks.length = r := by
  induction b with
  | stop => intro n r k ks _ h; cases h
  | ret es =>
    intro n r k ks f h
    simp only [Body.formed,Bool.and_eq_true,beq_iff_eq] at f
    simp only [Body.bounds,Option.some.injEq] at h
    simp [← h,f.2]
  | step _ _ st rest ih =>
    intro n r k ks f h
    simp only [Body.formed,Bool.and_eq_true] at f
    exact ih f.2 h
  | branch _ _ yes no rest iy ino ir =>
    intro n r k ks f h
    simp only [Body.formed,Bool.and_eq_true] at f
    exact join_length (fun x => iy f.1.1.2) (join_length (fun x => ino f.1.2) (fun x => ir f.2)) ks h
  | inline _ _ _ args body rest _ ir =>
    intro n r k ks f h
    simp only [Body.formed,Bool.and_eq_true] at f
    exact ir f.2 h

/-- The bounds include these values. -/
def Within (o : Option (List (Option Nat))) (vs : List Nat) : Prop := ∃ ks, o = some ks ∧ Bounded ks vs

theorem Within.join {a b : Option (List (Option Nat))} {vs : List Nat}
    (la : ∀ x, a = some x → x.length = vs.length) (lb : ∀ x, b = some x → x.length = vs.length)
    (h : Within a vs ∨ Within b vs) : Within (Spec.join a b) vs := by
  cases a with
  | none =>
    rcases h with ⟨_,h,_⟩ | h
    · cases h
    · cases b <;> simpa [Spec.join] using h
  | some xs => cases b with
    | none =>
      rcases h with h | ⟨_,h,_⟩
      · simpa [Spec.join] using h
      · cases h
    | some ys =>
      refine ⟨_,rfl,by simp [la xs rfl,lb ys rfl],fun i x v hx hv n hn => ?_⟩
      simp only [List.getElem?_zipWith] at hx
      cases ex : xs[i]? with
      | none => simp [ex] at hx
      | some a => cases ey : ys[i]? with
        | none => simp [ex,ey] at hx
        | some b =>
          simp only [ex,ey,Option.some.injEq] at hx
          subst hx
          cases a with
          | none => simp at hn
          | some a => cases b with
            | none => simp at hn
            | some b =>
              simp only [Option.some.injEq] at hn
              rcases h with ⟨_,h,k⟩ | ⟨_,h,k⟩ <;> cases h
              · have := k.2 i _ v ex hv a rfl; omega
              · have := k.2 i _ v ey hv b rfl; omega

theorem Fits.at {w : Site} {h : Here} {f : Frame} (fit : Fits c w h f) (line : Nat) :
    Fits c {w with line} {h with line} f := ⟨rfl,fit.path,fit.taken,fit.known,fit.facts⟩

theorem body_explained (fine : Fine p first l G K) (real : c.Real) (see : Known → Expr → String) (b : Body) (mild : Allows K b.writes) :
    ∀ {outputs : Option (List Slot)} {r : Nat} {w : Site} {h : Here} {t : Track}
      {back : Point → List Nat → Track → Trace} {next : Track → Trace},
    Held p G K l c R t → Fits c w h t.toFrame → b.formed p t.env.length r = true → b.reverts p l outputs see w ⊆ R →
    (∀ pt vs g, Held p G K l c R g → (b.opens = false → g.state = t.state) → Within (b.bounds l.caps w.tops) vs →
      vs.length = r →
      (∀ slots, outputs = some slots → (flat slots).length = r → accepts slots vs = false →
        Explained p G first c m input R (.fail .empty [pt])) → Explained p G first c m input R (back pt vs g)) →
    (b.falls = true → ∀ g, Held p G K l c R g → (b.opens = false → g.state = t.state) →
      Explained p G first c m input R (next g)) →
    Explained p G first c m input R (b.trace p first c h t back next) := by
  induction b with
  | stop => intro _ _ _ _ _ _ _ held _ _ _ _ hn; exact hn rfl _ held fun _ => rfl
  | ret es =>
    intro outputs r w h t back next held fit formed rows hb _
    simp only [Body.formed,Bool.and_eq_true,beq_iff_eq] at formed
    simp only [Body.reverts,List.append_subset] at rows
    unfold Body.trace
    cases ev : t.toFrame.evalAll c es with
    | none => exact fit.values formed.1 ev rows.1
    | some vs =>
      refine hb _ vs t held (fun _ => rfl) ⟨_,rfl,all_upper real (fine.low held.good) fit.known ev⟩
        (by rw [evalAll_length ev,formed.2]) fun slots e len bad => ?_
      subst e
      exact fit.slots real (fine.low held.good) ev (by rw [len,formed.2]) bad (by simpa using rows.2)
  | step line names st rest ih =>
    intro outputs r w h t back next held fit formed rows hb hn
    simp only [Body.formed,Bool.and_eq_true] at formed
    simp only [Body.reverts,List.append_subset] at rows
    refine step_explained fine real st mild.left held (fit.at line) formed.1 rows.1 fun g hg fg same len => ?_
    refine ih mild.right hg fg (len ▸ formed.2) rows.2 (fun pt vs g' hg' same' within => ?_) fun falls g' hg' same' => ?_
    · refine hb pt vs g' hg' (fun closed => ?_) (by rw [after_tops] at within; exact within)
      simp only [Body.opens,Bool.or_eq_false_iff] at closed
      rw [same' closed.2,same closed.1]
    · refine hn falls g' hg' fun closed => ?_
      simp only [Body.opens,Bool.or_eq_false_iff] at closed
      rw [same' closed.2,same closed.1]
  | branch line test yes no rest iy ino ir =>
    intro outputs r w h t back next held fit formed rows hb hn
    simp only [Body.formed,Bool.and_eq_true] at formed
    obtain ⟨⟨⟨sc,fy⟩,fno⟩,fr⟩ := formed
    simp only [Body.reverts,List.append_subset] at rows
    obtain ⟨⟨⟨rt,ry⟩,rno⟩,rr⟩ := rows
    have size : ∀ {vs : List Nat}, vs.length = r →
        (∀ x, yes.bounds l.caps w.tops = some x → x.length = vs.length) ∧
        (∀ x, no.bounds l.caps w.tops = some x → x.length = vs.length) ∧
        ∀ x, rest.bounds l.caps w.tops = some x → x.length = vs.length := fun e =>
      ⟨fun x hx => e ▸ bounds_length _ fy hx,fun x hx => e ▸ bounds_length _ fno hx,
        fun x hx => e ▸ bounds_length _ fr hx⟩
    -- What follows both sides.
    have after : (yes.falls || no.falls) = true → ∀ g, Held p G K l c R g →
        ((yes.opens || no.opens) = false → g.state = t.state) →
        Explained p G first c m input R (rest.trace p first c {h with line} {g with env := t.env} back next) := by
      intro falls g hg same
      refine ir mild.right (t := {g with env := t.env}) ⟨hg.good,hg.kinds,hg.origin⟩ ?_ fr rr
        (fun pt vs g' hg' same' within len => ?_) fun falls' g' hg' same' => ?_
      · refine ⟨rfl,fit.path,fit.taken,fit.known,?_⟩
        dsimp only
        split
        · intro q hq; cases hq
        · next closed => exact fit.facts.more (vs := []) (same (by simpa using closed)) (by simp)
      · refine hb pt vs g' hg' (fun closed => ?_) (.join (size len).1 (join_length (size len).2.1 (size len).2.2)
          (.inr (.join (size len).2.1 (size len).2.2 (.inr within)))) len
        simp only [Body.opens,Bool.or_eq_false_iff] at closed
        rw [same' closed.2]; exact same (by simp [closed.1])
      · refine hn (by simp only [Body.falls,Bool.and_eq_true]; exact ⟨falls,falls'⟩) g' hg' fun closed => ?_
        simp only [Body.opens,Bool.or_eq_false_iff] at closed
        rw [same' closed.2]; exact same (by simp [closed.1])
    have side : ∀ yes' v, t.toFrame.eval c test = some v → (v ≠ 0 ↔ yes' = true) →
        Fits c {w with line, path := w.path ++ [⟨w.known,test,yes'⟩], facts := w.facts ++ test.facts yes'}
          ⟨line,h.path ++ [⟨t.toFrame,test,yes'⟩]⟩ t.toFrame := by
      intro yes' v ev iff
      refine ⟨rfl,by simp [fit.path],?_,fit.known,?_⟩
      · intro b hb'
        rcases List.mem_append.mp hb' with hb' | hb'
        · exact fit.taken b hb'
        · rw [List.mem_singleton.mp hb']; exact ⟨v,ev,iff⟩
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact fit.facts q hq
        · exact truth_facts _ _ _ _ ⟨v,ev,iff⟩ q hq
    unfold Body.trace
    dsimp only
    cases ev : t.toFrame.eval c test with
    | none => exact (fit.at line).values (es := [test]) (by simpa [scopedAll] using sc) (evalAll_none ⟨test,by simp,ev⟩) rt
    | some v => cases v with
      | zero =>
        refine ino mild.left.right held (side false 0 ev (by simp)) fno rno (fun pt vs g hg same within len => ?_)
          fun falls g hg same => after (by simp [falls]) g hg fun closed => same (by simp at closed; exact closed.2)
        refine hb pt vs g hg (fun closed => same ?_) (.join (size len).1 (join_length (size len).2.1 (size len).2.2)
          (.inr (.join (size len).2.1 (size len).2.2 (.inl within)))) len
        simp only [Body.opens,Bool.or_eq_false_iff] at closed
        exact closed.1.2
      | succ v =>
        refine iy mild.left.left held (side true (v+1) ev (by simp)) fy ry (fun pt vs g hg same within len => ?_)
          fun falls g hg same => after (by simp [falls]) g hg fun closed => same (by simp at closed; exact closed.1)
        refine hb pt vs g hg (fun closed => same ?_) (.join (size len).1 (join_length (size len).2.1 (size len).2.2)
          (.inl within)) len
        simp only [Body.opens,Bool.or_eq_false_iff] at closed
        exact closed.1.1
  | inline line title names args body rest ib ir =>
    intro outputs r w h t back next held fit formed rows hb hn
    simp only [Body.formed,Bool.and_eq_true] at formed
    obtain ⟨⟨⟨sc,fb⟩,whole⟩,fr⟩ := formed
    simp only [Body.reverts,List.append_subset] at rows
    obtain ⟨⟨ra,rb⟩,rr⟩ := rows
    unfold Body.trace
    dsimp only
    cases ev : t.toFrame.evalAll c args with
    | none => exact (fit.at line).values sc ev ra
    | some us =>
      have inner : ({w with
          line
          known := args.map (fun e => (see w.known e,e.upper l.caps ({w with line} : Site).tops))
          facts := []} : Site).tops = args.map (·.upper l.caps w.tops) := by simp [Site.tops]
      have after : ∀ vs g, Held p G K l c R g → (body.opens = false → g.state = t.state) → vs.length = body.width →
          Bounded ((body.bounds l.caps (args.map (·.upper l.caps w.tops))).getD []) vs →
          Explained p G first c m input R (rest.trace p first c {h with line} {g with env := t.env ++ vs} back next) := by
        intro vs g hg same len bounded
        refine ir mild.right (t := {g with env := t.env ++ vs}) ⟨hg.good,hg.kinds,hg.origin⟩ ?_
          (by simpa [len] using fr) rr (fun pt vs' g' hg' same' within len' => ?_) fun falls' g' hg' same' => ?_
        · refine ⟨rfl,fit.path,fit.taken,by rw [Site.tops_bind,inner]; exact fit.known.append bounded,?_⟩
          simp only [Site.bind]
          split
          · intro q hq; cases hq
          · next closed => exact fit.facts.more (vs := vs) (same (by simpa using closed)) rfl
        · refine hb pt vs' g' hg' (fun closed => ?_) (by rw [Site.tops_bind,inner] at within; exact within) len'
          simp only [Body.opens,Bool.or_eq_false_iff] at closed
          rw [same' closed.2]; exact same closed.1
        · refine hn falls' g' hg' fun closed => ?_
          simp only [Body.opens,Bool.or_eq_false_iff] at closed
          rw [same' closed.2]; exact same closed.1
      refine ib mild.left (t := {t with env := us}) (r := body.width) ⟨held.good,held.kinds,held.origin⟩ ?_
        (by simpa [evalAll_length ev] using fb) rb (fun pt vs g hg same within len _ => ?_) fun falls g hg same => ?_
      · exact ⟨rfl,fit.path,fit.taken,by rw [inner]; exact all_upper real (fine.low held.good) fit.known ev,
          by intro q hq; cases hq⟩
      · obtain ⟨ks,e,bounded⟩ := within
        rw [inner] at e
        exact after vs g hg same len (by rw [e]; exact bounded)
      · have none_ : body.width = 0 := by simpa [falls] using whole
        refine after [] g hg same (by simp [none_]) ?_
        cases e : body.bounds l.caps (args.map (·.upper l.caps w.tops)) with
        | none => exact .nil
        | some ks =>
          have := bounds_length _ fb e
          rw [none_] at this
          rw [List.eq_nil_of_length_eq_zero this]; exact .nil

/- ### Methods -/

theorem method_explained (fine : Fine p first l G K) (real : c.Real) (m : Method)
    (mild : Allows K m.body.writes) {s : State} (good : G s)
    (formed : m.formed p = true) (args : List Nat) :
    Explained p G first c m args (m.rows p l) (m.trace p first s c args) := by
  simp only [Method.formed,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at formed
  replace formed := formed.1
  have head : ∀ cause : Cause, (⟨0,[],[],cause,.empty⟩ : Revert) ∈ m.rows p l →
      cause.Holds p first c m args ((Here.mk 0 []).point {state := s, env := args}) →
      Explained p G first c m args (m.rows p l) (.fail .empty [(Here.mk 0 []).point {state := s, env := args}]) := by
    intro cause mem holds
    exact explained_fail ⟨_,mem,_,List.mem_singleton.mpr rfl,rfl,rfl,⟨[],by simp [Here.point],by simp [Here.point],
      by simp [AllTrue]⟩,holds⟩
  have finishing : ∀ pts vs (g : Track), Held p G K l c (m.rows p l) g → (accepts m.outputs vs = false →
      Explained p G first c m args (m.rows p l) (.fail .empty pts)) →
      Explained p G first c m args (m.rows p l) (ending p first m.outputs pts vs g) := by
    intro pts vs g hg bad
    unfold ending
    split
    · next no =>
      cases committed : commit p first g.state g.updates with
      | fail => exact hg.blame fine real committed
      | ok u => exact bad (by simpa using no)
      | stuck => exact bad (by simpa using no)
    · cases committed : commit p first g.state g.updates with
      | ok u => exact explained_done
      | fail => exact hg.blame fine real committed
      | stuck => exact explained_stuck
  unfold Method.trace
  dsimp only
  split
  · next bad => exact head (.arguments m.strings) (by simp [Method.rows]) (Bool.eq_false_iff.mpr bad)
  · next ok =>
    have bounds := accepts_bounded (by simpa using ok)
    split
    · next ether => exact head .ether (by simp [Method.rows,ether.2]) ether
    · refine body_explained fine real (fun k e => e.print p k 1) m.body mild (outputs := some m.outputs) (w := m.site)
        (r := (flat m.outputs).length) ⟨good,by simp,by simp⟩ ⟨rfl,rfl,by simp,?_,by intro q hq; cases hq⟩ ?_ ?_ ?_ ?_
      · show Bounded m.site.tops args
        unfold Method.site
        rw [Site.tops_bind]
        exact Bounded.nil.append bounds
      · have := bounds.1
        simp only [answers,List.length_map] at this
        exact this ▸ formed.1
      · intro r hr
        simp only [Method.rows,List.mem_append]
        exact .inr hr
      · intro pt vs g hg _ _ _ bad
        exact finishing [pt] vs g hg (bad m.outputs rfl rfl)
      · intro falls g hg _
        refine finishing [] [] g hg fun no => ?_
        have : (flat m.outputs).length = 0 := by simpa [falls] using formed.2
        simp [accepts,this] at no

end

/- ## The theorem -/

/-- Some answers of the other contracts lead to this failure. They leave the contract in a
    state from `G` if a window was open. The flow does not read the state after any other call. -/
inductive Flow.CanFailIn (G : State → Prop) (why : Failure) : Flow → Prop
  | now : CanFailIn G why (.fail why)
  | later {q w k} (s : State) (r : Reply) (good : w ≠ none → G s) (rest : CanFailIn G why (k s r)) :
      CanFailIn G why (.call q w k)

/-- The same for all states with values of the declared types. -/
abbrev Flow.CanFail (tables : List Table) (why : Failure) (f : Flow) : Prop := f.CanFailIn (Typed tables) why
abbrev Trace.Reaches (p : Spec) (why : Failure) (points : List Point) (t : Trace) : Prop :=
  t.ReachesIn (Typed p.tables) why points

theorem Trace.reaches {G : State → Prop} {why : Failure} {t : Trace} (h : t.flow.CanFailIn G why) :
    ∃ points, t.ReachesIn G why points := by
  generalize e : t.flow = f at h
  induction h generalizing t with
  | now =>
    cases t <;> simp only [Trace.flow,reduceCtorEq,Flow.fail.injEq] at e
    subst e
    exact ⟨_,.now⟩
  | later s r typed _ ih =>
    cases t <;> simp only [Trace.flow,reduceCtorEq,Flow.call.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    obtain ⟨points,h⟩ := ih rfl
    exact ⟨points,.later s r typed h⟩

theorem Flow.Fails.canFail {G : State → Prop} {why : Failure} {s : State} (good : G s) {f : Flow}
    (h : f.Fails why) : f.CanFailIn G why := by
  induction h with
  | now => exact .now
  | later _ ih => exact .later s (.failed []) (fun _ => good) (ih _ _)

theorem Flow.Deserts.canFail {G : State → Prop} {gone : Nat → Prop} {why : Failure} {s : State} (good : G s) {f : Flow}
    (h : f.Deserts gone why) : f.CanFailIn G why := by
  unfold Flow.Deserts at h
  split at h
  · exact .later s (.failed []) (fun _ => good) ((h.2 s).canFail good)
  · exact h.elim

/-- Every failure that `Permits` accepts can happen in this sense. -/
theorem Flow.Permits.canFail {G : State → Prop} {why : Failure} {s : State} (good : G s) :
    ∀ {calls : List Exchange} {f : Flow}, f.Permits calls (.failure why) →
    (∀ x ∈ calls, G x.state) → f.CanFailIn G why := by
  have sure : ∀ {g : Flow}, g.Fails why → g.CanFailIn G why := fun h => h.canFail good
  intro calls
  induction calls with
  | nil =>
    rintro f ⟨n,g,h,fails⟩ _
    simp only [List.take_nil,Flow.after,Option.some.injEq] at h
    exact h ▸ sure fails
  | cons x xs ih =>
    rintro f ⟨n,g,h,fails⟩ all
    cases n with
    | zero =>
      simp only [List.take_zero,Flow.after,Option.some.injEq] at h
      exact h ▸ sure fails
    | succ n =>
      cases f <;> simp only [List.take_succ_cons,Flow.after,reduceCtorEq] at h
      split at h
      · exact .later x.state x.reply (fun _ => all x List.mem_cons_self)
          (ih ⟨n,g,h,fails⟩ fun y hy => all y (List.mem_cons_of_mem _ hy))
      · cases h

/-- A row of the list `title` explains the failure: some statement was reached
    where the condition of the row is true. -/
def Listed (p : Spec) (G : State → Prop) (table : List (String × List Revert)) (title : String) (m : Method)
    (first : Bool) (s : State) (c : Ctx) (args : List Nat) (why : Failure) : Prop :=
  ∃ rows, (title,rows) ∈ table ∧ ∃ r ∈ rows, ∃ points,
    (m.trace p first s c args).ReachesIn G why points ∧ ∃ pt ∈ points, r.Holds p first c m args pt why

section
variable {G : State → Prop} {K : Update → Prop} {l : Limits}

theorem Method.failure_known {first : Bool} (fine : Fine p first l G K) (real : c.Real) {m : Method}
    (mild : Allows K m.body.writes) {s : State} (good : G s) (formed : m.formed p = true) {args : List Nat} {why : Failure}
    (h : (m.flow p first s c args).CanFailIn G why) :
    ∃ r ∈ m.rows p l, ∃ points, (m.trace p first s c args).ReachesIn G why points ∧
      ∃ pt ∈ points, r.Holds p first c m args pt why := by
  rw [← method_flow] at h
  obtain ⟨points,reach⟩ := Trace.reaches h
  obtain ⟨r,hr,pt,hpt,holds⟩ := method_explained fine real m mild good formed args why points reach
  exact ⟨r,hr,points,reach,pt,hpt,holds⟩

theorem typed_fine (first : Bool) : Fine p first ⟨p.declared,false⟩ (Typed p.tables) fun _ => True :=
  ⟨id,.declared,nofun⟩

theorem Method.failure_listed (real : c.Real) {first : Bool} {m : Method} {s : State} (typed : Typed p.tables s)
    (formed : m.formed p = true) {args : List Nat} {why : Failure} (h : (m.flow p first s c args).CanFail p.tables why) :
    ∃ r ∈ m.reverts p, ∃ points, (m.trace p first s c args).Reaches p why points ∧
      ∃ pt ∈ points, r.Holds p first c m args pt why :=
  Method.failure_known (typed_fine first) real (fun _ _ _ _ _ => trivial) typed formed h

end
end Hence.Core.Spec

namespace Hence.Core
open Spec
variable {p : Core.Spec} {c : Ctx} {G : State → Prop} {first later : Method → Limits}

/-- A call that names no method of the contract. -/
def Spec.Unknown (p : Core.Spec) : Input → Prop
  | .invalid => True
  | .plain => p.receive = none
  | .method sig _ => p.methods.find? (·.canonical == sig) = none

/-- What `l` claims is true whenever this method runs in a state of `G`. -/
def Spec.Knows (p : Core.Spec) (first : Bool) (l : Limits) (G : State → Prop) (m : Method) : Prop :=
  ∃ K, Fine p first l G K ∧ Allows K m.body.writes

theorem Spec.enter_table (formed : p.formed = true) (fine : ∀ m, p.Knows false (later m) G m) (real : c.Real) {s : State}
    (good : G s) {i : Input} {why : Failure} (h : (p.enter s c i).CanFailIn G why) :
    p.Unknown i ∨ ∃ title m args, Listed p G (p.table first later) title m false s c args why := by
  simp only [Spec.formed,Bool.and_eq_true,List.all_eq_true] at formed
  obtain ⟨⟨⟨_,_⟩,methods⟩,receive⟩ := formed
  cases i with
  | invalid => exact .inl trivial
  | plain =>
    simp only [Spec.enter] at h
    cases e : p.receive with
    | none => exact .inl e
    | some m =>
      rw [e] at h
      have ⟨f,empty⟩ := receive m (by simp [e])
      obtain ⟨_,fine,mild⟩ := fine m
      obtain ⟨r,hr,points,reach,pt,hpt,holds⟩ := Method.failure_known fine real mild good f h
      refine .inr ⟨"receive()",m,[],(m.rows p (later m)).filter (!·.cause.isArguments),?_,r,List.mem_filter.mpr ⟨hr,?_⟩,points,reach,pt,hpt,holds⟩
      · simp only [Spec.table,List.mem_append]
        exact .inr (by simp [e])
      · -- Empty calldata cannot be the reason.
        have := holds.cause
        have none_ : m.inputs = [] := by simpa using empty
        rw [Bool.not_eq_true']
        cases e : r.cause with
        | arguments strings =>
          have : accepts m.inputs [] = false := by rw [e] at this; exact this
          rw [none_] at this
          cases this
        | _ => rfl
  | method sig args =>
    simp only [Spec.enter] at h
    cases e : p.methods.find? (·.canonical == sig) with
    | none => exact .inl e
    | some m =>
      rw [e] at h
      have mem := List.mem_of_find?_eq_some e
      obtain ⟨_,fine,mild⟩ := fine m
      obtain ⟨r,hr,rest⟩ := Method.failure_known fine real mild good (methods m mem) h
      refine .inr ⟨m.canonical,m,args,_,?_,r,hr,rest⟩
      simp only [Spec.table,List.mem_append,List.mem_cons]
      exact .inl (.inr (List.mem_map.mpr ⟨m,mem,rfl⟩))

theorem Spec.create_table (formed : p.formed = true) (fine : p.Knows true (first p.creation) G p.creation) (real : c.Real)
    (good : G State.empty) {args : List Nat} {why : Failure} (h : (p.create c args).CanFailIn G why) :
    Listed p G (p.table first later) "constructor" p.creation true State.empty c args why := by
  simp only [Spec.formed,Bool.and_eq_true,List.all_eq_true] at formed
  obtain ⟨⟨⟨_,creation⟩,_⟩,_⟩ := formed
  obtain ⟨_,fine,mild⟩ := fine
  obtain ⟨r,hr,points,reach,pt,hpt,holds⟩ := Method.failure_known fine real mild good creation h
  refine ⟨_,List.mem_cons_self,r,List.mem_filter.mpr ⟨hr,?_⟩,points,reach,pt,hpt,holds⟩
  have := holds.cause
  generalize r.cause = cause at this
  cases cause <;> first | rfl | exact this.elim

theorem Spec.start_typed (formed : p.formed = true) : Typed p.tables State.empty := by
  simp only [Spec.formed,Bool.and_eq_true,List.all_eq_true] at formed
  exact fun t ht _ => formed.1.1.1.1 t ht

theorem Spec.typed_knows (first : Bool) (m : Method) : p.Knows first ⟨p.declared,false⟩ (Typed p.tables) m :=
  ⟨fun _ => True,typed_fine first,fun _ _ _ _ _ => trivial⟩

/-- The list printed by `hence explain` is complete. A call can fail only if the
    contract has no such method or if one of the listed conditions is true. -/
theorem Spec.enter_listed (formed : p.formed = true) (real : c.Real) {s : State} (typed : Typed p.tables s)
    {i : Input} {why : Failure} (h : (p.enter s c i).CanFail p.tables why) :
    p.Unknown i ∨ ∃ title m args, Listed p (Typed p.tables) p.reverts title m false s c args why :=
  enter_table formed (typed_knows false) real typed h

theorem Spec.create_listed (formed : p.formed = true) (real : c.Real) {args : List Nat} {why : Failure}
    (h : (p.create c args).CanFail p.tables why) :
    Listed p (Typed p.tables) p.reverts "constructor" p.creation true State.empty c args why :=
  create_table formed (typed_knows true _) real (start_typed formed) h

/-- The hypothesis of these theorems holds for everything the parser returns. -/
theorem Spec.parse_formed {source : String} (h : parse source = .ok p) : p.formed = true := by
  unfold parse at h
  simp only [bind,Except.bind] at h
  repeat' split at h
  all_goals first | cases h | skip
  all_goals assumption

def Spec.Flow.Waits : Flow → Prop
  | .call .. => True
  | _ => False

theorem Spec.Body.waits {first : Bool} (b : Body) : ∀ {f : Frame} {back : List Nat → Frame → Flow}
    {next : Frame → Flow}, b.calls = false → (∀ vs g, ¬ (back vs g).Waits) → (∀ g, ¬ (next g).Waits) →
    ¬ (b.run p first c f back next).Waits := by
  induction b with
  | stop => intro f back next _ _ hn; exact hn f
  | ret es =>
    intro f back next _ hb _
    unfold Body.run
    cases f.evalAll c es <;> first | exact hb _ _ | exact id
  | step _ _ s rest ih =>
    intro f back next h hb hn
    simp only [Body.calls,Bool.or_eq_false_iff] at h
    have go : ∀ g, ¬ (rest.run p first c g back next).Waits := fun g => ih h.2 hb hn
    unfold Body.run
    cases s <;> simp at h <;> unfold Step.run <;> dsimp only
    · split <;> first | exact go _ | exact id
    · split
      · exact go _
      · split <;> exact id
    · split <;> first | exact go _ | exact id
    · split <;> first | exact go _ | exact id
    · split
      · split <;> first | exact go _ | exact id
      · exact id
  | branch _ test yes no rest iy ino ir =>
    intro f back next h hb hn
    simp only [Body.calls,Bool.or_eq_false_iff] at h
    unfold Body.run
    dsimp only
    split
    · exact id
    · exact ino h.1.2 hb fun g => ir h.2 hb hn
    · exact iy h.1.1 hb fun g => ir h.2 hb hn
  | inline _ _ _ args body rest ib ir =>
    intro f back next h hb hn
    simp only [Body.calls,Bool.or_eq_false_iff] at h
    unfold Body.run
    dsimp only
    split
    · exact id
    · exact ib h.1 (fun vs g => ir h.2 hb hn) fun g => ir h.2 hb hn

/-- Another entry during a call is possible only if some method waits for an
    answer, and then every method lists it. -/
theorem Spec.reentry_listed {l : Limits} {m : Method} (mem : m ∈ p.methods ++ p.receive.toList) {s : State} {args : List Nat}
    (waits : (m.flow p false s c args).Waits) (m' : Method) : ∃ r ∈ m'.rows p l, ∃ lines, r.cause = .reentry lines := by
  have calls : m.body.calls = true := by
    refine Classical.byContradiction fun no => ?_
    have quiet : m.body.calls = false := by simpa using no
    have done : ∀ vs g, ¬ (finish p false m.outputs vs g).Waits := by
      intro vs g
      unfold finish
      split
      · exact id
      · split <;> exact id
    unfold Method.flow at waits
    split at waits
    · exact waits
    · split at waits
      · exact waits
      · exact m.body.waits quiet done (done []) waits
  have guarded : (p.methods ++ p.receive.toList).any (·.body.calls) = true := List.any_eq_true.mpr ⟨m,mem,calls⟩
  exact ⟨⟨0,[],[],.reentry _,.empty⟩,
    by unfold Method.rows; simp only [guarded]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self),_,rfl⟩

/- ## Static calls -/

/-- A static call to a method that is not a view fails, and every such method
    lists it. The call ends in an exception and not in a revert, so the certificate
    describes it next to the flow. -/
theorem Spec.static_listed {l : Limits} {m : Method} (view : m.view = false) : ∃ r ∈ m.rows p l, r.cause = .static :=
  ⟨⟨0,[],[],.static,.empty⟩,by simp [Method.rows,view],rfl⟩

/-- The flow leaves everything as it is and asks others only for views. -/
def Spec.Flow.Quiet (s : State) : Flow → Prop
  | .done r => r.state = s ∧ r.logs = []
  | .fail _ | .stuck => True
  | .call q w k => (∃ a sig vs trust, q = .call a 0 sig vs trust ∧ sig.view = true) ∧ w = none ∧
      ∀ t r, (k t r).Quiet s

structure Spec.Frame.Still (s : State) (f : Frame) : Prop where
  state : f.state = s
  updates : f.updates = []
  logs : f.logs = []

theorem Spec.Body.quiet_run {first : Bool} {s : State} (b : Body) : ∀ {f : Frame} {back : List Nat → Frame → Flow}
    {next : Frame → Flow}, b.quiet = true → f.Still s → (∀ vs g, g.Still s → (back vs g).Quiet s) →
    (∀ g, g.Still s → (next g).Quiet s) → (b.run p first c f back next).Quiet s := by
  induction b with
  | stop => intro f back next _ hf _ hn; exact hn f hf
  | ret es =>
    intro f back next _ hf hb _
    unfold Body.run
    cases f.evalAll c es <;> first | exact hb _ _ hf | trivial
  | step _ _ st rest ih =>
    intro f back next h hf hb hn
    simp only [Body.quiet,Bool.and_eq_true] at h
    have go : ∀ g : Frame, g.Still s → (rest.run p first c g back next).Quiet s := fun g hg => ih h.2 hg hb hn
    have more : ∀ vs, (f.bind vs).Still s := fun vs => ⟨hf.state,hf.updates,hf.logs⟩
    unfold Body.run
    cases st with
    | bind e => unfold Step.run; dsimp only; split <;> first | exact go _ (more _) | trivial
    | choose k test =>
      unfold Step.run; dsimp only
      split
      · exact go _ (more _)
      · split <;> trivial
    | require test why => unfold Step.run; dsimp only; split <;> first | exact go _ hf | trivial
    | call target sig es value trust during why =>
      simp only [Step.quiet,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at h
      obtain ⟨⟨⟨view,rfl⟩,rfl⟩,_⟩ := h
      unfold Step.run; dsimp only
      split
      · next v _ _ ev =>
        cases ev
        split
        · trivial
        · rw [ite_eq_left rfl]
          refine ⟨⟨_,_,_,_,rfl,view⟩,rfl,fun t r => ?_⟩
          cases r
          · trivial
          · dsimp only
            split
            · exact go _ (more _)
            · trivial
      · trivial
    | write | emit | send | create => simp [Step.quiet] at h
  | branch _ test yes no rest iy ino ir =>
    intro f back next h hf hb hn
    simp only [Body.quiet,Bool.and_eq_true] at h
    have after : ∀ g : Frame, g.Still s → (rest.run p first c {g with env := f.env} back next).Quiet s :=
      fun g hg => ir h.2 ⟨hg.state,hg.updates,hg.logs⟩ hb hn
    unfold Body.run
    dsimp only
    split
    · trivial
    · exact ino h.1.2 hf hb after
    · exact iy h.1.1 hf hb after
  | inline _ _ _ args body rest ib ir =>
    intro f back next h hf hb hn
    simp only [Body.quiet,Bool.and_eq_true] at h
    have after : ∀ vs (g : Frame), g.Still s → (rest.run p first c {g with env := f.env ++ vs} back next).Quiet s :=
      fun vs g hg => ir h.2 ⟨hg.state,hg.updates,hg.logs⟩ hb hn
    unfold Body.run
    dsimp only
    split
    · trivial
    · exact ib h.1 ⟨hf.state,hf.updates,hf.logs⟩ after (after [])

/-- A static call to a view can do everything that the view describes. -/
theorem Spec.view_quiet {m : Method} (formed : m.formed p = true) (view : m.view = true) (s : State)
    (args : List Nat) : (m.flow p false s c args).Quiet s := by
  have done : ∀ vs (g : Frame), g.Still s → (finish p false m.outputs vs g).Quiet s := by
    intro vs g hg
    unfold finish
    split
    · trivial
    · rw [hg.updates,commit,ite_eq_left (by simp)]
      exact ⟨hg.state,hg.logs⟩
  simp only [Method.formed,view,Bool.and_eq_true,Bool.not_true,Bool.false_or] at formed
  unfold Method.flow
  split
  · trivial
  · split
    · trivial
    · exact m.body.quiet_run formed.2 ⟨rfl,rfl,rfl⟩ done (done [])

end Hence.Core
