import Hence.Core.Spec.Move

/-!
What has to be proved about an upgrade, as rules about the old state alone.

A line says what a field of the new version is in the old state. So a rule of
the new version becomes a rule about the old state, and two views agree if one
condition over the old state and the arguments is true. `duties` lists all of
these rules, and `duties_sound` says that nothing else is needed.
-/
namespace Hence.Core.Spec

/-! ### Conditions -/

/-- Zero or one. -/
def bit (b : Bool) : Nat := if b then 1 else 0

@[simp] theorem bit_true : bit true = 1 := rfl
@[simp] theorem bit_false : bit false = 0 := rfl

theorem bit_one {b : Bool} (h : bit b = 1) : b = true := by cases b <;> simp_all

/-- Two conditions. The second one needs a value only if the first one is true. -/
def Expr.both (x y : Expr) : Expr := if x = .lit 1 then y else if y = .lit 1 then x else .ite x y (.lit 0)

/-- A case split on something that has a value. -/
def Expr.cases_ (c x y : Expr) : Expr := if c = .lit 1 then x else if c = .lit 0 then y else if x = y then x else .ite c x y

def Expr.no (x : Expr) : Expr := if x = .lit 1 then .lit 0 else .ite x (.lit 0) (.lit 1)

def Expr.nonzero : Expr → Expr
  | .lit k => .lit (bit (decide (k ≠ 0)))
  | y => .op .lt (.lit 0) y

/-- Whether the operation has a value for operands that have one. -/
def Op.sure (x y : Expr) : Op → Expr
  | .sub => .op .le y x
  | .div | .mod => y.nonzero
  | _ => .lit 1

mutual
/-- One if the expression has a value and zero if not. There are `n` variables. -/
def Expr.sure (n : Nat) : Expr → Expr
  | .lit _ | .ctx _ => .lit 1
  | .var i => .lit (bit (decide (i < n)))
  | .read _ ks => sureAll n ks
  | .op o x y => (x.sure n).both ((y.sure n).both (o.sure x y))
  | .ite c x y => (c.sure n).both ((c.cases_ (x.sure n) (y.sure n)))
def sureAll (n : Nat) : List Expr → Expr
  | [] => .lit 1
  | e :: es => (e.sure n).both (sureAll n es)
end

section
variable {s : State} {c : Ctx} {env : List Nat}

theorem both_eval {x y : Expr} {a b : Bool} (hx : x.eval s c env = some (bit a))
    (hy : a = true → y.eval s c env = some (bit b)) : (x.both y).eval s c env = some (bit (a && b)) := by
  unfold Expr.both
  split
  · next e =>
    subst e
    have : a = true := bit_one (by simpa [Expr.eval] using hx.symm)
    subst this; simpa using hy rfl
  split
  · next e =>
    subst e
    cases a with
    | false => simpa using hx
    | true =>
      have : b = true := bit_one (by simpa [Expr.eval] using (hy rfl).symm)
      subst this; simpa using hx
  · cases a with
    | false => simp [Expr.eval,hx]
    | true => simp [Expr.eval,hx,hy rfl]

theorem cases_eval {t x y : Expr} {v : Nat} (ht : t.eval s c env = some v) :
    (t.cases_ x y).eval s c env = if v = 0 then y.eval s c env else x.eval s c env := by
  unfold Expr.cases_
  split
  · next e => subst e; cases ht; rfl
  split
  · next e => subst e; cases ht; rfl
  split
  · next e => subst e; simp
  · simp [Expr.eval,ht]

theorem no_eval {x : Expr} {a : Bool} (hx : x.eval s c env = some (bit a)) : x.no.eval s c env = some (bit !a) := by
  unfold Expr.no
  split
  · next e =>
    subst e
    have : a = true := bit_one (by simpa [Expr.eval] using hx.symm)
    subst this; rfl
  · cases a <;> simp [Expr.eval,hx]

private theorem op_sure {o : Op} {x y : Expr} {a b : Nat} (hx : x.eval s c env = some a) (hy : y.eval s c env = some b) :
    (o.sure x y).eval s c env = some (bit (o.apply a b).isSome) := by
  have positive (o : Op) (h : ∀ a, o.apply a b = none ↔ b = 0) :
      y.nonzero.eval s c env = some (bit (o.apply a b).isSome) := by
    have some_ : (o.apply a b).isSome = decide (b ≠ 0) := by
      have := h a
      cases e : o.apply a b <;> simp_all
    rw [some_]
    unfold Expr.nonzero
    split
    · next k => cases hy; rfl
    · simp only [Expr.eval,hy,Op.apply,Option.bind_eq_bind,Option.bind_some]
      by_cases h : b = 0 <;> simp [h,Nat.pos_iff_ne_zero]
  cases o with
  | sub =>
    simp only [Op.sure,Expr.eval,hx,hy,Op.apply,Option.bind_eq_bind,Option.bind_some]
    by_cases h : b ≤ a <;> simp [h]
  | div => exact positive .div fun a => by simp [Op.apply]
  | mod => exact positive .mod fun a => by simp [Op.apply]
  | _ => rfl

mutual
theorem Expr.sure_eval : ∀ e : Expr, (e.sure env.length).eval s c env = some (bit (e.eval s c env).isSome)
  | .lit _ | .ctx _ => rfl
  | .var i => by
    by_cases h : i < env.length <;> simp [Expr.sure,Expr.eval,h]
  | .read t ks => by
    rw [Expr.sure,sureAll_eval ks,Expr.eval]
    cases evalAll s c env ks <;> rfl
  | .op o x y => by
    have hx := x.sure_eval
    have hy := y.sure_eval
    rw [Expr.sure]
    cases ex : x.eval s c env with
    | none =>
      rw [ex] at hx
      refine (both_eval (b := false) hx (by simp)).trans ?_
      simp [Expr.eval,ex]
    | some a =>
      rw [ex] at hx
      cases ey : y.eval s c env with
      | none =>
        rw [ey] at hy
        refine (both_eval hx fun _ => both_eval (b := false) hy (by simp)).trans ?_
        simp [Expr.eval,ex,ey]
      | some b =>
        rw [ey] at hy
        refine (both_eval hx fun _ => both_eval hy fun _ => op_sure ex ey).trans ?_
        simp [Expr.eval,ex,ey]
  | .ite t x y => by
    rw [Expr.sure]
    cases et : t.eval s c env with
    | none =>
      refine (both_eval (b := false) t.sure_eval (by simp [et])).trans ?_
      simp [Expr.eval,et]
    | some v =>
      refine (both_eval (b := ((Expr.ite t x y).eval s c env).isSome) t.sure_eval fun _ => ?_).trans (by simp [et])
      rw [cases_eval et,x.sure_eval,y.sure_eval]
      by_cases h : v = 0 <;> simp [Expr.eval,et,h]
theorem sureAll_eval : ∀ es : List Expr, (sureAll env.length es).eval s c env = some (bit (evalAll s c env es).isSome)
  | [] => rfl
  | e :: es => by
    rw [sureAll]
    refine (both_eval e.sure_eval fun _ => sureAll_eval es).trans ?_
    cases h : e.eval s c env <;> cases h' : evalAll s c env es <;> simp [evalAll,h,h']
end

end

/-! ### The new version seen from the old state -/

/-- A read of a field, as its line says. `ks` are its keys as expressions over the old state. -/
def readOver (ks : Option (List Expr)) : Option Carried → Option Expr
  | some (.value e) => if ks = some [] then some e else none
  | some (.table t) => ks.map (.read t)
  | none => none

mutual
/-- An expression of the new version as one about the old state. `none` if a number is read like a table. -/
def Expr.over (fs : List (String × Carried)) : Expr → Option Expr
  | .lit n => some (.lit n)
  | .var i => some (.var i)
  | .ctx a => some (.ctx a)
  | .read t ks => readOver (overAll fs ks) (fs.lookup t)
  | .op o x y => do return .op o (← x.over fs) (← y.over fs)
  | .ite c x y => do return .ite (← c.over fs) (← x.over fs) (← y.over fs)
def overAll (fs : List (String × Carried)) : List Expr → Option (List Expr)
  | [] => some []
  | e :: es => do return (← e.over fs) :: (← overAll fs es)
end

/-- Every line has a value in this state, and it depends on the state alone. -/
structure Upgrade.Settled (u : Upgrade) (ts : List String) (s : State) : Prop where
  total : ∀ t e, (t,.value e) ∈ u.fields → (e.eval s nobody []).isSome = true
  closed : ∀ t e, (t,.value e) ∈ u.fields → e.within ts = true

section
variable {u : Upgrade} {ts : List String} {s : State} {c : Ctx} {env : List Nat}

mutual
theorem Expr.over_eval (S : u.Settled ts s) : ∀ (e : Expr) {e' : Expr}, e.over u.fields = some e' →
    e'.eval s c env = e.eval (u.state s) c env
  | .lit _, _, h | .var _, _, h | .ctx _, _, h => by cases h; rfl
  | .read t ks, e', h => by
    rw [Expr.over] at h
    cases look : u.fields.lookup t with
    | none => rw [look] at h; cases h
    | some l =>
      rw [look] at h
      cases l with
      | value e =>
        rw [readOver] at h
        split at h
        · next none_ =>
          cases h
          have m := lookup_mem look
          obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (S.total t e' m)
          have same := e'.eval_within (s := s) (s' := s) (c := c) (c' := nobody) (env := env) (env' := []) (fun _ _ => rfl) (S.closed t e' m)
          have keys := overAll_eval S ks none_
          simp [Expr.eval,← keys,evalAll,Upgrade.state,look,same,hv]
        · cases h
      | table t' =>
        obtain ⟨ks',hk,rfl⟩ := Option.map_eq_some_iff.mp h
        have := overAll_eval S ks hk
        simp only [Expr.eval,this]
        cases evalAll (u.state s) c env ks with
        | none => rfl
        | some vs => simp [Upgrade.state,look]
  | .op o x y, e', h => by
    simp only [Expr.over,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨x',hx,y',hy,rfl⟩ := h
    rw [Expr.eval,Expr.eval,x.over_eval S hx,y.over_eval S hy]
  | .ite p x y, e', h => by
    simp only [Expr.over,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨p',hp,x',hx,y',hy,rfl⟩ := h
    rw [Expr.eval,Expr.eval,p.over_eval S hp,x.over_eval S hx,y.over_eval S hy]
theorem overAll_eval (S : u.Settled ts s) : ∀ (es : List Expr) {es' : List Expr}, overAll u.fields es = some es' →
    evalAll s c env es' = evalAll (u.state s) c env es
  | [], _, h => by cases h; rfl
  | e :: es, _, h => by
    simp only [overAll,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨e',he,es',hes,rfl⟩ := h
    rw [evalAll,evalAll,e.over_eval S he,overAll_eval S es hes]
end

/-- A rule of the new version as one about the old state. -/
def Rule.over (fs : List (String × Carried)) : Rule → Option Rule
  | .holds e => (e.over fs).map .holds
  | .every tys e => (e.over fs).map (.every tys)
  | .sum t e => match fs.lookup t with
    | some (.table t') => (e.over fs).map (.sum t')
    | _ => none
  | .only t tys => match fs.lookup t with
    | some (.table t') => some (.only t' tys)
    | _ => none
  | .grows .. => some (.holds (.lit 1))

theorem Rule.over_holds (S : u.Settled ts s) {r r' : Rule} (h : r.over u.fields = some r') (holds : r'.Holds s) :
    r.Holds (u.state s) := by
  cases r with
  | holds e =>
    obtain ⟨e',he,rfl⟩ := Option.map_eq_some_iff.mp h
    exact (e.over_eval S he).symm.trans holds
  | every tys e =>
    obtain ⟨e',he,rfl⟩ := Option.map_eq_some_iff.mp h
    exact fun ks fit => (e.over_eval S he).symm.trans (holds ks fit)
  | sum t e =>
    rw [Rule.over] at h
    split at h
    · next t' look =>
      obtain ⟨e',he,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨n,total,all⟩ := holds
      refine ⟨n,(e.over_eval S he).symm.trans total,?_⟩
      have same : u.state s t = s t' := by funext ks; simp [Upgrade.state,look]
      unfold Total at all ⊢
      rw [same]; exact all
    · cases h
  | only t tys =>
    rw [Rule.over] at h
    split at h
    · next t' look =>
      cases h
      intro ks no
      have same : u.state s t = s t' := by funext ks; simp [Upgrade.state,look]
      rw [same]; exact holds ks no
    · cases h
  | grows => trivial

end
/-! ### Views -/

/-- How the arguments and the call stand among the keys of a rule. -/
def Ambient.index : Ambient → Nat
  | .sender => 0 | .self => 1 | .value => 2 | .balance => 3 | .time => 4

mutual
/-- An expression over the arguments of a method. `vs` are its variables, and the call follows the `k` arguments. -/
def Expr.plug (vs : List Expr) (k : Nat) : Expr → Expr
  | .lit n => .lit n
  | .var i => (vs[i]?).getD (.op .div (.lit 1) (.lit 0))
  | .ctx a => .var (k + a.index)
  | .read t ks => .read t (plugAll vs k ks)
  | .op o x y => .op o (x.plug vs k) (y.plug vs k)
  | .ite c x y => .ite (c.plug vs k) (x.plug vs k) (y.plug vs k)
def plugAll (vs : List Expr) (k : Nat) : List Expr → List Expr
  | [] => []
  | e :: es => e.plug vs k :: plugAll vs k es
end

/-- The keys of a rule about a view. -/
def callKeys (args : List Nat) (c : Ctx) : List Nat := args ++ [c.sender,c.self,c.value,c.balance,c.time]

/-- What a view does, without the state: a tree of tests. -/
inductive Answer where
  | fail
  /-- It fails if one of them has no value. -/
  | values (es : List Expr)
  /-- It fails if the test has no value. -/
  | test (c : Expr) (yes no : Answer)
  deriving DecidableEq

/-- The values, or `none` for a failure. -/
def Answer.eval (s : State) (keys : List Nat) : Answer → Option (List Nat)
  | .fail => none
  | .values es => evalAll s nobody keys es
  | .test c y n => match c.eval s nobody keys with
    | none => none
    | some 0 => n.eval s keys
    | some _ => y.eval s keys

/-- Goes on only if all of these have a value. -/
def Answer.needs (es : List Expr) (a : Answer) : Answer :=
  es.foldr (fun e a => .test (.ite e (.lit 1) (.lit 1)) a a) a

/-- `back` continues after `return`, `next` after the end of the block. `none` for a method that asks somebody,
    searches for a number or changes something. -/
def Body.answer (k : Nat) : Body → List Expr → (List Expr → Option Answer) → Option Answer → Option Answer
  | .stop, _, _, next => next
  | .ret es, vs, back, _ => do let es := plugAll vs k es; return .needs es (← back es)
  | .step _ _ (.bind e) rest, vs, back, next => do
    let e := e.plug vs k
    return .needs [e] (← rest.answer k (vs ++ [e]) back next)
  | .step _ _ (.require t _) rest, vs, back, next => do return .test (t.plug vs k) (← rest.answer k vs back next) .fail
  | .step .., _, _, _ => none
  | .branch _ t yes no rest, vs, back, next => do
    let after := rest.answer k vs back next
    return .test (t.plug vs k) (← yes.answer k vs back after) (← no.answer k vs back after)
  | .inline _ _ _ args body rest, vs, back, next => do
    let args := plugAll vs k args
    let after := fun rs => rest.answer k (vs ++ rs) back next
    return .needs args (← body.answer k args after (after []))

/-- One if the answer is a failure and zero if not. -/
def Answer.fails (n : Nat) : Answer → Expr
  | .fail => .lit 1
  | .values es => (sureAll n es).no
  | .test c y z => (c.sure n).cases_ (c.cases_ (y.fails n) (z.fails n)) (.lit 1)

def equals : List Expr → List Expr → Expr
  | [], [] => .lit 1
  | x :: xs, y :: ys => (if x = y then Expr.lit 1 else Expr.op .eq x y).both (equals xs ys)
  | _, _ => .lit 0

/-- One only if the answer is the same as these values. -/
def Answer.matches_ (n : Nat) (es : List Expr) : Answer → Expr
  | .fail => (sureAll n es).no
  | .values es' => if es = es' then .lit 1 else
      (sureAll n es).cases_ ((sureAll n es').both (equals es es')) (sureAll n es').no
  | .test c y z => (c.sure n).cases_ (c.cases_ (y.matches_ n es) (z.matches_ n es)) (sureAll n es).no

/-- One only if both answers are the same. -/
def Answer.agree (n : Nat) : Answer → Answer → Expr
  | .fail, b => b.fails n
  | .values es, b => b.matches_ n es
  | .test c y z, b => (c.sure n).cases_ (c.cases_ (y.agree n b) (z.agree n b)) (b.fails n)

section
variable {s : State} {c : Ctx} {keys : List Nat}

mutual
theorem Expr.plug_eval {vs : List Expr} {env args : List Nat} (ev : evalAll s nobody (callKeys args c) vs = some env) :
    ∀ e : Expr, (e.plug vs args.length).eval s nobody (callKeys args c) = e.eval s c env
  | .lit _ => rfl
  | .var i => by
    rw [Expr.plug,Expr.eval]
    generalize callKeys args c = keys at ev
    induction vs generalizing env i with
    | nil => cases ev; simp [Expr.eval,Op.apply]
    | cons v vs ih =>
      simp only [evalAll,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at ev
      obtain ⟨x,hx,xs,hxs,rfl⟩ := ev
      cases i with
      | zero => simpa using hx
      | succ i => simpa using ih i hxs
  | .ctx a => by
    rw [Expr.plug,Expr.eval,callKeys,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    cases a <;> rfl
  | .read t ks => by rw [Expr.plug,Expr.eval,Expr.eval,plugAll_eval ev ks]
  | .op o x y => by rw [Expr.plug,Expr.eval,Expr.eval,x.plug_eval ev,y.plug_eval ev]
  | .ite p x y => by rw [Expr.plug,Expr.eval,Expr.eval,p.plug_eval ev,x.plug_eval ev,y.plug_eval ev]
theorem plugAll_eval {vs : List Expr} {env args : List Nat} (ev : evalAll s nobody (callKeys args c) vs = some env) :
    ∀ es : List Expr, evalAll s nobody (callKeys args c) (plugAll vs args.length es) = evalAll s c env es
  | [] => rfl
  | e :: es => by rw [plugAll,evalAll,evalAll,e.plug_eval ev,plugAll_eval ev es]
end

theorem needs_eval (es : List Expr) (a : Answer) :
    (Answer.needs es a).eval s keys = if (evalAll s nobody keys es).isSome then a.eval s keys else none := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (Answer.test _ (Answer.needs es a) (Answer.needs es a)).eval s keys = _
    rw [Answer.eval]
    cases h : e.eval s nobody keys with
    | none => simp [Expr.eval,evalAll,h]
    | some v =>
      cases h' : evalAll s nobody keys es <;> by_cases z : v = 0 <;> simp [Expr.eval,evalAll,h,h',z,ih]

theorem needs_none {es : List Expr} {a : Answer} (h : evalAll s nobody keys es = none) : (Answer.needs es a).eval s keys = none := by
  rw [needs_eval,h]; exact ite_eq_right (by decide)

theorem needs_some {es : List Expr} {a : Answer} {vs : List Nat} (h : evalAll s nobody keys es = some vs) :
    (Answer.needs es a).eval s keys = a.eval s keys := by
  rw [needs_eval,h]; exact ite_eq_left rfl

private theorem evalAll_append {xs ys : List Expr} {as bs : List Nat} (hx : evalAll s c keys xs = some as)
    (hy : evalAll s c keys ys = some bs) : evalAll s c keys (xs ++ ys) = some (as ++ bs) := by
  induction xs generalizing as with
  | nil => cases hx; exact hy
  | cons x xs ih =>
    simp only [evalAll,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at hx
    obtain ⟨a,ha,as',has,rfl⟩ := hx
    simp [evalAll,ha,ih has]

/-- The flow ends as the answer says, if its results fit the slots. -/
def Tells (outs : List Slot) (s : State) (keys : List Nat) (a : Answer) (f : Flow) : Prop :=
  match a.eval s keys with
  | some vs => if accepts outs vs then ∃ r, f = .done r ∧ r.values = vs else ∃ w, f = .fail w
  | none => ∃ w, f = .fail w

/-- A frame of a method that has changed nothing. -/
structure Idle (s : State) (f : Frame) : Prop where
  state : f.state = s
  updates : f.updates = []

theorem finish_tells {p : Spec} {outs : List Slot} {es : List Expr} {vs : List Nat} {f : Frame} (idle : Idle s f)
    (h : evalAll s nobody keys es = some vs) : Tells outs s keys (.values es) (finish p false outs vs f) := by
  have done_ : commit p false f.state f.updates = .ok f.state := by
    unfold commit; exact ite_eq_left ⟨idle.updates,rfl⟩
  unfold Tells finish
  rw [Answer.eval,h,done_]
  dsimp only
  cases fit : accepts outs vs
  · exact ⟨_,ite_eq_left (by decide)⟩
  · exact ⟨_,ite_eq_right (by decide),rfl⟩

theorem tells_none {outs : List Slot} {a : Answer} {w : Failure} (h : a.eval s keys = none) :
    Tells outs s keys a (.fail w) := by
  unfold Tells; rw [h]; exact ⟨w,rfl⟩

theorem tells_same {outs : List Slot} {a b : Answer} {f : Flow} (h : a.eval s keys = b.eval s keys)
    (x : Tells outs s keys b f) : Tells outs s keys a f := by
  unfold Tells at x ⊢; rw [h]; exact x

/-- The tree of a body tells what the body does. -/
theorem Body.answer_tells {p : Spec} {outs : List Slot} {args : List Nat} (b : Body) :
    ∀ {vs : List Expr} {env : List Nat} {f : Frame} {back : List Expr → Option Answer} {next : Option Answer}
      {back' : List Nat → Frame → Flow} {next' : Frame → Flow} {a : Answer},
      evalAll s nobody (callKeys args c) vs = some env → Idle s f → f.env = env →
      (∀ es rs g a, back es = some a → evalAll s nobody (callKeys args c) es = some rs → Idle s g →
        Tells outs s (callKeys args c) a (back' rs g)) →
      (∀ g a, next = some a → Idle s g → Tells outs s (callKeys args c) a (next' g)) →
      b.answer args.length vs back next = some a → Tells outs s (callKeys args c) a (b.run p false c f back' next') := by
  induction b with
  | stop => intro vs env f back next back' next' a _ idle _ _ hn h; exact hn f a h idle
  | ret es =>
    intro vs env f back next back' next' a ev idle fe hb _ h
    simp only [Body.answer,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨a',ha,rfl⟩ := h
    have same := plugAll_eval ev es
    rw [Body.run,Frame.evalAll,idle.state,fe,← same]
    cases e : evalAll s nobody (callKeys args c) (plugAll vs args.length es) with
    | none => exact tells_none (needs_none e)
    | some rs => exact tells_same (needs_some e) (hb _ rs f a' ha e idle)
  | step line names st rest ih =>
    intro vs env f back next back' next' a ev idle fe hb hn h
    cases st with
    | bind e =>
      simp only [Body.answer,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at h
      obtain ⟨a',ha,rfl⟩ := h
      have same := e.plug_eval ev
      rw [Body.run,Step.run,Frame.eval,idle.state,fe,← same]
      cases he : (e.plug vs args.length).eval s nobody (callKeys args c) with
      | none => exact tells_none (needs_none (by simp [evalAll,he]))
      | some v =>
        refine tells_same (needs_some (vs := [v]) (by simp [evalAll,he])) ?_
        refine ih (env := env ++ [v]) (evalAll_append ev (by simp [evalAll,he])) ⟨idle.state,idle.updates⟩ ?_ hb hn ha
        rw [← fe]; rfl
    | require t why =>
      simp only [Body.answer,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at h
      obtain ⟨a',ha,rfl⟩ := h
      have same := t.plug_eval ev
      rw [Body.run,Step.run,Frame.eval,idle.state,fe,← same]
      cases ht : (t.plug vs args.length).eval s nobody (callKeys args c) with
      | none => exact tells_none (by simp [Answer.eval,ht])
      | some v =>
        cases v with
        | zero => exact tells_none (by simp [Answer.eval,ht])
        | succ v => exact tells_same (by simp [Answer.eval,ht]) (ih ev idle fe hb hn ha)
    | _ => simp [Body.answer] at h
  | branch line t yes no rest ihy ihn ihr =>
    intro vs env f back next back' next' a ev idle fe hb hn h
    simp only [Body.answer,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨y,hy,z,hz,rfl⟩ := h
    have same := t.plug_eval ev
    have after : ∀ g a, rest.answer args.length vs back next = some a → Idle s g →
        Tells outs s (callKeys args c) a (rest.run p false c {g with env := f.env} back' next') :=
      fun g a ha ig => ihr ev ⟨ig.state,ig.updates⟩ fe hb hn ha
    rw [Body.run,Frame.eval,idle.state,fe,← same]
    cases ht : (t.plug vs args.length).eval s nobody (callKeys args c) with
    | none => exact tells_none (by simp [Answer.eval,ht])
    | some v =>
      cases v with
      | zero => exact tells_same (by simp [Answer.eval,ht]) (ihn ev idle fe hb (fe ▸ after) hz)
      | succ v => exact tells_same (by simp [Answer.eval,ht]) (ihy ev idle fe hb (fe ▸ after) hy)
  | inline line name names as body rest ihb ihr =>
    intro vs env f back next back' next' a ev idle fe hb hn h
    simp only [Body.answer,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨a',ha,rfl⟩ := h
    have same := plugAll_eval ev as
    have after : ∀ es rs g a, rest.answer args.length (vs ++ es) back next = some a →
        evalAll s nobody (callKeys args c) es = some rs → Idle s g →
        Tells outs s (callKeys args c) a (rest.run p false c {g with env := f.env ++ rs} back' next') :=
      fun es rs g a ha he ig => ihr (evalAll_append ev he) ⟨ig.state,ig.updates⟩ (by rw [← fe]) hb hn ha
    rw [Body.run,Frame.evalAll,idle.state,fe,← same]
    cases e : evalAll s nobody (callKeys args c) (plugAll vs args.length as) with
    | none => exact tells_none (needs_none e)
    | some rs =>
      refine tells_same (needs_some e) ?_
      exact ihb e ⟨rfl,idle.updates⟩ rfl (fe ▸ after) (fun g a h ig => fe ▸ after [] [] g a h rfl ig) ha

/-! #### When two trees are the same -/

private theorem undefined_ {α β : Type} {x y : β} : (if bit (none : Option α).isSome = 0 then x else y) = x := rfl

theorem fails_eval : ∀ a : Answer, (a.fails keys.length).eval s nobody keys = some (bit (a.eval s keys).isNone)
  | .fail => rfl
  | .values es => by
    rw [Answer.fails,no_eval (sureAll_eval es),Answer.eval]
    cases evalAll s nobody keys es <;> rfl
  | .test t y z => by
    rw [Answer.fails,cases_eval t.sure_eval,Answer.eval]
    cases h : t.eval s nobody keys with
    | none => simp [Expr.eval]
    | some v =>
      rw [ite_eq_right (by simp),cases_eval h]
      cases v with
      | zero => rw [ite_eq_left rfl]; exact fails_eval z
      | succ v => rw [ite_eq_right (Nat.succ_ne_zero v)]; exact fails_eval y

theorem equals_eval {xs ys : List Expr} {as bs : List Nat} (hx : evalAll s nobody keys xs = some as)
    (hy : evalAll s nobody keys ys = some bs) :
    ∃ b, (equals xs ys).eval s nobody keys = some (bit b) ∧ (b = true → as = bs) := by
  induction xs generalizing ys as bs with
  | nil =>
    cases hx
    cases ys with
    | nil => cases hy; exact ⟨true,rfl,fun _ => rfl⟩
    | cons => exact ⟨false,rfl,nofun⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨false,rfl,nofun⟩
    | cons y ys =>
      simp only [evalAll,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at hx hy
      obtain ⟨a,ha,as,has,rfl⟩ := hx
      obtain ⟨b,hb,bs,hbs,rfl⟩ := hy
      obtain ⟨r,hr,same⟩ := ih has hbs
      refine ⟨decide (a = b) && r,both_eval ?_ fun _ => hr,fun t => ?_⟩
      · split
        · next e => subst e; rw [ha] at hb; cases hb; simp [Expr.eval]
        · by_cases e : a = b <;> simp [Expr.eval,ha,hb,Op.apply,e]
      · rw [Bool.and_eq_true,decide_eq_true_eq] at t
        rw [t.1,same t.2]

theorem matches_same {es : List Expr} : ∀ {a : Answer}, (a.matches_ keys.length es).eval s nobody keys = some 1 →
    evalAll s nobody keys es = a.eval s keys
  | .fail, h => by
    rw [Answer.matches_,no_eval (sureAll_eval es)] at h
    cases e : evalAll s nobody keys es with
    | none => rfl
    | some => rw [e] at h; cases h
  | .values es', h => by
    rw [Answer.matches_] at h
    split at h
    · next e => rw [e]; rfl
    rw [cases_eval (sureAll_eval es)] at h
    rw [Answer.eval]
    cases e : evalAll s nobody keys es with
    | none =>
      rw [e,undefined_,no_eval (sureAll_eval es')] at h
      cases e' : evalAll s nobody keys es' with
      | none => rfl
      | some => rw [e'] at h; cases h
    | some as =>
      rw [e,ite_eq_right (by simp)] at h
      cases e' : evalAll s nobody keys es' with
      | none =>
        rw [both_eval (a := false) (b := false) (by rw [sureAll_eval,e']; rfl) nofun] at h
        cases h
      | some bs =>
        obtain ⟨b,hb,same⟩ := equals_eval e e'
        rw [both_eval (a := true) (by rw [sureAll_eval,e']; rfl) fun _ => hb] at h
        rw [same (bit_one (by simpa using h))]
  | .test t y z, h => by
    rw [Answer.matches_,cases_eval t.sure_eval] at h
    rw [Answer.eval]
    cases ht : t.eval s nobody keys with
    | none =>
      rw [ht,undefined_,no_eval (sureAll_eval es)] at h
      cases e : evalAll s nobody keys es with
      | none => rfl
      | some => rw [e] at h; cases h
    | some v =>
      rw [ht,ite_eq_right (by simp),cases_eval ht] at h
      cases v with
      | zero => rw [ite_eq_left rfl] at h; exact matches_same h
      | succ v => rw [ite_eq_right (Nat.succ_ne_zero v)] at h; exact matches_same h

theorem agree_same {b : Answer} : ∀ {a : Answer}, (a.agree keys.length b).eval s nobody keys = some 1 → a.eval s keys = b.eval s keys
  | .fail, h => by
    rw [Answer.agree,fails_eval] at h
    cases e : b.eval s keys with
    | none => rfl
    | some => rw [e] at h; cases h
  | .values es, h => matches_same h
  | .test t y z, h => by
    rw [Answer.agree,cases_eval t.sure_eval] at h
    rw [Answer.eval]
    cases ht : t.eval s nobody keys with
    | none =>
      rw [ht,undefined_,fails_eval] at h
      cases e : b.eval s keys with
      | none => rfl
      | some => rw [e] at h; cases h
    | some v =>
      rw [ht,ite_eq_right (by simp),cases_eval ht] at h
      cases v with
      | zero => rw [ite_eq_left rfl] at h; exact agree_same h
      | succ v => rw [ite_eq_right (Nat.succ_ne_zero v)] at h; exact agree_same h

end

/-- The answer of the new version as one about the old state. -/
def Answer.over (fs : List (String × Carried)) : Answer → Option Answer
  | .fail => some .fail
  | .values es => (overAll fs es).map .values
  | .test c y z => do return .test (← c.over fs) (← y.over fs) (← z.over fs)

theorem Answer.over_eval {u : Upgrade} {ts : List String} {s : State} {keys : List Nat} (S : u.Settled ts s) :
    ∀ {a a' : Answer}, a.over u.fields = some a' → a'.eval s keys = a.eval (u.state s) keys
  | .fail, _, h => by cases h; rfl
  | .values es, _, h => by
    obtain ⟨es',he,rfl⟩ := Option.map_eq_some_iff.mp h
    exact overAll_eval S es he
  | .test c y z, _, h => by
    simp only [Answer.over,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨c',hc,y',hy,z',hz,rfl⟩ := h
    rw [Answer.eval,Answer.eval,c.over_eval S hc,Answer.over_eval S hy,Answer.over_eval S hz]

/-- A slot without its name, which means nothing. -/
def Slot.bare (x : Slot) : Slot := {x with name := ""}

theorem accepts_bare (xs : List Slot) (vs : List Nat) : accepts (xs.map Slot.bare) vs = accepts xs vs := by
  have flat_ : flat (xs.map Slot.bare) = (flat xs).map Slot.bare := by
    simp [flat,List.flatMap_map,List.map_flatMap,Slot.bare]
  unfold accepts
  rw [flat_,List.length_map,List.zip_map_left,List.all_map]
  rfl

theorem accepts_alike {xs ys : List Slot} (h : xs.map Slot.bare = ys.map Slot.bare) (vs : List Nat) : accepts xs vs = accepts ys vs := by
  rw [← accepts_bare xs,h,accepts_bare]

/-- The tree of a view with `k` arguments. -/
def Method.answer (m : Method) (k : Nat) : Option Answer :=
  m.body.answer k ((List.range k).map .var) (fun es => some (.values es)) (some (.values []))

private theorem vars_eval {s : State} {keys : List Nat} : ∀ (k i : Nat), i + k ≤ keys.length →
    evalAll s nobody keys ((List.range' i k).map .var) = some ((keys.drop i).take k)
  | 0, _, _ => by simp [evalAll]
  | k+1, i, h => by
    have lt : i < keys.length := by omega
    rw [List.range'_succ,List.map_cons,evalAll,vars_eval k (i+1) (by omega)]
    simp only [Expr.eval,List.getElem?_eq_getElem lt,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    rw [List.drop_eq_getElem_cons lt,List.take_succ_cons]

theorem Method.answer_tells {p : Spec} {m : Method} {s : State} {c : Ctx} {args : List Nat} {a : Answer}
    (h : m.answer args.length = some a) :
    Tells m.outputs s (callKeys args c) a (m.body.run p false c {state := s, env := args} (finish p false m.outputs)
      (finish p false m.outputs [])) := by
  refine Body.answer_tells m.body (env := args) ?_ ⟨rfl,rfl⟩ rfl (fun es rs g a e he ig => ?_) (fun g a e ig => ?_) h
  · have := vars_eval (s := s) (keys := callKeys args c) args.length 0 (by simp [callKeys])
    rw [List.range_eq_range',this]
    simp [callKeys]
  · cases e; exact finish_tells ig he
  · cases e; exact finish_tells ig rfl

/-- One condition for every call of a view that both versions have. -/
def viewRule (fs : List (String × Carried)) (m m' : Method) : Option Rule := do
  let tys := (flat m.inputs).map (·.ty)
  let a ← m.answer tys.length
  let b ← (← m'.answer tys.length).over fs
  if m.inputs.map Slot.bare = m'.inputs.map Slot.bare ∧ m.outputs.map Slot.bare = m'.outputs.map Slot.bare ∧ m.payable = m'.payable then
    some (if a = b then .holds (.lit 1) else .every (tys ++ List.replicate 5 .uint) (a.agree (tys.length + 5) b))
  else none

private theorem accepted_fit : ∀ {xs : List Slot} {vs : List Nat}, xs.length = vs.length →
    (xs.zip vs).all (fun x => x.1.accepts x.2) = true → keysFit (xs.map (·.ty)) vs
  | [], [], _, _ => trivial
  | x :: xs, v :: vs, len, h => by
    simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true,Slot.accepts] at h
    exact ⟨h.1.1,accepted_fit (Nat.succ.inj len) h.2⟩

private theorem fit_append : ∀ {xs ys : List Ty} {as bs : List Nat}, keysFit xs as → keysFit ys bs → keysFit (xs ++ ys) (as ++ bs)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h, h' => ⟨h.1,fit_append h.2 h'⟩

theorem viewRule_sound {u : Upgrade} {ts : List String} {s : State} {p p' : Spec} {m m' : Method} {r : Rule} (S : u.Settled ts s)
    (h : viewRule u.fields m m' = some r) (holds : r.Holds s) (c : Ctx) (args : List Nat) :
    (m.flow p false s c args).Alike (m'.flow p' false (u.state s) c args) := by
  unfold viewRule at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨a,ha,b₀,hb₀,b,hb,h⟩ := h
  split at h
  · next same =>
    cases h
    obtain ⟨ins,outs,pay⟩ := same
    unfold Method.flow
    rw [← accepts_alike ins,← pay]
    cases fit : accepts m.inputs args with
    | false => exact trivial
    | true =>
      rw [ite_eq_right (by decide)]
      split
      · trivial
      have shape := fit
      unfold accepts at shape
      rw [Bool.and_eq_true,beq_iff_eq] at shape
      have len : ((flat m.inputs).map (·.ty)).length = args.length := by rw [List.length_map]; exact shape.1
      rw [len] at ha hb₀ holds
      have keys : (callKeys args c).length = args.length + 5 := by simp [callKeys]
      have eq : a.eval s (callKeys args c) = b.eval s (callKeys args c) := by
        split at holds
        · next e => rw [e]
        · have eq := holds (callKeys args c) (fit_append (accepted_fit shape.1 shape.2) (by simp [List.replicate,keysFit,Ty.has,Ty.bound]))
          rw [← keys] at eq
          exact agree_same eq
      have eq := eq.trans (Answer.over_eval S hb)
      have x := m.answer_tells (p := p) (s := s) (c := c) ha
      have y := m'.answer_tells (p := p') (s := u.state s) (c := c) hb₀
      unfold Tells at x y
      rw [eq] at x
      cases e : b₀.eval (u.state s) (callKeys args c) with
      | none =>
        rw [e] at x y
        obtain ⟨_,x⟩ := x
        obtain ⟨_,y⟩ := y
        rw [x,y]; trivial
      | some vs =>
        rw [e] at x y
        dsimp only at x y
        rw [← accepts_alike outs] at y
        split at x
        · next ok =>
          rw [ite_eq_left ok] at y
          obtain ⟨r,x,rx⟩ := x
          obtain ⟨r',y,ry⟩ := y
          rw [x,y]; exact rx.trans ry.symm
        · next no =>
          rw [ite_eq_right no] at y
          obtain ⟨_,x⟩ := x
          obtain ⟨_,y⟩ := y
          rw [x,y]; trivial
  · cases h

/-! ### All duties -/

/-- Something that has to hold in every old state, with a text for the reader. `none` if nobody can say what it is. -/
structure Duty where
  text : String
  line : Nat := 0
  rule : Option Rule

/-- A condition that does not depend on the state. -/
def static (b : Bool) : Option Rule := some (.holds (.lit (bit b)))

/-- Every number of the first type has the second one. -/
def Ty.narrows (x y : Ty) : Bool := match y.bound with
  | none => true
  | some b => x.bound.any (· ≤ b)

def Upgrade.totals (u : Upgrade) : List Duty := u.fields.filterMap fun l => match l.2 with
  | .value e => some ⟨s!"the upgrade gives {l.1} a value",u.line,some (.holds (e.sure 0))⟩
  | .table _ => none

def Upgrade.closes (u : Upgrade) : List Duty := [⟨"the lines of the upgrade depend on the old state alone",u.line,
  static (u.fields.all fun l => match l.2 with | .value e => e.within (u.old.tables.map (·.name)) | .table _ => true)⟩]

def Upgrade.types (u : Upgrade) (new : Spec) : List Duty := new.tables.map fun t =>
  ⟨s!"{t.name} fits its type after the upgrade",u.line,match u.fields.lookup t.name with
    | some (.table t') => static ((u.old.tables.find? (·.name == t')).any fun o => o.value.narrows t.value)
    | some (.value e) => match t.value.bound with
      | none => static true
      | some b => if 0 < b then some (.holds (.op .lt e (.lit b))) else none
    | none => static (t.value.has 0)⟩

def Upgrade.rules (u : Upgrade) (new : Spec) : List Duty := new.invariants.map fun i =>
  ⟨"an invariant of the new version holds after the upgrade",i.line,i.rule.over u.fields⟩

/-- The views that both versions have. -/
def Upgrade.shared (u : Upgrade) (new : Spec) : List (Method × Method) :=
  (u.old.methods.filter fun m => m.view && !u.except.contains m.canonical).flatMap fun m =>
    (new.methods.filter fun m' => m'.view && m'.canonical == m.canonical).map (m,·)

def Upgrade.views (u : Upgrade) (new : Spec) : List Duty := (u.shared new).flatMap fun (m,m') => [
  ⟨s!"only one method is called {m.canonical}",m'.line,static (decide (u.old.methods.find? (·.canonical == m.canonical) = some m ∧
    new.methods.find? (·.canonical == m.canonical) = some m'))⟩,
  ⟨s!"{m.canonical} gives the same answer before and after the upgrade",m'.line,viewRule u.fields m m'⟩]

def Upgrade.duties (u : Upgrade) (new : Spec) : List Duty :=
  u.closes ++ u.totals ++ u.types new ++ u.rules new ++ u.views new

/-- What is left to prove for a duty. -/
def Duty.Done (p : Spec) (d : Duty) : Prop := ∃ r, d.rule = some r ∧ ∀ s, Valid p s → r.Holds s

private theorem static_true {p : Spec} {d : Duty} {b : Bool} {s : State} (valid : Valid p s) (h : d.Done p) (e : d.rule = static b) : b = true := by
  obtain ⟨r,hr,all⟩ := h
  rw [e] at hr
  cases hr
  exact bit_one (Option.some.inj (all s valid))

private theorem any_some {α : Type} {q : α → Bool} : ∀ {o : Option α}, o.any q = true → ∃ x, o = some x ∧ q x = true
  | some x, h => ⟨x,rfl,h⟩

private theorem narrows_has {x y : Ty} {n : Nat} (h : x.narrows y = true) (hx : x.has n = true) : y.has n = true := by
  unfold Ty.narrows at h
  unfold Ty.has at hx ⊢
  split at h
  · next e => rw [e]; rfl
  · next b e =>
    rw [e]
    obtain ⟨b',eb,le⟩ := any_some h
    rw [eb] at hx
    simp only [Option.all_some,decide_eq_true_eq] at hx le ⊢
    exact Nat.lt_of_lt_of_le hx le

/-- An upgrade is sound if all duties are done. -/
theorem Upgrade.duties_sound {u : Upgrade} {new : Spec} (done : ∀ d ∈ u.duties new, d.Done u.old) : u.Sound new := by
  have total : ∀ s, Valid u.old s → ∀ t e, (t,.value e) ∈ u.fields → (e.eval s nobody []).isSome = true := by
    intro s valid t e m
    obtain ⟨r,hr,all⟩ := done ⟨s!"the upgrade gives {t} a value",u.line,some (.holds (e.sure 0))⟩ (by
      unfold duties
      simp only [List.mem_append]
      exact .inl (.inl (.inl (.inr (List.mem_filterMap.mpr ⟨_,m,rfl⟩)))))
    cases hr
    have := (e.sure_eval (s := s) (c := nobody) (env := [])).symm.trans (all s valid)
    exact bit_one (Option.some.inj this)
  have settled : ∀ s, Valid u.old s → u.Settled (u.old.tables.map (·.name)) s := by
    refine fun s valid => ⟨total s valid,fun t e m => ?_⟩
    have := static_true valid (done _ (by
      unfold duties
      simp only [List.mem_append]
      exact .inl (.inl (.inl (.inl List.mem_cons_self))))) rfl
    exact List.all_eq_true.mp this _ m
  refine ⟨total,fun s valid => ⟨fun t m ks => ?_,fun i m => ?_⟩,?_⟩
  · have here := done _ (by
      unfold duties
      simp only [List.mem_append]
      exact .inl (.inl (.inr (List.mem_map_of_mem m))))
    unfold Upgrade.state
    cases look : u.fields.lookup t.name with
    | none => exact static_true valid here (by simp only [look])
    | some l =>
      cases l with
      | table t' =>
        have := static_true valid here (by simp only [look]; rfl)
        obtain ⟨o,mo,le⟩ := any_some this
        have name : o.name = t' := beq_iff_eq.mp (List.find?_some (p := fun x : Table => x.name == t') mo)
        have := valid.1 o (List.mem_of_find?_eq_some mo) ks
        rw [name] at this
        exact narrows_has le this
      | value e =>
        dsimp only
        obtain ⟨r,hr,all⟩ := here
        simp only [look] at hr
        cases b : t.value.bound with
        | none => unfold Ty.has; rw [b]; rfl
        | some b' =>
          simp only [b] at hr
          split at hr
          · next pos =>
            cases hr
            unfold Ty.has; rw [b]
            split
            · obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (total s valid _ e (lookup_mem look))
              have := all s valid
              simp only [Rule.Holds,Expr.True,Expr.eval,hv,Op.apply,Option.bind_eq_bind,Option.bind_some,Option.some.injEq] at this
              rw [hv]
              split at this
              · next lt => exact decide_eq_true lt
              · cases this
            · exact decide_eq_true pos
          · cases hr
  · obtain ⟨r,hr,all⟩ := done _ (by
      unfold duties
      simp only [List.mem_append]
      exact .inl (.inr (List.mem_map_of_mem m)))
    exact Rule.over_holds (settled s valid) hr (all s valid)
  · intro s valid m mm view kept m' mm' view' same c args
    have mem : (m,m') ∈ u.shared new := by
      refine List.mem_flatMap.mpr ⟨m,List.mem_filter.mpr ⟨mm,?_⟩,List.mem_map_of_mem (List.mem_filter.mpr ⟨mm',?_⟩)⟩
      · simp [view,kept]
      · simp [view',same]
    have at_ (d : Duty) (h : d ∈ (fun (x : Method × Method) => ([
        ⟨s!"only one method is called {x.1.canonical}",x.2.line,static (decide (u.old.methods.find? (·.canonical == x.1.canonical) = some x.1 ∧
          new.methods.find? (·.canonical == x.1.canonical) = some x.2))⟩,
        ⟨s!"{x.1.canonical} gives the same answer before and after the upgrade",x.2.line,viewRule u.fields x.1 x.2⟩] : List Duty)) (m,m')) :
        d ∈ u.duties new := by
      unfold duties
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,mem,h⟩)
    have one := of_decide_eq_true (static_true valid (done _ (at_ _ List.mem_cons_self)) rfl)
    obtain ⟨r,hr,all⟩ := done _ (at_ _ (List.mem_cons_of_mem _ List.mem_cons_self))
    unfold Spec.enter
    dsimp only
    rw [one.1,one.2]
    exact viewRule_sound (settled s valid) hr (all s valid) c args

/-- A rule that needs no proof. -/
def Rule.plain (r : Rule) : Bool := r == .holds (.lit 1)

/-- Every duty is plain or among these rules. -/
def Upgrade.covered (u : Upgrade) (new : Spec) (rs : List Rule) : Bool :=
  (u.duties new).all fun d => d.rule.any fun r => r.plain || rs.contains r

/-- These rules hold in every state that the specification allows. -/
def Rested (p : Spec) (rs : List Rule) : Prop := ∀ r ∈ rs, ∀ s, Valid p s → r.Holds s

theorem rested_nil (p : Spec) : Rested p [] := nofun
theorem rested_cons {p : Spec} {rs : List Rule} (r : Rule) (h : ∀ s, Valid p s → r.Holds s) (rest : Rested p rs) :
    Rested p (r :: rs) := by
  intro x m
  rcases List.mem_cons.mp m with rfl | m
  · exact h
  · exact rest x m

/-- The same with the rules that need a proof as a list. -/
theorem Upgrade.sound_of {u : Upgrade} {new : Spec} (rs : List Rule) (all : u.covered new rs = true)
    (done : Rested u.old rs) : u.Sound new := by
  refine duties_sound fun d m => ?_
  obtain ⟨r,hr,ok⟩ := any_some (List.all_eq_true.mp all d m)
  refine ⟨r,hr,?_⟩
  rcases (Bool.or_eq_true _ _).mp ok with plain | known
  · rw [beq_iff_eq.mp plain]; exact fun _ _ => rfl
  · exact done r (List.contains_iff_mem.mp known)

end Hence.Core.Spec
