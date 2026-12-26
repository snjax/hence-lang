import Hence.Core.Spec.Remaining

/-! The largest value of a table in every state that makes sense.

`Table.limit` reads it off the types and the invariants. The bound of one field can give that of another one: from
`x ≤ 1000` and `y ≤ 3 * x` follows `y ≤ 3000`. Nothing about a contract has to be proved for this, `limit_holds` is true
for every specification. A storage word can then hold several values that no type limits, see `Package.room`. -/
namespace Hence.Core.Spec
variable {p : Core.Spec} {s : State} {b : Caps}

/-- A number that the value never goes below. -/
def Expr.floor : Expr → Nat
  | .lit n => n
  | .op .add x y => x.floor + y.floor
  | .op .mul x y => x.floor * y.floor
  | _ => 0

/-- What a value of at most `n` says about the entries that it is made of. -/
def Expr.shares : Expr → Nat → List (String × List Expr × Nat)
  | .read t ks, n => [(t,ks,n)]
  | .op .add x y, n => x.shares (n - y.floor) ++ y.shares (n - x.floor)
  | .op .mul x y, n => (if y.floor = 0 then [] else x.shares (n / y.floor)) ++ if x.floor = 0 then [] else y.shares (n / x.floor)
  | .op .div x (.lit k), n => if k = 0 then [] else x.shares ((n+1)*k-1)
  | _, _ => []

/-- The entries of `x` if it is at most `y`, or `d` below it. `k` limits the variables, and `box` finds the range of the keys. -/
def Expr.atMost (b : Caps) (k : List (Option Nat)) (box : List Expr → Option (List (Nat × Option Nat))) (x y : Expr) (d : Nat) :
    List Cap := match y.upper b k with
  | some m => (x.shares (m-1-d)).filterMap fun (t,ks,n) => (box ks).map fun r => ⟨t,some r,n+1⟩
  | none => []

def Expr.limits (b : Caps) (k : List (Option Nat)) (box : List Expr → Option (List (Nat × Option Nat))) (e : Expr) : List Cap :=
  (e.facts true).flatMap fun
    | (.op .le x y,true) => x.atMost b k box y 0
    | (.op .lt x y,true) => x.atMost b k box y 1
    | (.op .eq x y,true) => x.atMost b k box y 0 ++ y.atMost b k box x 0
    | _ => []

/-- The bounds that a rule adds to those that are known already. -/
def Rule.limits (b : Caps) : Rule → List Cap
  | .holds e => e.limits b [] single
  | .every tys e => e.limits b (tys.map (·.bound)) (Spec.whole tys)
  | r => r.sums b

def Caps.next (p : Core.Spec) (b : Caps) : Caps := b.min (.of (p.invariants.flatMap (·.rule.limits b)))

/-- The bounds that the types and the invariants give, for the keys that the types allow. -/
def Caps.valid (p : Core.Spec) : Caps := .next p (.next p (.next p p.declared))

/-- Every entry of the table is below this number, if its keys are of their types. -/
def Table.limit (p : Core.Spec) (t : Table) : Option Nat := Caps.valid p t.name (t.keys.map (·.bound))

/-! ### That it is right -/

private theorem op_some {c : Ctx} {env : List Nat} {o : Op} {x y : Expr} {v : Nat} (h : (Expr.op o x y).eval s c env = some v) :
    ∃ m n, x.eval s c env = some m ∧ y.eval s c env = some n ∧ o.apply m n = some v := by
  simp only [Expr.eval,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨m,hm,n,hn,e⟩ := h
  exact ⟨m,n,hm,hn,e⟩

theorem Expr.floor_le {c : Ctx} {env : List Nat} (e : Expr) : ∀ {v : Nat}, e.eval s c env = some v → e.floor ≤ v := by
  fun_induction Expr.floor e with
  | case1 n => intro v h; cases h; exact Nat.le_refl _
  | case2 x y ihx ihy =>
    intro v h
    obtain ⟨m,n,hm,hn,e⟩ := op_some h
    cases e; exact Nat.add_le_add (ihx hm) (ihy hn)
  | case3 x y ihx ihy =>
    intro v h
    obtain ⟨m,n,hm,hn,e⟩ := op_some h
    cases e; exact Nat.mul_le_mul (ihx hm) (ihy hn)
  | case4 => intro _ _; exact Nat.zero_le _

theorem Expr.shares_le {c : Ctx} {env : List Nat} (e : Expr) (n : Nat) : ∀ {v : Nat}, e.eval s c env = some v → v ≤ n →
    ∀ q ∈ e.shares n, ∃ vs, evalAll s c env q.2.1 = some vs ∧ s q.1 vs ≤ q.2.2 := by
  fun_induction Expr.shares e n with
  | case1 t ks n =>
    intro v h le q m
    cases List.mem_singleton.mp m
    simp only [Expr.eval,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨vs,ev,e⟩ := h
    cases e; exact ⟨vs,ev,le⟩
  | case2 x y n ihx ihy =>
    intro v h le q m
    obtain ⟨a,b,ha,hb,e⟩ := op_some h
    cases e
    have := x.floor_le ha; have := y.floor_le hb
    exact (List.mem_append.mp m).elim (ihx ha (by omega) q) (ihy hb (by omega) q)
  | case3 x y n ihx ihy =>
    intro v h le q m
    obtain ⟨a,b,ha,hb,e⟩ := op_some h
    cases e
    have fa := x.floor_le ha; have fb := y.floor_le hb
    rcases List.mem_append.mp m with m | m
    · split at m
      · cases m
      next pos =>
      exact ihx ha ((Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero pos)).mpr (Nat.le_trans (Nat.mul_le_mul_left _ fb) le)) q m
    · split at m
      · cases m
      next pos =>
      exact ihy hb ((Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero pos)).mpr
        (Nat.le_trans (Nat.mul_le_mul_left _ fa) (Nat.mul_comm b a ▸ le))) q m
  | case4 => intro _ _ _ _ m; cases m
  | case5 x k n pos ih =>
    intro v h le q m
    obtain ⟨a,b,ha,hb,e⟩ := op_some h
    cases hb
    simp only [Op.apply] at e
    rw [ite_eq_right pos] at e; cases e
    refine ih ha ?_ q m
    have : a < (n+1)*k := Nat.lt_mul_of_div_lt (Nat.lt_succ_of_le le) (Nat.pos_of_ne_zero pos)
    exact Nat.le_sub_one_of_lt this
  | case6 => intro _ _ _ _ m; cases m

private theorem nobody_real : nobody.Real := by constructor <;> decide

theorem Expr.limits_true {k : List (Option Nat)} {box : List Expr → Option (List (Nat × Option Nat))} (low : Low b s) {e : Expr}
    (h : ∀ ks r, box ks = some r → ∀ at', (Cap.mk "" (some r) 0).contains at' = true →
      ∃ env, e.True s nobody env ∧ Bounded k env ∧ ∀ vs, evalAll s nobody env ks = some vs → vs = at') :
    ∀ c ∈ e.limits b k box, c.True s := by
  intro cap mem
  have one (x y : Expr) (d : Nat) (le : ∀ env, e.True s nobody env → ∃ v w, x.eval s nobody env = some v ∧
      y.eval s nobody env = some w ∧ v + d ≤ w) (mem : cap ∈ x.atMost b k box y d) : cap.True s := by
    unfold Expr.atMost at mem
    split at mem
    · next m top =>
      intro at' inside
      obtain ⟨⟨t,ks,n⟩,hq,e⟩ := List.mem_filterMap.mp mem
      obtain ⟨r,er,rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨env,ok,known,uniq⟩ := h ks r er at' inside
      obtain ⟨v,w,hv,hw,le⟩ := le env ok
      have := upper_sound nobody_real low known y w hw m top
      obtain ⟨vs,ev,small⟩ := x.shares_le (m-1-d) hv (by omega) _ hq
      exact uniq vs ev ▸ Nat.lt_succ_of_le small
    · cases mem
  obtain ⟨q,hq,mem⟩ := List.mem_flatMap.mp mem
  have fact : ∀ env, e.True s nobody env → Truth {state := s, env} nobody q.1 q.2 := fun env ok =>
    truth_facts {state := s, env} nobody e true ⟨1,ok,by simp⟩ q hq
  have both {o : Op} {x y : Expr} (is : q = (.op o x y,true)) (env : List Nat) (ok : e.True s nobody env) :
      ∃ v w z, x.eval s nobody env = some v ∧ y.eval s nobody env = some w ∧ o.apply v w = some z ∧ z ≠ 0 := by
    have := fact env ok
    rw [is] at this
    obtain ⟨z,hz,nz⟩ := this
    obtain ⟨v,w,hv,hw,e⟩ := op_some hz
    exact ⟨v,w,z,hv,hw,e,nz.mpr rfl⟩
  split at mem
  · next x y =>
    refine one x y 0 (fun env ok => ?_) mem
    obtain ⟨v,w,z,hv,hw,e,nz⟩ := both rfl env ok
    refine ⟨v,w,hv,hw,?_⟩
    simp only [Op.apply,Option.some.injEq] at e
    split at e <;> omega
  · next x y =>
    refine one x y 1 (fun env ok => ?_) mem
    obtain ⟨v,w,z,hv,hw,e,nz⟩ := both rfl env ok
    refine ⟨v,w,hv,hw,?_⟩
    simp only [Op.apply,Option.some.injEq] at e
    split at e <;> omega
  · next x y =>
    have same (env) (ok : e.True s nobody env) : ∃ v, x.eval s nobody env = some v ∧ y.eval s nobody env = some v := by
      obtain ⟨v,w,z,hv,hw,e,nz⟩ := both rfl env ok
      simp only [Op.apply,Option.some.injEq] at e
      split at e
      · next eq => exact ⟨v,hv,eq ▸ hw⟩
      · omega
    rcases List.mem_append.mp mem with mem | mem
    · exact one x y 0 (fun env ok => have ⟨v,a,b⟩ := same env ok; ⟨v,v,a,b,Nat.le_refl _⟩) mem
    · exact one y x 0 (fun env ok => have ⟨v,a,b⟩ := same env ok; ⟨v,v,b,a,Nat.le_refl _⟩) mem
  · cases mem

theorem keysFit_bounded : ∀ {tys : List Ty} {ks : List Nat}, keysFit tys ks → Bounded (tys.map (·.bound)) ks
  | [], [], _ => .nil
  | t :: _, k :: _, h => .cons ((t.has_iff k).mp h.1) (keysFit_bounded h.2)

theorem Rule.limits_true {r : Rule} (low : Low b s) (h : r.Holds s) : ∀ c ∈ r.limits b, c.True s := by
  cases r with
  | holds e =>
    refine Expr.limits_true low fun ks box hb at' inside => ⟨[],h,.nil,fun vs ev => ?_⟩
    simp only [Cap.contains,Option.all_some,Bool.and_eq_true,beq_iff_eq] at inside
    exact single_eval hb inside.1 inside.2 ev
  | every tys e =>
    refine Expr.limits_true low fun ks box hb at' inside => ?_
    simp only [Cap.contains,Option.all_some,Bool.and_eq_true,beq_iff_eq] at inside
    unfold Spec.whole at hb
    split at hb
    · next same =>
      cases hb
      have len : tys.length = at'.length := by simpa using inside.1
      have fit := keysFit_of len inside.2
      exact ⟨at',h at' fit,keysFit_bounded fit,fun vs ev => whole_eval len (beq_iff_eq.mp same ▸ ev)⟩
    · cases hb
  | sum => exact Rule.sums_true low h
  | grows => exact Rule.sums_true low h

theorem Low.next (valid : Valid p s) (low : Low b s) : Low (.next p b) s :=
  .min low (.of fun c hc => by
    obtain ⟨i,hi,hc⟩ := List.mem_flatMap.mp hc
    exact Rule.limits_true low (valid.2 i hi) c hc)

theorem Low.valid (h : Valid p s) : Low (.valid p) s := .next h (.next h (.next h (.declared h.1)))

theorem Table.limit_holds (h : Valid p s) {t : Table} {n : Nat} (e : t.limit p = some n) {ks : List Nat}
    (fit : keysFit t.keys ks) : s t.name ks < n := Low.valid h _ _ _ (keysFit_bounded fit) n e

end Hence.Core.Spec
