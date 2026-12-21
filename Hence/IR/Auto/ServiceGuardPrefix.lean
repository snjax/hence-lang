import Hence.IR.Auto.ServiceDecoder
import Hence.DSL.Exchange.Liquidity.Settle

/-! Source-level prefix reduction for methods reached through a checked ABI.
    Interleaved total checks and successful demands consume no replies, change
    no state and preserve any continuation. -/
namespace Hence.IR.Auto.ServiceGuardPrefix
open DSL.Service DSL.Exchange.Full.Liquidity ServiceReplay
open World.Execution (Snapshot)

variable {p : Program} {d : Snapshot} {s : DSL.State} {static : Bool}

theorem cut {α} (xs : List α) (f : α → Bool) :
    xs.takeWhile f ++ xs.drop (xs.takeWhile f).length = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : f x <;> simp [h,ih]

theorem byKey {α : Type} {xs : List α} {x y : α} (key : α → String)
    (uniq : (xs.map key).Nodup) (left : x ∈ xs) (right : y ∈ xs)
    (same : key x = key y) : x = y := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp left
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp right
  have ii : i < (xs.map key).length := by simpa
  have kk : k < (xs.map key).length := by simpa
  have : i = k := (uniq.getElem_inj (hi := ii) (hj := kk)).mp (by simpa)
  subst k
  rfl

theorem selectEntry {e : Entry} (ok : p.valid = true) (mem : e ∈ p.methods) :
    p.base.contract.method e.name = none ∧ p.method e.name = some e := by
  simp only [Program.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,uniq,apart⟩ := List.nodup_append.mp ok.1.1.2
  have base : p.base.contract.method e.name = none := by
    apply List.find?_eq_none.mpr
    intro x member eq
    exact apart x.name (List.mem_map_of_mem member) _ (List.mem_map_of_mem mem) (eq_of_beq eq)
  have selected : p.method e.name = some e := by
    unfold Program.method
    cases eq : p.methods.find? (·.name == e.name) with
    | none => exact False.elim (List.find?_eq_none.mp eq e mem (by simp))
    | some y =>
      have name := List.find?_some eq
      exact congrArg some (byKey Entry.name uniq (List.mem_of_find?_eq_some eq) mem (eq_of_beq name))
  exact ⟨base,selected⟩

/-- Keep the bounds check in the certificate: the EVM reads zero for an
    absent calldata word, while an absent DSL argument is undefined. -/
def within (n : Nat) : Guard → Bool
  | .value | .bound none .. => true
  | .bound (some i) .. | .positive i | .nonzero i | .notSelf i | .until i | .after i => decide (i < n)

def Skip (c : DSL.Context) (vs : List Nat) (a : Action) : Prop :=
  ∀ (rs : List Answer) (tr : Trace) (xs : List Action) (ts : List DSL.Ty) (ys : List DSL.Expr),
    run c (live rs tr vs) (a :: xs) ts ys = run c (live rs tr vs) xs ts ys

variable {c : DSL.Context} {vs : List Nat} {a : Action} {expr : DSL.Expr}

theorem skipCheck (ok : (expr.eval {c with responses := vs}).isSome = true) :
    Skip c vs (Term.check expr) := by
  intro rs tr xs ts ys
  rw [run_check,ite_eq_left ok]

theorem skipDemand (ok : expr.eval {c with responses := vs} = some 1) :
    Skip c vs (Term.demand expr) := by
  intro rs tr xs ts ys
  rw [run_demand,ite_eq_left ok]

theorem skipTotal {n : Nat} (len : c.args.length = n) (yes : totalCheck n a = true) :
    Skip c vs a := by
  unfold totalCheck at yes
  split at yes <;> try contradiction
  · exact skipCheck (expr := .sender) rfl
  · rename_i i
    apply skipCheck (expr := .arg i)
    rw [DSL.Expr.eval,List.getElem?_eq_getElem (len ▸ of_decide_eq_true yes)]
    rfl

theorem skipAll {xs : List Action} (skip : ∀ a ∈ xs, Skip c vs a)
    (rs : List Answer) (tr : Trace) (tail : List Action) (ts : List DSL.Ty) (ys : List DSL.Expr) :
    run c (live rs tr vs) (xs ++ tail) ts ys = run c (live rs tr vs) tail ts ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append,skip a (List.mem_cons_self ..)]
    exact ih (fun b m => skip b (List.mem_cons_of_mem _ m))

theorem skipFilter {xs : List Action} {f : Action → Bool}
    (removed : ∀ a, f a ≠ true → Skip c vs a)
    (kept : ∀ a ∈ xs.filter f, Skip c vs a) : ∀ a ∈ xs, Skip c vs a := by
  intro a mem
  by_cases ok : f a
  · exact kept a (List.mem_filter.mpr ⟨mem,ok⟩)
  · exact removed a ok

theorem erase {n : Nat} {xs : List Action} (len : c.args.length = n)
    (skip : ∀ a ∈ xs.filter (fun a => !totalCheck n a), Skip c vs a) :
    ∀ a ∈ xs, Skip c vs a :=
  skipFilter (fun a h => skipTotal len (by simpa using h)) skip

variable {args : List Nat} {n : Nat}

private theorem get {i : Nat} (words : args = ServiceRoute.values d.input.data 4 n)
    (lt : i < n) : args[i]? = some (arg d i) := by
  rw [words,List.getElem?_eq_getElem (by simpa)]
  simp [ServiceRoute.values,arg]

theorem guardEval {g : Guard} (words : args = ServiceRoute.values d.input.data 4 n)
    (bound : within n g = true) :
    g.clause.eval {frame ⟨d.owner,d.balance,d.time,d.input.value⟩ s d.caller args static with
        responses := vs} = some 1 ↔ g.holds d := by
  cases g
  case' bound i lower strict _ => cases i <;> cases lower <;> cases strict
  all_goals simp only [within,decide_eq_true_eq] at bound
  all_goals
    simp only [Guard.clause,DSL.Expr.eval,frame, ↓reduceIte, Bool.false_eq_true]
    try rw [get words bound]
    simp [Guard.holds,DSL.Ambient.inject,Nat.pos_iff_ne_zero]

theorem guardSkip {g : Guard} (words : args = ServiceRoute.values d.input.data 4 n)
    (bound : within n g = true)
    (ok : g.holds d) : Skip (frame ⟨d.owner,d.balance,d.time,d.input.value⟩ s d.caller args static) vs g.demand :=
  skipDemand (expr := g.clause) ((guardEval words bound).mpr ok)

/-- Erase only checks proved inert with the current replies. Kept actions
    must be demands, so they can refuse but cannot change the next frame. -/
theorem filterDemands {xs : List Action} {f : Action → Bool}
    (removed : ∀ a, f a ≠ true → Skip c vs a)
    (kept : ∀ a ∈ xs.filter f, ∃ p, a = Term.demand p)
    (rs : List Answer) (tr : Trace) (tail : List Action) (ts : List DSL.Ty) (ys : List DSL.Expr) :
    run c (live rs tr vs) (xs ++ tail) ts ys =
      run c (live rs tr vs) (xs.filter f ++ tail) ts ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append,List.filter_cons]
    split
    next yes =>
      rw [List.filter_cons_of_pos yes] at kept
      obtain ⟨p,rfl⟩ := kept a List.mem_cons_self
      rw [List.cons_append,run_demand,run_demand,ih (fun b m => kept b (List.mem_cons_of_mem _ m))]
    next no =>
      rw [List.filter_cons_of_neg no] at kept
      rw [removed a no,ih kept]

theorem earlySkip {gs : List Guard}
    (words : args = ServiceRoute.values d.input.data 4 n)
    (bounds : gs.all (within n) = true)
    (ok : passes d gs) : ∀ a ∈ gs.map Guard.demand, Skip (frame ⟨d.owner,d.balance,d.time,d.input.value⟩ s d.caller args static) vs a := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at bounds
    intro a mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact guardSkip words bounds.1 ok.1
    · exact ih bounds.2 ok.2 a later

end Hence.IR.Auto.ServiceGuardPrefix
