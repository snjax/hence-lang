import FormalEVM.IR.Auto.ServiceRouteSource
import FormalEVM.DSL.Exchange.Liquidity.Run

/-! Reduce an arbitrary, source-linked pre-pricing schedule to its effects.
    Each phase can contain interleaved total checks. The first registry
    response is available only in the second phase. -/
namespace FormalEVM.IR.Auto.ServiceRouteSource
open DSL.Service DSL.Exchange.Full.Liquidity
open ServiceReplay
open ServiceRoutes (Hop Test passesAt)
open World.Execution (Snapshot)
open DSL.Exchange.Full

variable {r : Hop} {d : Snapshot} {p : Program} {e : Entry} {front : List Action}
  {s : DSL.State} {static : Bool} {x : Nat}

/-- Keep the bounds check in the certificate: the EVM reads zero for an
    absent calldata word, while an absent DSL argument is undefined. -/
def within (n : Nat) : Guard → Bool
  | .value => true
  | .positive i | .nonzero i | .notSelf i | .until i | .after i => decide (i < n)

def bounded (r : Hop) : Bool :=
  let has := within r.endpoint.types.length
  r.reader.guards.all has && r.shared.all fun | .input g => has g | _ => true

private def Skip (c : DSL.Context) (vs : List Nat) (a : Action) : Prop :=
  ∀ (rs : List Answer) (tr : Trace) (xs : List Action) (ts : List DSL.Ty) (ys : List DSL.Expr),
    run c (live rs tr vs) (a :: xs) ts ys = run c (live rs tr vs) xs ts ys

variable {c : DSL.Context} {vs : List Nat} {a : Action} {expr : DSL.Expr}

private theorem skipCheck (ok : (expr.eval {c with responses := vs}).isSome = true) :
    Skip c vs (Term.check expr) := by
  intro rs tr xs ts ys
  rw [run_check,ite_eq_left ok]

private theorem skipDemand (ok : expr.eval {c with responses := vs} = some 1) :
    Skip c vs (Term.demand expr) := by
  intro rs tr xs ts ys
  rw [run_demand,ite_eq_left ok]

private theorem skipTotal {n : Nat} (len : c.args.length = n) (yes : totalCheck n a = true) :
    Skip c vs a := by
  unfold totalCheck at yes
  split at yes <;> try contradiction
  · exact skipCheck (expr := .sender) rfl
  · rename_i i
    apply skipCheck (expr := .arg i)
    rw [DSL.Expr.eval,List.getElem?_eq_getElem (len ▸ of_decide_eq_true yes)]
    rfl

private theorem skipAll {xs : List Action} (skip : ∀ a ∈ xs, Skip c vs a)
    (rs : List Answer) (tr : Trace) (tail : List Action) (ts : List DSL.Ty) (ys : List DSL.Expr) :
    run c (live rs tr vs) (xs ++ tail) ts ys = run c (live rs tr vs) tail ts ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append,skip a (List.mem_cons_self ..)]
    exact ih (fun b m => skip b (List.mem_cons_of_mem _ m))

private theorem skipFilter {xs : List Action} {f : Action → Bool}
    (removed : ∀ a, f a ≠ true → Skip c vs a)
    (kept : ∀ a ∈ xs.filter f, Skip c vs a) : ∀ a ∈ xs, Skip c vs a := by
  intro a mem
  by_cases ok : f a
  · exact kept a (List.mem_filter.mpr ⟨mem,ok⟩)
  · exact removed a ok

def entry (r : Hop) (d : Snapshot) (s : DSL.State) (static : Bool) :=
  context r d ((ambient d).inject s) static

private theorem get {i : Nat} (lt : i < r.endpoint.types.length) :
    (entry r d s static).args[i]? = some (arg d i) := by
  change (order r d).args[i]? = _
  rw [words,List.getElem?_eq_getElem (by simpa)]
  simp [ServiceRoute.values,arg]

private theorem guardSkip {g : Guard} (bound : within r.endpoint.types.length g = true)
    (ok : g.holds d) : Skip (entry r d s static) vs g.demand := by
  apply skipDemand (expr := g.clause)
  cases g <;> simp only [within,decide_eq_true_eq,Guard.holds] at bound ok
  all_goals
    simp only [Guard.clause,DSL.Expr.eval]
    try rw [get bound]
    simp [ok,entry,context,ambient,DSL.Ambient.inject]

private theorem earlySkip {gs : List Guard} (bounds : gs.all (within r.endpoint.types.length) = true)
    (ok : passes d gs) : ∀ a ∈ gs.map Guard.demand, Skip (entry r d s static) vs a := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at bounds
    intro a mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact guardSkip bounds.1 ok.1
    · exact ih bounds.2 ok.2 a later

private theorem lateSkip {gs : List Test}
    (bounds : gs.all (fun | .input g => within r.endpoint.types.length g | _ => true) = true)
    (ok : passesAt d x gs)
    (selected : (peer r).eval {entry r d s static with responses := vs} = some x) :
    ∀ a ∈ gs.map (Test.demand (peer r)), Skip (entry r d s static) vs a := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at bounds
    intro a mem
    rcases List.mem_cons.mp mem with rfl | later
    · cases g with
      | input test => exact guardSkip bounds.1 ok.1
      | nonzero =>
        apply skipDemand (expr := (peer r).ne (.addr 0))
        rw [DSL.Expr.eval,selected]
        simp [DSL.Expr.eval,ok.1]
      | notSelf =>
        apply skipDemand (expr := (peer r).ne Term.who)
        rw [DSL.Expr.eval,selected]
        simp [DSL.Expr.eval,Term.who,entry,context,DSL.Ambient.inject,ambient,ok.1]
    · cases g <;> exact ih bounds.2 ok.2 a later

def history (r : Hop) (d : Snapshot) (s : DSL.State) (x : Nat) : Trace :=
  if r.lookup then [.call (.abi (s (.scalar "factory")) 0 registry [r.target d] .abi .closed)
    (.abi (.returned x))] else []

def answers (r : Hop) (x : Nat) (rs : List Answer) : List Answer :=
  if r.lookup then .abi (.returned x) :: rs else rs

private theorem lookup (rs : List Answer) (xs : List Action) (ts : List DSL.Ty)
    (ys : List DSL.Expr) (c : DSL.Context) (f t : DSL.Expr) (a b : Nat)
    (addr : f.output .address {c with responses := []} = some a)
    (ready : DSL.wireArgs {c with responses := []} registry.inputs [t] = some [b])
    (width : x < 2^160) :
    run c (live (.abi (.returned x) :: rs)) (Term.request f registry [t] :: xs) ts ys =
      run c (live rs [.call (.abi a 0 registry [b] .abi .closed) (.abi (.returned x))] [x]) xs ts ys := by
  let init := live (.abi (.returned x) :: rs)
  have step : Execution.step c init (Term.request f registry [t]) =
      init.invoke c.static (.abi a 0 registry [b] .abi .closed) := by
    change (do
      let some to := f.output .address {c with responses := []} | return init.fail
      let some vs := DSL.wireArgs {c with responses := []} registry.inputs [t] | return init.fail
      init.invoke c.static (.abi to 0 registry vs .abi .closed)) = _
    rw [addr,ready]
  rw [run_cons,step]
  simp [init,Execution.invoke,Invocation.amount,registry,DSL.Ty.fits,width,live,-Nat.reducePow]

private theorem addressArg {t : DSL.Expr} {n : Nat} (value : t.eval c = some n)
    (width : n < 2^160) : t.output .address c = some n := by
  simp [DSL.Expr.output,value,DSL.Ty.fits,width,-Nat.reducePow]

private theorem erase {n : Nat} {xs : List Action} (len : c.args.length = n)
    (skip : ∀ a ∈ xs.filter (fun a => !totalCheck n a), Skip c vs a) :
    ∀ a ∈ xs, Skip c vs a :=
  skipFilter (fun a h => skipTotal len (by simpa using h)) skip

/-- Execute all checks and consume exactly the registry response (if present).
    All subsequent answers and the original state are left for the suffix. -/
theorem Arguments.pricing (a : Arguments p r d) (binding : Shape p r e front)
    (scope : bounded r = true) (s : DSL.State) (static : Bool) (x : Nat)
    (direct : r.lookup = false → x = r.target d)
    (factory : r.lookup = true → s (.scalar "factory") < 2^160)
    (width : x < 2^160) (ok : passesAt d x r.shared) (rs : List Answer) :
    p.execute (.named r.reader.name) (ambient d) (context r d s static) (answers r x rs) =
      run (entry r d s static) (live rs (history r d s x) (replies r x))
        (r.suffix (peer r)) [.uint] [result r] := by
  let c := entry r d s static
  have len : c.args.length = e.inputs.length := by
    change (order r d).args.length = e.inputs.length
    rw [words,ServiceRoute.values_length,binding.types]
    rfl
  obtain ⟨_,last,selected,_,_,target⟩ := a.operands s static x direct []
  simp only [List.append_nil] at last selected
  obtain ⟨early,late⟩ := Bool.and_eq_true_iff.mp scope
  obtain ⟨rest,schedule,tests⟩ := binding.guards
  rw [List.append_assoc] at schedule
  obtain ⟨pre,post,frontEq,before,after⟩ := List.filter_eq_append_iff.mp schedule
  have first : ∀ b ∈ pre, Skip c [] b := by
    apply erase len
    rw [before]
    exact earlySkip early a.guards
  have next : ∀ b ∈ rest, Skip c (replies r x) b := by
    apply skipFilter (f := fun b => !(r.lookup && b == Term.check (.response 0)))
    · intro b discard
      simp at discard
      rw [discard.2]
      exact skipCheck (expr := .response 0) (by simp [DSL.Expr.eval,replies,discard.1])
    · rw [tests]
      exact lateSkip late ok selected
  rw [a.agree binding]
  change run c (live (answers r x rs)) (front ++ _) _ _ = _
  rw [frontEq,List.append_assoc,skipAll first]
  cases find : r.lookup with
  | false =>
    simp only [find,Bool.false_eq_true,↓reduceIte,List.nil_append] at after
    have skip : ∀ b ∈ post, Skip c (replies r x) b := erase len (after.symm ▸ next)
    have eq := skipAll skip rs [] (r.suffix (peer r)) [.uint] [result r]
    simpa only [answers,history,replies,find,Bool.false_eq_true,↓reduceIte] using eq
  | true =>
    simp only [find,↓reduceIte,List.singleton_append] at after
    obtain ⟨quiet,tail,postEq,totals,_,kept⟩ := List.filter_eq_cons_iff.mp after
    have silent : ∀ b ∈ quiet, Skip c [] b := fun b mem =>
      skipTotal len (by simpa using totals b mem)
    have skip : ∀ b ∈ tail, Skip c (replies r x) b := erase len (kept.symm ▸ next)
    have addr : (DSL.Expr.scalar "factory").output .address {c with responses := []} =
        some (s (.scalar "factory")) := addressArg rfl (factory find)
    have arg0 := addressArg (c := {c with responses := []}) (t := Route.Build.last r.order) last target
    have ready : DSL.wireArgs {c with responses := []} registry.inputs [Route.Build.last r.order] =
        some [r.target d] := by simp [registry,DSL.wireArgs,arg0]
    rw [postEq,List.append_assoc,skipAll silent,List.cons_append,answers,ite_eq_left find,request,
      lookup _ _ _ _ _ _ _ _ _ addr ready width]
    simp only [history,replies,find,↓reduceIte] at skip ⊢
    exact skipAll skip ..

open ServiceRoutes (Sites Settlements)

structure Pricing (raw : List Nat) (deps : Imports) (code : EVM.Bytes)
    (q : Bucket.Plan) (ts : Targets) (receiver : Nat) (hs : List Header) (rs : List Decoder)
    (hops : List Hop) (find : Nat) (sites : Sites) (query collect : Nat)
    (settlements : Settlements) (gas : Nat) : Prop extends
    Certificate raw deps code q ts receiver hs rs hops find sites query collect settlements gas where
  reduction : ∀ {p}, Translation raw deps p → ∀ r ∈ hops,
    ∀ {d}, Arguments p r d → ∀ (s : DSL.State) (static : Bool) (x : Nat),
    (r.lookup = false → x = r.target d) →
    (r.lookup = true → s (.scalar "factory") < 2^160) →
    x < 2^160 → passesAt d x r.shared → ∀ rs,
    p.execute (.named r.reader.name) (ambient d) (context r d s static) (answers r x rs) =
      run (entry r d s static) (live rs (history r d s x) (replies r x))
        (r.suffix (peer r)) [.uint] [result r]

theorem Certificate.pricing {raw deps code q ts receiver hs rs hops find sites query collect settlements gas}
    (cert : Certificate raw deps code q ts receiver hs rs hops find sites query collect settlements gas)
    (bounds : hops.all bounded = true) :
    Pricing raw deps code q ts receiver hs rs hops find sites query collect settlements gas := by
  refine ⟨cert,?_⟩
  intro p src r mem d args
  obtain ⟨_,_,binding,_⟩ := cert.entries src r mem
  exact args.pricing binding (List.all_eq_true.mp bounds r mem)

end FormalEVM.IR.Auto.ServiceRouteSource
