import FormalEVM.IR.Auto.ServiceSourceSteps
import FormalEVM.IR.Auto.ServiceRouteSource
import FormalEVM.IR.Auto.ServiceGuardPrefix

/-! Reduce an arbitrary, source-linked pre-pricing schedule to its effects.
    Each phase can contain interleaved total checks. The first registry
    response is available only in the second phase. -/
namespace FormalEVM.IR.Auto.ServiceRouteSource
open DSL.Service DSL.Exchange.Full.Liquidity
open ServiceReplay
open ServiceGuardPrefix (Skip skipCheck skipTotal skipAll filterDemands erase)
open ServiceRoutes (Hop Test passesAt)
open World.Execution (Snapshot)
open DSL.Exchange.Full
open scoped Classical

variable {r : Hop} {d : Snapshot} {p : Program} {e : Entry} {front : List Action}
  {s : DSL.State} {static : Bool} {x : Nat}

abbrev within := ServiceGuardPrefix.within

def bounded (r : Hop) : Bool :=
  let has := within r.endpoint.types.length
  r.reader.guards.all has && r.shared.all fun | .input g => has g | _ => true

def entry (r : Hop) (d : Snapshot) (s : DSL.State) (static : Bool) :=
  context r d ((ambient d).inject s) static

variable {c : DSL.Context} {vs : List Nat}

private theorem lateRun {gs : List Test}
    (bounds : gs.all (fun | .input g => within r.endpoint.types.length g | _ => true) = true)
    (selected : (peer r).eval {entry r d s static with responses := vs} = some x)
    (rs : List Answer) (tr : Trace) (tail : List Action) (ts : List DSL.Ty) (ys : List DSL.Expr) :
    run (entry r d s static) (live rs tr vs) (gs.map (Test.demand (peer r)) ++ tail) ts ys =
      if passesAt d x gs then run (entry r d s static) (live rs tr vs) tail ts ys
      else done rs tr [] := by
  induction gs with
  | nil => exact (ite_eq_left trivial).symm
  | cons g gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at bounds
    rw [List.map_cons,List.cons_append]
    cases g with
    | input test =>
      have eq := ServiceGuardPrefix.guardEval (g := test) (s := s) (vs := vs) (static := static)
        (words r d) bounds.1
      rw [Test.demand,show test.demand = Term.demand test.clause from rfl,run_demand,ih bounds.2]
      change test.clause.eval {entry r d s static with responses := vs} = some 1 ↔ _ at eq
      by_cases h : test.holds d <;> simp only [eq,passesAt,h,true_and,false_and,↓reduceIte]
    | nonzero | notSelf =>
      rw [Test.demand,run_demand,ih bounds.2,passesAt]
      rw [DSL.Expr.eval,selected]
      simp [DSL.Expr.eval,Term.who,entry,context,DSL.Ambient.inject,ambient]
      split <;> simp_all only [not_true_eq_false,not_false_eq_true, false_and, true_and, ↓reduceIte]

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
  exact ServiceSourceSteps.read (sig := registry) addr ready (decide_eq_true width)

private theorem addressArg {t : DSL.Expr} {n : Nat} (value : t.eval c = some n)
    (width : n < 2^160) : t.output .address c = some n := by
  simp [DSL.Expr.output,value,DSL.Ty.fits,width,-Nat.reducePow]

/-- Execute all checks and consume exactly the registry response (if present).
    All subsequent answers and the original state are left for the suffix. -/
theorem Arguments.resolution (a : Arguments p r d) (binding : Shape p r e front)
    (scope : bounded r = true) (s : DSL.State) (static : Bool) (x : Nat)
    (direct : r.lookup = false → x = r.target d)
    (factory : r.lookup = true → s (.scalar "factory") < 2^160)
    (width : x < 2^160) (rs : List Answer) :
    p.execute (.named r.reader.name) (ambient d) (context r d s static) (answers r x rs) =
      if passesAt d x r.shared then
        run (entry r d s static) (live rs (history r d s x) (replies r x))
          (r.suffix (peer r)) [.uint] [result r]
      else done rs (history r d s x) [] := by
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
    exact ServiceGuardPrefix.earlySkip (words r d) early a.guards
  have next (xs : List Action)
      (keep : xs.filter (fun a => !totalCheck e.inputs.length a) = rest) :
      run c (live rs (history r d s x) (replies r x)) (xs ++ r.suffix (peer r)) [.uint] [result r] =
        if passesAt d x r.shared then
          run c (live rs (history r d s x) (replies r x)) (r.suffix (peer r)) [.uint] [result r]
        else done rs (history r d s x) [] := by
    rw [←keep,List.filter_filter] at tests
    simp only [Bool.and_comm] at tests
    rw [filterDemands (f := fun a => !totalCheck e.inputs.length a &&
        !(r.lookup && a == Term.check (.response 0))) _ _ rs,tests]
    · exact lateRun late selected ..
    · intro b discard
      simp only [Bool.and_eq_true, Bool.not_eq_true, ne_eq, not_and] at discard
      cases h : totalCheck e.inputs.length b with
      | true => exact skipTotal len h
      | false =>
        have bad := discard (by simp [h])
        simp at bad
        rw [bad.2]
        exact skipCheck (expr := .response 0) (by simp [DSL.Expr.eval,replies,bad.1])
    · rw [tests]
      intro b m
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp m
      cases g <;> exact ⟨_,rfl⟩
  rw [a.agree binding]
  change run c (live (answers r x rs)) (front ++ _) _ _ = _
  rw [frontEq,List.append_assoc,skipAll first]
  cases find : r.lookup with
  | false =>
    simp only [find,Bool.false_eq_true,↓reduceIte,List.nil_append] at after
    simpa only [answers,history,replies,find,Bool.false_eq_true,↓reduceIte] using next post after
  | true =>
    simp only [find,↓reduceIte,List.singleton_append] at after
    obtain ⟨quiet,tail,postEq,totals,_,kept⟩ := List.filter_eq_cons_iff.mp after
    have silent : ∀ b ∈ quiet, Skip c [] b := fun b mem =>
      skipTotal len (by simpa using totals b mem)
    have addr : (DSL.Expr.scalar "factory").output .address {c with responses := []} =
        some (s (.scalar "factory")) := addressArg rfl (factory find)
    have arg0 := addressArg (c := {c with responses := []}) (t := Route.Build.last r.order) last target
    have ready : DSL.wireArgs {c with responses := []} registry.inputs [Route.Build.last r.order] =
        some [r.target d] := by simp [registry,DSL.wireArgs,arg0]
    rw [postEq,List.append_assoc,skipAll silent,List.cons_append,answers,ite_eq_left find,request,
      lookup _ _ _ _ _ _ _ _ _ addr ready width]
    simpa only [history,replies,find,↓reduceIte] using next tail kept

theorem Arguments.pricing (a : Arguments p r d) (binding : Shape p r e front)
    (scope : bounded r = true) (s : DSL.State) (static : Bool) (x : Nat)
    (direct : r.lookup = false → x = r.target d)
    (factory : r.lookup = true → s (.scalar "factory") < 2^160)
    (width : x < 2^160) (ok : passesAt d x r.shared) (rs : List Answer) :
    p.execute (.named r.reader.name) (ambient d) (context r d s static) (answers r x rs) =
      run (entry r d s static) (live rs (history r d s x) (replies r x))
        (r.suffix (peer r)) [.uint] [result r] := by
  rw [a.resolution binding scope s static x direct factory width, ite_eq_left ok]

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
