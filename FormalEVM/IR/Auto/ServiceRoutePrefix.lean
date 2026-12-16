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

/-- Stop exactly at the first optional call. The same ordered prefix is used
    for a decoded address, a bad reply and a call rejected for depth. -/
private theorem Arguments.prefix (a : Arguments p r d) (binding : Shape p r e front)
    (scope : bounded r = true) (s : DSL.State) (static : Bool) :
    ∃ tail : List Action,
      (tail.filter (fun a => !totalCheck e.inputs.length a)).filter
        (fun a => !(r.lookup && a == Term.check (.response 0))) =
          r.shared.map (Test.demand (peer r)) ∧
      ∀ rs, p.execute (.named r.reader.name) (ambient d) (context r d s static) rs =
        run (entry r d s static) (live rs)
          ((if r.lookup then [request r] else []) ++ (tail ++ r.suffix (peer r))) [.uint] [result r] := by
  let c := entry r d s static
  have len : c.args.length = e.inputs.length := by
    change (order r d).args.length = e.inputs.length
    rw [words,ServiceRoute.values_length,binding.types]
    rfl
  obtain ⟨early,_⟩ := Bool.and_eq_true_iff.mp scope
  obtain ⟨rest,schedule,tests⟩ := binding.guards
  rw [List.append_assoc] at schedule
  obtain ⟨pre,post,frontEq,before,after⟩ := List.filter_eq_append_iff.mp schedule
  have first : ∀ b ∈ pre, Skip c [] b := by
    apply erase len
    rw [before]
    exact ServiceGuardPrefix.earlySkip (words r d) early a.guards
  cases find : r.lookup with
  | false =>
    simp only [find,Bool.false_eq_true,↓reduceIte,List.nil_append] at after
    refine ⟨post,by rw [after,←find]; exact tests,?_⟩
    intro rs
    rw [a.agree binding]
    change run c (live rs) (front ++ _) _ _ = _
    rw [frontEq,List.append_assoc,skipAll first,ite_eq_right (by simp),List.nil_append]
  | true =>
    simp only [find,↓reduceIte,List.singleton_append] at after
    obtain ⟨quiet,tail,postEq,totals,_,kept⟩ := List.filter_eq_cons_iff.mp after
    have silent : ∀ b ∈ quiet, Skip c [] b := fun b mem =>
      skipTotal len (by simpa using totals b mem)
    refine ⟨tail,by rw [kept,←find]; exact tests,?_⟩
    intro rs
    rw [a.agree binding]
    change run c (live rs) (front ++ _) _ _ = _
    rw [frontEq,List.append_assoc,skipAll first,postEq,List.append_assoc,skipAll silent,
        List.cons_append,ite_eq_left rfl,List.singleton_append]

open World

theorem Arguments.failedLookup (a : Arguments p r d) (binding : Shape p r e front)
    (scope : bounded r = true) (s : DSL.State) (find : r.lookup = true)
    {factory asset : Address} (slot : s (.scalar "factory") = factory.val)
    (word : asset.val = r.target d) {ex : Exit} (bad : World.Execution.StaticRead.answer ex = none)
    (rs : List Answer) :
    p.execute (.named r.reader.name) (ambient d) (context r d s false) (Exchange.Factory.reply ex :: rs) =
      done rs [.call (Exchange.Factory.request factory asset) (Exchange.Factory.reply ex)] [] := by
  obtain ⟨tail,_,execute⟩ := a.prefix binding scope s false
  let c := entry r d s false
  obtain ⟨_,last,_,_,_,_⟩ := a.operands s false (r.target d) (fun _ => rfl) []
  rw [List.append_nil,← word] at last
  have addr : (DSL.Expr.scalar "factory").output .address {c with responses := []} =
      some factory.val := addressArg (congrArg some slot) factory.isLt
  have arg0 := addressArg (c := {c with responses := []}) (t := Route.Build.last r.order) last asset.isLt
  have ready : DSL.wireArgs {c with responses := []} registry.inputs [Route.Build.last r.order] =
      some [asset.val] := by simp [registry,DSL.wireArgs,arg0]
  let init := live (Exchange.Factory.reply ex :: rs)
  have step : DSL.Service.Execution.step c init (request r) =
      init.invoke c.static (Exchange.Factory.request factory asset) := by
    change (do
      let some to := (DSL.Expr.scalar "factory").output .address {c with responses := []} | return init.fail
      let some input := DSL.wireArgs {c with responses := []} registry.inputs [Route.Build.last r.order] | return init.fail
      init.invoke c.static (.abi to 0 registry input .abi .closed)) = _
    rw [addr,ready]
    rfl
  have resume : init.invoke c.static (Exchange.Factory.request factory asset) =
      some (Exchange.Factory.resume (live rs) factory asset ex) :=
    Exchange.Factory.replay (live rs) factory asset ex c.static
  rw [execute,ite_eq_left find,List.singleton_append,run_cons,step,resume,Exchange.Factory.resume,bad]
  exact run_stopped c rs _ [] [] .empty _ _ _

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
  obtain ⟨tail,tests,execute⟩ := a.prefix binding scope s static
  have late := (Bool.and_eq_true_iff.mp scope).2
  rw [List.filter_filter] at tests
  simp only [Bool.and_comm] at tests
  have next :
    run c (live rs (history r d s x) (replies r x)) (tail ++ r.suffix (peer r)) [.uint] [result r] =
      if passesAt d x r.shared then
        run c (live rs (history r d s x) (replies r x)) (r.suffix (peer r)) [.uint] [result r]
      else done rs (history r d s x) [] := by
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
  rw [execute]
  cases find : r.lookup with
  | false =>
    simpa only [answers,history,replies,find,Bool.false_eq_true,↓reduceIte,List.nil_append] using next
  | true =>
    have addr : (DSL.Expr.scalar "factory").output .address {c with responses := []} =
        some (s (.scalar "factory")) := addressArg rfl (factory find)
    have arg0 := addressArg (c := {c with responses := []}) (t := Route.Build.last r.order) last target
    have ready : DSL.wireArgs {c with responses := []} registry.inputs [Route.Build.last r.order] =
        some [r.target d] := by simp [registry,DSL.wireArgs,arg0]
    rw [ite_eq_left rfl,List.singleton_append,answers,ite_eq_left find,request,
      lookup _ _ _ _ _ _ _ _ _ addr ready width]
    simpa only [history,replies,find,↓reduceIte] using next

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
