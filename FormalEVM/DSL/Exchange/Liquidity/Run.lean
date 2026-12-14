import FormalEVM.DSL.Exchange.Liquidity.Terms

namespace FormalEVM.DSL.Exchange.Full.Liquidity
open Service (Action Execution Answer Body)
open Term (demand check act request)

def Matches (a : Ambient) (s : State) (actual : Option Service.Plan) (want : Verdict) : Prop :=
  ∀ o t, (Ambient.Clean t ∧ ∃ p, actual = some p ∧ o = p.toOutcome ∧
    p.realizes contract (a.inject s) (a.inject t)) ↔ want = some (o,t)

variable {a : Ambient} {s : State}

theorem Matches.admits {c : Context} (ok : a.Valid) (pre : Ambient.Clean c.read)
    (h : Valid c.read) (sender : c.sender < 2^160) {name : String} {rs : List Answer}
    {want : Verdict} (exactly : Matches a c.read (program.execute (.named name) a c rs) want)
    (o : Service.Outcome) (t : State) :
    program.admits (.named name) a c rs o t ↔ want = some (o,t) := by
  have shape : program.base.contract = contract := rfl
  have addr : Ty.address.fits c.sender = true := decide_eq_true sender
  rw [Service.Program.admits,shape,← exactly]
  simp only [valid,ok,pre,addr,(h.inject ok).pre,true_and]

theorem Matches.absent : Matches a s none none := by simp [Matches]

theorem Matches.failed (pre : Ambient.Clean s) (trace : Trace) (reason : Failure)
    (us : List Update) : Matches a s (some ⟨⟨.failure reason,trace⟩,us⟩)
      (some (⟨.failure reason,trace⟩,s)) := by
  intro o t
  simp only [Option.some.injEq,exists_eq_left',Service.Plan.realizes,Prod.mk.injEq]
  constructor
  · rintro ⟨clean,rfl,same⟩
    exact ⟨rfl,(Ambient.inject_eq pre clean).mp same⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨pre,rfl,rfl⟩

theorem Matches.success {tr : Trace} {ns : List Nat} {us : List Update} {after : State}
    (post : ∀ t, (Ambient.Clean t ∧ Equations us (a.inject s) (a.inject t) ∧
      contract.invariant (a.inject t)) ↔ t = after) :
    Matches a s (some ⟨⟨.success ns,tr⟩,us⟩) (some (⟨.success ns,tr⟩,after)) := by
  intro o t
  simp only [Option.some.injEq,exists_eq_left',Service.Plan.realizes,Prod.mk.injEq]
  constructor
  · rintro ⟨clean,rfl,same⟩
    exact ⟨rfl,((post t).mp ⟨clean,same⟩).symm⟩
  · rintro ⟨rfl,rfl⟩
    have pair := (post _).mpr rfl
    exact ⟨pair.1,rfl,pair.2⟩

def live (rs : List Answer) (tr : Trace := []) (vs : List Nat := []) (us : List Update := []) :
    Execution := {pending := rs,trace := tr,frame := {responses := vs,updates := us}}

def run (c : Context) (f : Execution) (xs : List Action) (ts : List Ty) (ys : List Expr) :=
  (Body.finish xs ys).run ts c f

def done (rs : List Answer) (tr : Trace) (us : List Update) (why : Failure := .empty) :
    Option Service.Plan :=
  if rs.isEmpty then some ⟨⟨.failure why,tr⟩,us⟩ else none

theorem Matches.done (pre : Ambient.Clean s) (rs : List Answer) (tr : Trace)
    (us : List Update) (why : Failure) :
    Matches a s (done rs tr us why) (stop s rs tr why) := by
  cases rs
  · exact Matches.failed pre tr why us
  · exact Matches.absent

variable {c : Context} {rs : List Answer} {tr : Trace} {vs : List Nat} {us : List Update}
    {xs : List Action} {ts : List Ty} {ys : List Expr}

theorem run_cons (c : Context) (f : Execution) (x : Action) (xs : List Action) (ts : List Ty)
    (ys : List Expr) : run c f (x::xs) ts ys =
      (Execution.step c f x).bind fun g => run c g xs ts ys := by
  simp [run,Body.run,List.foldlM_cons,Option.bind_assoc]

theorem run_nil (c : Context) (f : Execution) (ts : List Ty) (ys : List Expr) :
    run c f [] ts ys = f.close c ts ys := rfl

theorem run_stopped (c : Context) (rs : List Answer) (tr : Trace) (vs : List Nat)
    (us : List Update) (e : Failure) (xs : List Action) (ts : List Ty) (ys : List Expr) :
    run c ((live rs tr vs us).fail e) xs ts ys = done rs tr us e := by
  induction xs with
  | nil => cases rs <;> rfl
  | cons x xs ih =>
    rw [run_cons]
    exact ih

theorem run_demand (p : Expr) :
    run c (live rs tr vs us) (Term.demand p :: xs) ts ys =
      if p.eval {c with responses := vs} = some 1 then run c (live rs tr vs us) xs ts ys
      else done rs tr us := by
  rw [run_cons]
  generalize h : p.eval {c with responses := vs} = v
  have success (hv : v = some 1) :
      Execution.step c (live rs tr vs us) (Term.demand p) = some (live rs tr vs us) := by
    simp [Execution.step,Term.demand,Term.act,live,Frame.step,enabled,Frame.apply,h,hv]
  have failure (hv : v ≠ some 1) :
      Execution.step c (live rs tr vs us) (Term.demand p) =
        some ((live rs tr vs us).fail .empty) := by
    simp [Execution.step,Term.demand,Term.act,live,Frame.step,enabled,Frame.apply,h]
    cases v with
    | none => simp [Execution.fail,Frame.fail]
    | some n => match n with
      | 0 => simp [Execution.fail,Frame.fail,Failure.fromNotice]
      | 1 => contradiction
      | n+2 => simp [Execution.fail,Frame.fail]
  split
  · rename_i yes
    rw [success yes]
    rfl
  · rename_i no
    rw [failure no]
    exact run_stopped ..

theorem run_check (p : Expr) :
    run c (live rs tr vs us) (Term.check p :: xs) ts ys =
      if (p.eval {c with responses := vs}).isSome then run c (live rs tr vs us) xs ts ys
      else done rs tr us := by
  rw [run_cons]
  have step : Execution.step c (live rs tr vs us) (Term.check p) =
      some (if (p.eval {c with responses := vs}).isSome then live rs tr vs us
            else (live rs tr vs us).fail .empty) := by
    by_cases q : (p.eval {c with responses := vs}).isSome = true <;>
      simp [Execution.step,Term.check,Term.act,live,Frame.step,enabled,Frame.apply,q,Execution.fail,Frame.fail]
  rw [step]
  split
  · rfl
  · exact run_stopped ..


theorem run_write {target : Expr} {change : Change} {u : Update}
    (value : let ctx := {c with responses := vs}
      (target.key ctx).bind (change.update ctx) = some u) :
    run c (live rs tr vs us) (Term.act (.write target change) :: xs) ts ys =
      if c.static then done rs tr us .staticViolation
      else run c (live rs tr vs (us ++ [u])) xs ts ys := by
  rw [run_cons]
  dsimp only at value
  have step : Execution.step c (live rs tr vs us) (Term.act (.write target change)) =
      some (if c.static then (live rs tr vs us).fail .staticViolation
        else live rs tr vs (us ++ [u])) := by
    cases st : c.static <;>
      simp only [st] at value <;>
      simp [Execution.step,Term.act,live,Frame.step,enabled,Frame.apply,st,value,
        Execution.fail,Frame.fail]
  rw [step]
  split
  · exact run_stopped ..
  · rfl

theorem run_log {name : String} {inputs : List Ty} {args : List Expr} {ns : List Nat}
    (mutable : c.static = false)
    (ready : wireArgs {c with responses := vs} inputs args = some ns) :
    run c (live rs tr vs us) (Term.event name inputs args :: xs) ts ys =
      run c (live rs (tr ++ [.log name ns]) vs us) xs ts ys := by
  rw [run_cons]
  have step : Execution.step c (live rs tr vs us) (Term.event name inputs args) =
      some (live rs (tr ++ [.log name ns]) vs us) := by
    simp only [mutable] at ready
    simp [Execution.step,Term.event,Term.act,live,Frame.step,enabled,Frame.apply,
      mutable,ready,Service.liftEffect]
  rw [step]
  rfl

theorem Matches.ask {target : Expr} {sig : Signature} {args : List Expr} {ns : List Nat}
    {address : Nat} {k : Nat → List Answer → Trace → Verdict}
    (pre : Ambient.Clean s)
    (addr : target.output .address {c with responses := vs} = some address)
    (ready : wireArgs {c with responses := vs} sig.inputs args = some ns)
    (next : ∀ n rest, sig.output.fits n = true →
      let calls := tr ++ [Service.Effect.call (.abi address 0 sig ns .abi .closed)
        (.abi (.returned n))]
      Matches a s (run c (live rest calls (vs ++ [n]) us) xs ts ys) (k n rest calls)) :
    Matches a s (run c (live rs tr vs us) (Term.request target sig args :: xs) ts ys)
      (ask s rs tr address sig ns k) := by
  rw [run_cons]
  let f := live rs tr vs us
  let ctx := {c with responses := vs}
  have step : Execution.step c f (Term.request target sig args) =
      f.invoke c.static (.abi address 0 sig ns .abi .closed) := by
    change (do
      let some t := target.output .address ctx | return f.fail
      let some vs := wireArgs ctx sig.inputs args | return f.fail
      f.invoke c.static (.abi t 0 sig vs .abi .closed)) = _
    unfold ctx
    rw [addr,ready]
  have zero : f.invoke c.static (.abi address 0 sig ns .abi .closed) =
      f.invoke false (.abi address 0 sig ns .abi .closed) := by cases c.static <;> rfl
  rw [step,zero]
  unfold f
  cases rs with
  | nil => exact Matches.absent
  | cons r rest =>
    cases r with
    | send => exact Matches.absent
    | abi r =>
      let calls := tr ++ [Service.Effect.call (.abi address 0 sig ns .abi .closed) (.abi r)]
      have failed : Matches a s
          (run c ((live rest calls vs us).fail .empty) xs ts ys) (stop s rest calls) := by
        rw [run_stopped]
        exact Matches.done pre _ _ _ _
      cases r with
      | reverted => exact failed
      | malformed => exact failed
      | returned n =>
        by_cases fit : sig.output.fits n = true
        · simp [Execution.invoke,Service.Invocation.amount,fit,live,ask]
          exact next n rest fit
        · simp [Execution.invoke,Service.Invocation.amount,fit,live,ask]
          exact failed

theorem Matches.send {eth : Expr} {amount : Nat} {k : List Answer → Trace → Verdict}
    (pre : Ambient.Clean s) (mutable : c.static = false) (addr : c.sender < 2^160)
    (ready : eth.output .uint {c with responses := vs} = some amount)
    (next : ∀ data rest,
      let calls := tr ++ [Service.Effect.call (.send c.sender amount) (.send true data)]
      Matches a s (run c (live rest calls vs us) xs ts ys) (k rest calls)) :
    Matches a s (run c (live rs tr vs us) (.send .sender eth :: xs) ts ys)
      (send s rs tr c.sender amount k) := by
  rw [run_cons]
  let f := live rs tr vs us
  let ctx := {c with responses := vs}
  have step : Execution.step c f (.send .sender eth) =
      f.invoke false (.send c.sender amount) := by
    change (do
      let some t := Expr.sender.output .address ctx | return f.fail
      let some v := eth.output .uint ctx | return f.fail
      f.invoke c.static (.send t v)) = _
    have caller : Expr.sender.output .address ctx = some c.sender := by
      simp [Expr.output,Expr.eval,Ty.fits,addr,ctx]
    rw [caller]
    unfold ctx
    rw [ready,mutable]
  rw [step]
  unfold f
  cases rs with
  | nil => exact Matches.absent
  | cons r rest =>
    cases r with
    | abi => exact Matches.absent
    | send ok data =>
      cases ok
      · let calls := tr ++ [Service.Effect.call (.send c.sender amount) (.send false data)]
        suffices Matches a s
            (run c ((live rest calls vs us).fail .empty) xs ts ys) (stop s rest calls) from this
        rw [run_stopped]
        exact Matches.done pre _ _ _ _
      · exact next data rest

end FormalEVM.DSL.Exchange.Full.Liquidity
