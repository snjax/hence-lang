import Hence.Core.Theory.Import
import Hence.Core.Theory.Stuck

/-!
`hence_duties Pool` writes down what the source of an imported contract has to keep. The histories over a source contain only calls that
keep the invariants. If the requires allow a call that breaks one, no history shows it, although the bytecode may have it. A theorem about
such histories can be true while the contract is broken. So the invariants have to be proved from the requires and the updates alone:

* `Pool.buy.tries a c … b`: the requires of `buy` hold in `a`, and its updates lead to `b`. Nothing here says that `b` keeps an invariant;
* `Pool.rule_2`: the second invariant, about one state, or about two for `nondecreasing`;
* `Pool.buy.keeps_2`: each such call from a valid state keeps it;
* `Pool.buy.clear`: no entry is updated twice if one of the updates is an assignment;
* `Pool.buy.solved`: if a `?` in the state has a solution, it has a best one;
* `Pool.buy.inner`: nothing inside the method gets stuck: a `?` for a number with two solutions, or a state that others would see
  during a call and that breaks an invariant. This one speaks about the specification and not yet about readable states;
* `Pool.Duties`: all of these for all methods and the constructor. What is true at once is left out;
* `Pool.sure_if : Pool.Duties → Spec.Sure Pool.spec`. `Pool.sure` is the theorem of `hence_sure`, which shows the duties.
-/
namespace Hence.Core.Theory
open Lean Meta Elab Command Term
open Hence.Core.Spec (State Ctx Act Table Method Slot)

/-- One thing to prove, a definition without arguments. -/
structure Duty where
  field : Name
  name : Name

def endings : List Name := [``Spec.Method.Meets,``Spec.Clashes,``Spec.Unsure,``Spec.Attempts,``Spec.Passes,``Spec.RuleKept,``Spec.RulesKept]

/-- The curves of an import, from their definitions. -/
def curvesOf (root : Name) : MetaM (Array Curve) := do
  let env ← getEnv
  let words := [`le,`ge,`lt,`gt,`eq]
  let names := env.constants.fold (init := #[]) fun out n _ => match n with
    | .str (.str r _) w => if r == root && words.contains (.mkSimple w) then out.push n else out
    | _ => out
  names.filterMapM fun n => do
    let some (.defnInfo d) := env.find? n | return none
    unless d.type.getForallBody.isProp do return none
    let arity := d.value.getNumHeadLambdas
    unless arity > 1 do return none
    return some {name := n,arity,body := d.value.getLambdaBody}

private def falsum (e : LExpr) : Bool := e.isConstOf ``False

/-- What each invariant says, with its proof, for the constructor and for the methods. -/
def ruleOf (x : Shape) (base : Array LExpr) (k : Nat) (i : Spec.Invariant) : MetaM Bool := do
  let stateT := Lean.mkConst ``Spec.State
  let name := x.root ++ .mkSimple s!"rule_{k}"
  withLocalDeclD `s stateT fun s => withLocalDeclD `t stateT fun t => do
    let mut later := false
    for first in [false,true] do
      let kept ← mkAppM ``Spec.RuleKept #[toExpr first,s,t,toExpr i.rule]
      let (said,proof) ← unfold kept base (also := endings)
      let said ← named said
      withLocalDeclD `a x.state fun a => withLocalDeclD `b x.state fun b => do
        let said := x.lifts s a (x.lifts t b said)
        if said.containsFVar s.fvarId! || said.containsFVar t.fvarId! then throwError "a part of invariant {k} has no reading"
        unless first do
          define name (← mkForallFVars #[a,b] (.sort 0)) (← mkLambdaFVars #[a,b] (Curve.fold x.curves said))
      let here := if first && said.isConstOf ``True then said else mkAppN (.const name []) #[x.view s,x.view t]
      let type := mkApp2 (.const ``Iff []) kept here
      prove (name.appendAfter (if first then "_first" else "_says")) (← mkForallFVars #[s,t] type) (← mkLambdaFVars #[s,t] (← mkExpectedTypeHint proof type))
      if first then later := said.isConstOf ``True
    return later

/-- The duties of one method, and the proof that they are enough: a function of the structure with all of them. -/
def dutiesOf (x : Shape) (name : Name) (m : Method) (kind : Kind) (base : Array LExpr) (later : Array Bool) :
    TermElabM (Array Duty × (LExpr → MetaM LExpr)) := do
  let first := kind matches .creation
  let (alone,shut,calm) := (m.body.alone,m.body.shut,m.body.calm)
  let stateT := Lean.mkConst ``Spec.State
  let viewC := Lean.mkConst (x.root ++ `view)
  let root := x.root ++ name
  let method := toExpr m
  let outs := toExpr m.outputs
  let numbers := (callNames m).1
  let holds := Lean.mkConst (x.root ++ `holds_iff)
  let same ← withLocalDeclD `t stateT fun t => withLocalDeclD `t' stateT fun t' => do
    let type := mkApp2 (.const ``Iff []) (← mkAppM ``Spec.Agree #[t,t',toExpr x.spec.tables]) (← mkEq (x.view t') (x.view t))
    mkLambdaFVars #[t,t'] (← mkExpectedTypeHint (mkApp2 (.const (x.root ++ `same_view) []) t t') type)
  let nobody := mkApp (.const ``List.nil [0]) (mkApp (.const ``Spec.Asked []) x.state)
  let empty := Lean.mkConst ``Spec.State.empty
  let meets (s c args ds ending : LExpr) := mkAppM ``Spec.Method.Meets #[viewC,x.term,toExpr first,method,s,c,args,ds,ending]
  let clashes ← mkAppM ``Spec.Clashes #[x.state,outs]
  let unsure ← mkAppM ``Spec.Unsure #[x.state,x.term,toExpr first,outs]
  let attempts (u t : LExpr) := mkAppM ``Spec.Attempts #[viewC,x.term,toExpr first,outs,u,t]
  let known (f : Name) (part : LExpr) : MetaM LExpr := do
    mkExpectedTypeHint (← mkEqRefl (toExpr true)) (← mkEq (mkApp (.const f []) part) (toExpr true))
  let body := mkApp (.const ``Spec.Method.body []) method
  let states (more : Bool) (k : LExpr → LExpr → LExpr → LExpr → TermElabM Unit) : TermElabM Unit :=
    withLocalDeclD `s stateT fun s => withLocalDeclD `t stateT fun t => withLocalDeclD `u stateT fun u =>
    withLocalDeclD `c (.const ``Spec.Ctx []) fun c => let _ := more; k s t u c
  -- the reading of one ending, as a definition with the theorem `…_says`; nothing if the ending is impossible
  let read (word : Name) (ending : LExpr → LExpr → LExpr → MetaM LExpr) (whole : Bool) : TermElabM Bool := do
    let out ← IO.mkRef false
    states whole fun s t u c => withNats numbers fun args => withLocalDeclD `did x.asked fun did => do
      let from_ := if first then empty else s
      let u' := if shut then from_ else u
      let e ← meets from_ c (← mkListLit nat args.toList) (if alone then nobody else did) (← ending from_ u' t)
      let (said,proof) ← unfold e (base ++ #[holds,same]) x.states endings
      let params := (if first then #[] else #[s]) ++ #[c] ++ args ++ (if alone then #[] else #[did]) ++ (if whole then (if shut then #[] else #[u]) ++ #[t] else #[])
      if falsum said then
        prove (root ++ word.appendAfter "_never") (← mkForallFVars params (mkNot e)) (← mkLambdaFVars params (← mkAppM ``Iff.mp #[proof]))
      else
        let said ← named said
        withLocalDeclD `a x.state fun a => withLocalDeclD `b x.state fun b => withLocalDeclD `v x.state fun v => do
          let mut said := x.lifts u v (x.lifts t b (if first then said else x.lifts s a said))
          said := said.replace fun e => if e == x.view t then some b else if e == x.view s then some a else if e == x.view u then some v else none
          for z in [s,t,u] do
            if said.containsFVar z.fvarId! then throwError "{name}: a part of a state has no reading: {unread z.fvarId! said}"
          let names := (if first then #[] else #[a]) ++ #[c] ++ args ++ (if alone then #[] else #[did]) ++ (if whole then (if shut then #[] else #[v]) ++ #[b] else #[])
          define (root ++ word) (← mkForallFVars names (.sort 0)) (← mkLambdaFVars names (Curve.fold x.curves said))
        let here := mkAppN (.const (root ++ word) []) (params.map fun e => if e == s || e == t || e == u then x.view e else e)
        let type := mkApp2 (.const ``Iff []) e here
        prove (root ++ word.appendAfter "_says") (← mkForallFVars params type) (← mkLambdaFVars params (← mkExpectedTypeHint proof type))
        out.set true
    out.get
  let tried ← read `tries (fun _ u t => attempts u t) true
  let clash ← read `clash (fun _ _ _ => pure clashes) false
  let open_ ← read `unsure (fun _ _ _ => pure unsure) false
  let mut duties : Array Duty := #[]
  let own (word : String) : Duty := ⟨name.appendAfter ("_" ++ word),root ++ .mkSimple word⟩
  -- the statements
  let premises (k : LExpr → LExpr → LExpr → LExpr → Array LExpr → LExpr → MetaM Unit) : TermElabM Unit :=
    withLocalDeclD `a x.state fun a => withLocalDeclD `b x.state fun b => withLocalDeclD `u x.state fun u =>
    withLocalDeclD `c (.const ``Spec.Ctx []) fun c => withNats numbers fun args => withLocalDeclD `did x.asked fun did => k a b u c args did
  let state (word : Name) (whole : Bool) (d : Duty) (goal : LExpr → LExpr → LExpr) : TermElabM Unit :=
    premises fun a b u c args did => do
      let params := (if first then #[] else #[a]) ++ #[c] ++ args ++ (if alone then #[] else #[did]) ++ (if whole then (if shut then #[] else #[u]) ++ #[b] else #[])
      let from_ := if first then x.view empty else a
      let said := mkAppN (.const (root ++ word) []) params
      let mut type ← mkArrow said (goal (if shut then from_ else u) b)
      type ← mkArrow (← mkAppM ``Spec.Ctx.Real #[c]) type
      unless first do type ← mkArrow (mkApp (.const (x.root ++ `Valid) []) a) type
      define d.name (.sort 0) (← mkForallFVars params type)
  for (skip,k) in later.zipIdx do
    if tried && !(first && skip) then
      let d := own s!"keeps_{k+1}"
      state `tries true d fun u b => mkAppN (.const (x.root ++ .mkSimple s!"rule_{k+1}") []) #[u,b]
      duties := duties.push d
  if clash then
    let d := own "clear"
    state `clash false d fun _ _ => .const ``False []
    duties := duties.push d
  if open_ then
    let d := own "solved"
    state `unsure false d fun _ _ => .const ``False []
    duties := duties.push d
  -- a place inside
  let halts : TermElabM LExpr :=
    withLocalDeclD `s stateT fun s => withLocalDeclD `c (.const ``Spec.Ctx []) fun c => withLocalDeclD `args nats fun args =>
    withLocalDeclD `xs (mkApp (.const ``List [0]) (.const ``Spec.Act [])) fun xs => do
      let from_ := if first then empty else s
      let frame ← mkAppM ``Spec.Frame.mk #[from_,args,← mkListLit (.const ``Spec.Update []) [],← mkListLit (.const ``Spec.Log []) []]
      let mut type := mkNot (← mkAppM ``Spec.Body.Halts #[x.term,toExpr first,c,body,frame,xs])
      type ← mkArrow (← mkAppM ``Spec.Fair #[x.term,xs]) type
      type ← mkArrow (← mkAppM ``Spec.Ctx.Real #[c]) type
      unless first do type ← mkArrow (← mkAppM ``Spec.Valid #[x.term,s]) type
      mkForallFVars ((if first then #[] else #[s]) ++ #[c,args,xs]) type
  let inside ← halts
  unless calm do
    let d := own "inner"
    define d.name (.sort 0) inside
    duties := duties.push d
  let ins ← mkAppM ``Spec.flat #[mkApp (.const ``Spec.Method.inputs []) method]
  -- the end of a method, from the numbers one by one
  let part (word : Name) (exists_ whole : Bool) (ending : LExpr → LExpr → MetaM LExpr) (all : Name)
      (goal : LExpr → LExpr → MetaM LExpr) (last : LExpr → LExpr → LExpr → LExpr → LExpr → Array LExpr → LExpr → LExpr → LExpr → MetaM LExpr) : MetaM LExpr :=
    withLocalDeclD `s stateT fun s => withLocalDeclD `c (.const ``Spec.Ctx []) fun c => withLocalDeclD `args nats fun args =>
    withLocalDeclD `ds x.asked fun ds => withLocalDeclD `u stateT fun u => withLocalDeclD `t stateT fun t => do
    let from_ := if first then empty else s
    let validT ← mkAppM ``Spec.Valid #[x.term,s]
    withLocalDeclD `valid validT fun valid => do
    withLocalDeclD `real (← mkAppM ``Spec.Ctx.Real #[c]) fun real => do
    withLocalDeclD `is (← mkArrow (← mkEq (mkApp (.const ``Spec.Body.shut []) body) (toExpr true)) (← mkEq u from_)) fun is => do
      let core (u : LExpr) : MetaM LExpr := do
        let e ← ending u t
        let goal ← goal u t
        let to (ds : LExpr) : MetaM LExpr := do
          withLocalDeclD `h (← meets from_ c args ds e) fun h => do
            let q ← withLocalDeclD `vs nats fun vs => do mkLambdaFVars #[vs] (← mkArrow (← meets from_ c vs ds e) goal)
            let rows ← withLocalDeclsD (numbers.map fun n => (n,fun _ => pure nat)) fun as => do
              let list ← mkListLit nat as.toList
              withLocalDeclD `h (← meets from_ c list ds e) fun h => do
                let params := (if first then #[] else #[s]) ++ #[c] ++ as ++ (if alone then #[] else #[ds]) ++ (if whole then (if shut then #[] else #[u]) ++ #[t] else #[])
                let end_ ← if exists_ then do
                    let said ← mkAppM ``Iff.mp #[mkAppN (.const (root ++ word.appendAfter "_says") []) params,h]
                    last s u t c ds as valid real said
                  else do
                    let no := mkApp (mkAppN (.const (root ++ word.appendAfter "_never") []) params) h
                    mkFalseElim goal no
                mkLambdaFVars (as.push h) (← mkExpectedTypeHint end_ goal)
            let rows ← mkExpectedTypeHint rows (← mkAppM ``Spec.SpreadOver #[ins,q])
            mkLambdaFVars #[h] (mkApp (← mkAppOptM ``Spec.sized_spread #[ins,args,q,← mkAppM ``Spec.meets_sized #[h],rows]) h)
        if !alone then to ds else
          withLocalDeclD `h (← meets from_ c args ds e) fun h => do
            let none_ ← to nobody
            let all ← if whole then mkAppOptM all #[x.term,toExpr first,x.state,viewC,outs,u,t]
              else if word == `clash then mkAppOptM all #[x.state,outs] else mkAppOptM all #[x.term,toExpr first,x.state,outs]
            let quiet ← known ``Spec.Body.alone body
            mkLambdaFVars #[h] (← mkAppOptM ``Spec.meets_none #[x.term,toExpr first,c,x.state,viewC,from_,method,args,e,goal,quiet,all,none_,ds,h])
      let params := (if first then #[] else #[s]) ++ #[c,args,ds] ++ if whole then #[u,t] else #[]
      let given := (if first then #[] else #[valid]) ++ #[real] ++ if whole then #[is] else #[]
      if whole && shut then
        let q ← withLocalDeclD `u stateT fun u => do mkLambdaFVars #[u] (← mkArrow (← meets from_ c args ds (← ending u t)) (← goal u t))
        let proof ← mkAppOptM ``Spec.of_same #[q,none,from_,u,← known ``Spec.Body.shut body,is,← mkExpectedTypeHint (← core from_) (q.beta #[from_])]
        mkLambdaFVars (params ++ given) proof
      else mkLambdaFVars (params ++ given) (← core u)
  let false_ (_ _ : LExpr) : MetaM LExpr := return .const ``False []
  let given (s c : LExpr) (as : Array LExpr) (ds : LExpr) (more : Array LExpr) (valid real said : LExpr) : MetaM (Array LExpr) := do
    let valid ← if first then pure #[] else pure #[← mkAppM ``Spec.Model.valid #[.const (x.root ++ `model) [],valid]]
    return (if first then #[] else #[x.view s]) ++ #[c] ++ as ++ (if alone then #[] else #[ds]) ++ more ++ valid ++ #[real,said]
  let apart ← do
    let use (duty : Option LExpr) : MetaM LExpr := part `clash clash false (fun _ _ => pure clashes) ``Spec.clashes_end false_ fun s _ _ c ds as valid real said => do
      let some duty := duty | throwError "clear"
      return mkAppN duty (← given s c as ds #[] valid real said)
    if clash then withLocalDeclD `clear (.const (root ++ `clear) []) fun h => do mkLambdaFVars #[h] (← use h) else use none
  -- Without the invariants this is the only way to get stuck, see `free_method`.
  prove (root ++ `apart) (← inferType apart) apart
  -- the proof
  let finish (d : LExpr) : MetaM LExpr := do
    let field (word : String) : MetaM LExpr := do
      return mkApp (.const (x.root ++ `Duties ++ name.appendAfter ("_" ++ word)) []) d
    let inner ← if !calm then field "inner" else do
      forallTelescope inside fun ys _ => do
        let c := ys[if first then 0 else 1]!
        let frame := (← whnf (← inferType (mkAppN (← mkFreshExprMVar inside) ys))).bindingDomain!.getAppArgs
        let _ := c
        mkLambdaFVars ys (← mkAppOptM ``Spec.calm_halts #[x.term,toExpr first,frame[2]!,body,← known ``Spec.Body.calm body,frame[4]!,frame[5]!])
    let clear ← if clash then do pure (mkApp (.const (root ++ `apart) []) (← field "clear")) else pure (.const (root ++ `apart) [])
    let solved ← part `unsure open_ false (fun _ _ => pure unsure) ``Spec.unsure_end false_ fun s _ _ c ds as valid real said => do
      return mkAppN (← field "solved") (← given s c as ds #[] valid real said)
    let rules (u t : LExpr) := mkAppM ``Spec.RulesKept #[toExpr first,u,t,mkApp (.const ``Spec.invariants []) x.term]
    let keeps ← part `tries tried true attempts ``Spec.attempts_end rules fun s u t c ds as valid real said => do
      let given ← given s c as ds ((if shut then #[] else #[x.view u]) ++ #[x.view t]) valid real said
      let mut proof := Lean.mkConst ``True.intro
      for (skip,k) in later.zipIdx.reverse do
        let says := mkAppN (.const (x.root ++ .mkSimple s!"rule_{k+1}_{if first then "first" else "says"}") []) #[u,t]
        let one ← if first && skip then pure (.const ``True.intro []) else pure (mkAppN (← field s!"keeps_{k+1}") given)
        let one ← mkAppM ``Iff.mpr #[says,one]
        proof ← mkAppM ``And.intro #[one,proof]
      return proof
    let (closed,same) := (Lean.mkConst (x.root ++ `closed),Lean.mkConst (x.root ++ `same_view))
    if first then mkAppOptM ``Spec.created_safe #[x.term,x.state,viewC,closed,same,inner,clear,solved,keeps]
    else mkAppOptM ``Spec.safe_of #[x.term,x.state,viewC,method,closed,same,inner,clear,solved,keeps]
  return (duties,finish)

unsafe def specOfUnsafe (n : Name) : MetaM Core.Spec := evalConstCheck Core.Spec ``Core.Spec n
@[implemented_by specOfUnsafe] opaque specOf (n : Name) : MetaM Core.Spec

/-- See the head of this file. -/
elab "hence_duties " name:ident : command => do
  let root := (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo (mkIdentFrom name (name.getId ++ `spec))).getPrefix
  let duties ← liftTermElabM do
    let spec ← specOf (root ++ `spec)
    let x : Shape := {root,spec,fields := spec.tables.toArray.map fun t => (fieldName t.name,t),curves := ← curvesOf root}
    let base := #[`tables,`invariants,`events].map fun n => Lean.mkConst (root ++ n)
    let later ← spec.invariants.toArray.zipIdx.mapM fun (i,k) => ruleOf x base (k+1) i
    let mut rows := #[]
    let own := methodNames spec.methods
    for (n,m,kind) in #[(`create,spec.creation,Kind.creation)] ++ (own.map fun (n,m) => (n,m,Kind.method)).toArray ++
        (spec.receive.map fun m => (`receive,m,Kind.payment)).toArray do
      rows := rows.push (n,m,← withCurrHeartbeats (dutiesOf x n m kind base later))
    return (x,own,rows)
  let (x,own,rows) := duties
  let all := rows.flatMap fun (_,_,ds,_) => ds
  let full (n : Name) := mkIdent (`_root_ ++ n)
  let fields ← all.mapM fun d => `(Lean.Parser.Command.structExplicitBinder| ($(mkIdent d.field) : $(full d.name)))
  elabCommand (← `(structure $(full (root ++ `Duties)) : Prop where $[$fields:structExplicitBinder]*))
  liftTermElabM <| withLocalDeclD `d (.const (root ++ `Duties) []) fun d => do
    let find (n : Name) : MetaM LExpr := do
      let some (_,_,_,finish) := rows.find? (·.1 == n) | throwError "no method {n}"
      withCurrHeartbeats (finish d)
    let safe ← withLocalDeclD `m (.const ``Spec.Method []) fun m => do mkLambdaFVars #[m] (← mkAppM ``Spec.Method.Quiet #[x.term,m])
    let mut each ← mkAppOptM ``Spec.each_nil #[safe]
    for (n,m) in own.reverse do
      each ← mkAppOptM ``Spec.each_cons #[safe,toExpr m,none,← mkExpectedTypeHint (← find n) (safe.beta #[toExpr m]),each]
    let pay ← match x.spec.receive with
      | none => mkAppOptM ``Spec.each_none #[safe]
      | some m => mkAppOptM ``Spec.each_some #[safe,toExpr m,← mkExpectedTypeHint (← find `receive) (safe.beta #[toExpr m])]
    let enter ← mkAppOptM ``Spec.enter_safe #[x.term,Lean.mkConst (root ++ `closed),each,pay]
    let goal ← mkAppM ``Spec.Sure #[x.term]
    if let some (line,why) := x.spec.creation.body.refused.head? then throwError "line {line}: {why}"
    let silent ← mkAppOptM ``Spec.silent_all #[x.term,← mkEqRefl (toExpr true)]
    let proof ← mkAppM ``Spec.sure_all #[← find `create,enter,silent]
    prove (root ++ `sure_if) (← mkArrow (.const (root ++ `Duties) []) goal) (← mkLambdaFVars #[d] (← mkExpectedTypeHint proof goal))

end Hence.Core.Theory
