import Hence.Core.Tactic.Trust
import Hence.Core.Spec.Export
import Hence.Core.Theory.Deployed
import Hence.Core.Theory.Stuck
import Hence.Core.Theory.Takes
import Hence.Core.Theory.Together
import Hence.Core.Theory.Chosen
import Hence.Core.Theory.Itself
import Hence.Core.Theory.Import
import Hence.Core.Theory.Kept
import Hence.Core.Theory.Solvent
import Hence.Core.Theory.Reached
import Hence.Core.Theory.Project
import Hence.Core.Refute.Command

/-!
Looks at the compiled theorems of a user. Lean has run code of the user's files
while it compiled them, so nothing that they say about themselves counts here.
This program loads the engine alone and takes from the compiled files only
their declarations, which the kernel checks once more. Their attributes,
notations, printers and compiled functions stay outside. Results of compiled
code are evaluated again, with functions that are compiled here from the checked
definitions, and the solvers are asked again.
-/
namespace Hence.Core.Theory.Audit
open Lean Meta

def logic : List Name := [``propext,``Classical.choice,``Quot.sound]

/-! ### The declarations -/

/-- A file of the user as Lean has compiled it. -/
structure File where
  name : Name
  imports : Array Import
  constants : Array (Name × ConstantInfo)

/-- Files that are looked at together. -/
structure Files where
  /-- The modules with the names of their declarations. -/
  modules : List (Name × Array Name)
  constants : Std.HashMap Name ConstantInfo
  /-- The name in the file for each one that `distinct` has changed. -/
  given_ : Std.HashMap Name Name := {}

/-- The name as the user has written it. -/
def Files.user (files : Files) (n : Name) : Name := privateToUserName (files.given_.getD n n)

/-- Every constant after those that it uses. The constructors of a type count as a part of it. -/
partial def sorted (files : Files) : Array Name :=
  (files.modules.forM fun (_,ns) => ns.forM go).run (({} : NameSet),#[]) |>.2.2
where
  go (n : Name) : StateM (NameSet × Array Name) Unit := do
    if (← get).1.contains n then return
    let some c := files.constants[n]? | return
    modify fun (seen,out) => (seen.insert n,out)
    for m in c.getUsedConstantsAsSet do go m
    if let .inductInfo i := c then
      for k in i.ctors do
        if let some k := files.constants[k]? then for m in k.getUsedConstantsAsSet do go m
    modify fun (seen,out) => (seen,out.push n)

/-- Two constants with one name say the same. Lean makes some theorems about a definition only when a file needs them, so two
files can have made the same one. -/
def same (a b : ConstantInfo) : Bool :=
  a.levelParams == b.levelParams && a.type == b.type && match a,b with
    | .thmInfo _,.thmInfo _ => true
    | .defnInfo x,.defnInfo y => x.value == y.value
    | .ctorInfo x,.ctorInfo y => x == y
    | .recInfo x,.recInfo y => x == y
    | .inductInfo x,.inductInfo y => x.ctors == y.ctors
    | _,_ => false

/-! ### Files that do not know each other -/

partial def renamed (new : Name → Name) (e : Expr) : Expr := e.replace fun
  | .const n us => if new n == n then none else some (.const (new n) us)
  | .proj t i b => if new t == t then none else some (.proj (new t) i (renamed new b))
  | _ => none

def renamedInfo (new : Name → Name) (c : ConstantInfo) : ConstantInfo :=
  let val (v : ConstantVal) : ConstantVal := {v with name := new v.name, type := renamed new v.type}
  let (go,all) := (renamed new,List.map new)
  match c with
  | .axiomInfo i => .axiomInfo {i with toConstantVal := val i.toConstantVal}
  | .defnInfo i => .defnInfo {i with toConstantVal := val i.toConstantVal, value := go i.value, all := all i.all}
  | .thmInfo i => .thmInfo {i with toConstantVal := val i.toConstantVal, value := go i.value, all := all i.all}
  | .opaqueInfo i => .opaqueInfo {i with toConstantVal := val i.toConstantVal, value := go i.value, all := all i.all}
  | .quotInfo i => .quotInfo {i with toConstantVal := val i.toConstantVal}
  | .inductInfo i => .inductInfo {i with toConstantVal := val i.toConstantVal, all := all i.all, ctors := all i.ctors}
  | .ctorInfo i => .ctorInfo {i with toConstantVal := val i.toConstantVal, induct := new i.induct}
  | .recInfo i => .recInfo {i with
      toConstantVal := val i.toConstantVal, all := all i.all, rules := i.rules.map fun r => {r with ctor := new r.ctor, rhs := go r.rhs}}

/-- Lean holds no two private names of one environment that look the same, although they come from two files. Here the file
becomes a part of such names. -/
def distinct (files : List File) : Files :=
  let names := files.foldl (fun s f => f.constants.foldl (fun s (n,_) => s.insert n) s) ({} : Std.HashSet Name)
  let seen := names.fold (fun s n => s.alter (privateToUserName n) fun k => some (k.getD 0 + 1)) ({} : Std.HashMap Name Nat)
  -- By the first part of the name, so that all that belongs to a definition or a type goes along.
  let root (n : Name) := (privateToUserName n).getRoot
  let twice := names.fold (fun s n => if isPrivateName n && 1 < seen.getD (privateToUserName n) 0 then s.insert (root n) else s) ({} : Std.HashSet Name)
  let new (n : Name) : Name := match privatePrefix? n with
    -- The private names of the engine keep their names, also if they begin like one that both files have made.
    | some file => if names.contains n && twice.contains (root n) then file ++ file.getPrefix.replacePrefix `_private .anonymous ++ privateToUserName n else n
    | none => n
  let files := if twice.isEmpty then files else files.map fun f => {f with constants := f.constants.map fun (n,c) => (new n,renamedInfo new c)}
  { modules := files.map fun f => (f.name,f.constants.map (·.1))
    constants := files.foldl (fun s f => f.constants.foldl (fun s (n,c) => s.insert n c) s) {}
    given_ := if twice.isEmpty then {} else names.fold (fun s n => if new n == n then s else s.insert (new n) n) {} }

/-- The result files in groups, each with all that it needs. Two files that do not import each other may use one name for two
things, and then they are looked at one after the other. -/
partial def groups (files : List File) (results : List Name) : List (List Name × List File) :=
  let find (n : Name) := files.find? (·.name == n)
  let rec below (seen : List Name) (n : Name) : List Name :=
    if seen.contains n then seen else match find n with
      | some f => f.imports.foldl (fun seen i => below seen i.module) (n :: seen)
      | none => seen
  -- What no result imports are the refutations that the search has written. Each belongs to its file.
  let needed := results.foldl below []
  let extra := files.filter (!needed.contains ·.name)
  let all := fun r => extra.foldl (fun seen f => if f.imports.any (·.module == r) then below seen f.name else seen) (below [] r)
  let join (known : Std.HashMap Name ConstantInfo) (fs : List File) :=
    fs.foldl (fun s f => f.constants.foldl (fun s (n,c) => s.insert n c) s) known
  let rec place (r : Name) (fs : List File) : List (List Name × List File × Std.HashMap Name ConstantInfo) → _
    | [] => [([r],fs,join {} fs)]
    | (rs,old,known) :: rest =>
      let new := fs.filter fun f => !old.any (·.name == f.name)
      if new.all fun f => f.constants.all fun (n,c) => known[n]?.all (same · c) then (rs ++ [r],old ++ new,join known new) :: rest
      else (rs,old,known) :: place r fs rest
  (results.foldl (fun gs r => place r ((all r).filterMap find) gs) []).map fun (rs,fs,_) => (rs,fs)

/-- The printer shows statements as they were written, `h.now.total`, if it knows abbreviations and structures. Both can be seen
in the definitions. -/
def describe (n : Name) : ConstantInfo → MetaM Unit
  | .defnInfo d => do if (d.hints matches .abbrev) then setReducibleAttribute n
  | .inductInfo {ctors := [k],numParams,..} => do
    forallTelescope (← getConstInfo k).type fun xs _ => do
      let mut fields := #[]
      for (x,i) in (xs.extract numParams xs.size).zipIdx do
        let field ← x.fvarId!.getUserName
        let some (.defnInfo d) := (← getEnv).find? (n ++ field) | return
        unless d.value.getLambdaBody == .proj n i (.bvar 0) do return
        fields := fields.push {fieldName := field, projFn := n ++ field, subobject? := none, binderInfo := ← x.fvarId!.getBinderInfo}
      unless fields.isEmpty do modifyEnv (registerStructure · {structName := n,fields})
  | _ => return

/-- The kernel adds one constant. The case analysis of a type is made here, as the compiler knows its meaning by its name. -/
def add (files : Files) (n : Name) (c : ConstantInfo) : MetaM Unit := do
  if c.isUnsafe || c.isPartial then return   -- no proof can use them
  -- The compiler takes `f._unsafe_rec` for the code of `f`. Here only this program may write one.
  if (Compiler.isUnsafeRecName? n).isSome || n.getRoot == `_hence then throwError "{n} is a name that only the compiler gives"
  if let .str t "casesOn" := n then
    if let some (.inductInfo _) := files.constants[t]? then unless (← getEnv).contains n do mkCasesOn t
  if let some old := (← getEnv).constants.find? n then
    unless same old c do throwError "{n} is declared twice, in two ways"
    return
  let decl : Declaration ← match c with
    | .defnInfo i => pure (.defnDecl i)
    | .thmInfo i => pure (.thmDecl i)
    | .axiomInfo i => pure (.axiomDecl i)
    | .opaqueInfo i => pure (.opaqueDecl i)
    | .inductInfo i =>
      let part := fun k => match files.constants[k]? with | some x => pure x | none => throwError "{n} without {k}"
      let types ← i.all.mapM fun t => do
        let x ← part t
        let .inductInfo x' := x | throwError "{t} is no type"
        return {name := t, type := x.type, ctors := ← x'.ctors.mapM fun k => return {name := k, type := (← part k).type}}
      pure (.inductDecl i.levelParams i.numParams types false)
    -- The kernel makes them with their type, which comes before them, and then they are compared.
    | .ctorInfo _ | .recInfo _ | .quotInfo _ => throwError "{n} does not come from a type"
  match (← getEnv).addDeclCore 0 0 decl none with
  | .ok env => setEnv env
  | .error why => throwError "the kernel does not accept {n}: {why.toMessageData {}}"

/-- Constructors and recursors stand in the files besides their types, and one can come first in the order. -/
def addAll (files : Files) : MetaM Unit := do
  let (late,first) := (sorted files).partition fun n => match files.constants[n]? with
    | some (.ctorInfo _) | some (.recInfo _) => true
    | _ => false
  for n in first ++ late do
    if let some c := files.constants[n]? then add files n c
  for n in first do
    if let some c := files.constants[n]? then describe n c

/-! ### What the reader sees

Lean prints neither instances nor many types, so a text can look like one statement and mean another. The text is read again here, where no
instance, notation or macro of the files exists, and compared with the statement. -/

/-- The instances that cannot make a text mean something else: the view of a source and the contracts of a common history, which the words are
checked for, and those with at most one value, such as a proof or `Decidable`. -/
def instances (files : Files) : MetaM Unit := do
  for (n,c) in files.constants.toList do
    if !c.isAxiom && (← getEnv).contains n then
      -- Lean's functions do not know every recursor, see `look`. Such a type belongs to no instance.
      let harmless ← try forallTelescopeReducing c.type fun _ t => do
          let some k := t.getAppFn.constName? | return false
          return [``Spec.Model,``Spec.Family,``Decidable].contains k || isClass (← getEnv) k && (← isProp t)
        catch _ => pure false
      if harmless then addInstance n .global (eval_prio default)

/-- The ways to print a statement, each with more than the one before. The last ones have every instance and every type. -/
def ways : List (Options → Options) :=
  let whole := fun (o : Options) => (pp.deepTerms.set o true) |> (pp.maxSteps.set · 10000000)
  let types := fun o => (((whole o).setBool `pp.coercions.types true).setBool `pp.funBinderTypes true).setBool `pp.letVarTypes true
  let numbers := fun o => (types o).setBool `pp.numericTypes true
  let analyzed := fun o => (numbers o).setBool `pp.analyze true
  -- Without `x.f`, because a file can define a word under the name that this notation prints.
  let explicit := fun o => (((types o).setBool `pp.explicit true).setBool `pp.proofs true).setBool `pp.fieldNotation false
  [whole,types,numbers,analyzed,explicit,fun o => (explicit o).setBool `pp.notation false]

/-- A statement as the reader sees it. -/
structure Shown where
  text : String
  /-- With every instance and every type, if the text alone would be read as something else. -/
  full : Option String := none
  /-- One of the two is the statement, as this program has found it. -/
  same : Bool
  deriving Inhabited

/-- A text cannot contain names that belong to one file only, or that Lean has made for a variable. Here a private name is a variable with the
name that the user has given to it. It is no instance that Lean could find by itself, so a text that hides one does not come back. -/
def readable (files : Files) (statement : Expr) (k : Expr → MetaM Shown) : MetaM Shown := do
  let hidden := statement.getUsedConstants.filter fun n => files.constants.contains n && isPrivateName n
  let hidden ← hidden.filterMapM fun n => do
    let some info := (← getEnv).find? n | return none
    -- With the levels of a universe it stays as it is.
    return if info.levelParams.isEmpty then some (n,(files.user n).eraseMacroScopes,info.type) else none
  let rec clean (known : List (Name × Expr)) (e : Expr) : Expr := match e with
    | .const n _ => (known.lookup n).getD e
    | .app f a => .app (clean known f) (clean known a)
    | .lam x d b i => .lam x.eraseMacroScopes (clean known d) (clean known b) i
    | .forallE x d b i => .forallE x.eraseMacroScopes (clean known d) (clean known b) i
    | .letE x t v b n => .letE x.eraseMacroScopes (clean known t) (clean known v) (clean known b) n
    | .mdata _ b => clean known b
    | .proj t i b => .proj t i (clean known b)
    | e => e
  withLocalDeclsDND (hidden.map fun (_,x,t) => (x,t)) fun xs => do withLCtx (← getLCtx) #[] do
    k (clean (hidden.toList.map (·.1) |>.zip xs.toList) statement)

/-- Whether this text, read again, is the statement. Two terms that Lean unfolds into one another say the same. -/
def comesBack (levels : List Name) (text : String) (statement : Expr) : MetaM Bool := do
  let .ok stx := Parser.runParserCategory (← getEnv) `term text | return false
  let go : Elab.TermElabM Bool := Elab.Term.withLevelNames levels <| Elab.Term.withoutErrToSorry do
    let e ← Elab.Term.elabTermEnsuringType stx (mkSort 0)
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasExprMVar || e.hasSyntheticSorry then return false
    withTransparency .instances <| isDefEq e statement
  -- It costs the same everywhere, and a text that takes longer counts as one that did not come back.
  withTheReader Core.Context (fun c => {c with maxHeartbeats := 400000000}) <| withOptions (synthInstance.maxHeartbeats.set · 200000) <|
    withCurrHeartbeats <| tryCatchRuntimeEx (withoutModifyingState go.run') fun _ => return false

def shownAs (files : Files) (levels : List Name) (statement : Expr) : MetaM Shown := readable files statement fun statement => do
  let mut texts := #[]
  for (way,i) in ways.zipIdx do
    let text := (← withOptions way (ppExpr statement)).pretty 110
    texts := texts.push text
    if ← comesBack levels text statement then
      return if i < 4 then {text, same := true} else {text := texts[1]!, full := some text, same := true}
  return {text := texts[1]!, full := texts[4]?, same := false}

/-- Whether each specification in `e` is one that `known` accepts, or stands for any, as a variable. `none` of these is one that a theorem
says to exist, for example, and nobody can look into its source. -/
def knownSpecs (known : Name → Bool) (e : Expr) : MetaM Bool := do
  let good ← IO.mkRef true
  Meta.forEachExpr e fun x => do
    if x.isSort || x.isForall || x.isLit then return
    unless (← try isProof x catch _ => pure true) do
      if (← try inferType x catch _ => pure x).consumeMData.isConstOf ``Core.Spec then
        match x.consumeMData.getAppFn with
        | .fvar _ | .lam .. => pure ()
        | .const n _ => unless known n do good.set false
        | _ => good.set false
  good.get

/-! ### Their grounds -/

/-- The recursors that the compiler does not know. It handles those of propositions, which leave nothing to compute.
`Environment.find?` does not know those that the kernel makes for a type inside of another one. -/
def recursor? (env : Environment) (n : Name) : Option RecursorVal := do
  let .recInfo r ← env.constants.find? n | none
  guard (!r.rules.isEmpty)
  let .inductInfo i ← env.find? n.getPrefix | none
  guard !(i.type.getForallBody.isProp)
  return r

def written (r : Name) : Name := `_hence ++ r

/-- A function that computes as the kernel does with this recursor: it looks at the constructor and takes the right side of its rule. -/
def recursion (r : RecursorVal) : MetaM DefinitionVal := do
  let value ← forallTelescope r.type fun xs result => do
    let (major,given) := (xs.back!,xs.extract 0 (r.numParams + r.numMotives + r.numMinors))
    let indices := xs.extract given.size (xs.size - 1)
    let type ← whnf (← inferType major)
    let .const t us := type.getAppFn | throwError "{r.name} is not about a type"
    let some (.inductInfo i) := (← getEnv).find? t | throwError "{t} is no type"
    let levels := r.levelParams.map Level.param
    let cases := mkConst (t ++ `casesOn) (if (← getConstInfo (t ++ `casesOn)).levelParams.length > us.length then levels.head! :: us else us)
    let motive ← mkLambdaFVars (indices.push major) result
    let arms := r.rules.toArray.map fun rule => (rule.rhs.instantiateLevelParams r.levelParams levels).beta given
    mkLambdaFVars xs (mkAppN cases (type.getAppArgs.extract 0 i.numParams ++ #[motive] ++ indices ++ #[major] ++ arms))
  return {name := written r.name, levelParams := r.levelParams, type := r.type, value, hints := .opaque, safety := .unsafe}

/-- Compiled code for the recursors in `e`, and `e` with it. These functions are unsafe, so no theorem can use them. -/
def withRecursion (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let mut (group,next) := ((#[] : Array RecursorVal),(e.getUsedConstants.filterMap (recursor? env)).toList)
  while !next.isEmpty do
    let r :: rest := next | break
    next := rest
    if env.contains (written r.name) || group.any (·.name == r.name) then continue
    group := group.push r
    next := (r.rules.flatMap fun x => (x.rhs.getUsedConstants.filterMap (recursor? env)).toList) ++ next
  let replace := fun (e : Expr) => e.replace fun
    | .const n us => if (recursor? env n).isSome then some (.const (written n) us) else none
    | _ => none
  unless group.isEmpty do
    let defs ← group.toList.mapM fun r => do let d ← recursion r; return {d with value := replace d.value, all := group.toList.map (written ·.name)}
    unchecked (.mutualDefnDecl defs)
    compileDecls (group.map (written ·.name))
  return replace e
where
  /-- With other names in it the kernel would not see that the types agree. -/
  unchecked (d : Declaration) : MetaM Unit := do
    match (← getEnv).addDeclCore 0 0 d none (doCheck := false) with
    | .ok env => setEnv env
    | .error why => throwError why.toMessageData {}

/-- The parts with an underscore in front that Lean itself gives to a definition. The compiler finds its own functions by such
names too, for example `f._boxed` for `f`, so a definition with another one could stand for a function that it is not. -/
def usual (n : Name) : Bool := n.components.all fun
  | .str _ s => !s.startsWith "_" || ["_private","_f","_unary","_mutual","_native","_refuted","_met"].contains s
  | _ => true

/-- Compiles one constant of the user, or the recursion that Lean has written for a type. -/
def compile (n : Name) : MetaM Unit := do
  unless usual n do throwError "{n} has a name like those that the compiler gives"
  if let .defnInfo d ← getConstInfo n then
    let env ← getEnv
    if d.value.getUsedConstants.any fun c => (recursor? env c).isSome then
      let name := Compiler.mkUnsafeRecName n
      withRecursion.unchecked (.defnDecl {d with name, value := ← withRecursion d.value, safety := .unsafe, hints := .opaque, all := [name]})
  compileDecls #[n]

/-- What has to be compiled for `n`, each after what it uses. The engine is compiled, up to the recursion that Lean writes for a type. -/
partial def uncompiled (env : Environment) (isMine : Name → Bool) (n : Name) : StateM (NameSet × Array Name) Unit := do
  if (← get).1.contains n then return
  modify fun (seen,out) => (seen.insert n,out)
  match env.find? n with
  | some (.ctorInfo i) => uncompiled env isMine i.induct
  | some (.inductInfo _) => if isMine n then modify fun (seen,out) => (seen,out.push n)
  | some c =>
    let some value := c.value? (allowOpaque := true) | return
    if c.isTheorem then return
    unless isMine n || isBRecOnRecursor env n || isBRecOnRecursor env n.getPrefix do return
    for m in value.getUsedConstants do uncompiled env isMine m
    modify fun (seen,out) => (seen,out.push n)
  | none => return

/-- A function of the engine behind these names whose code was not compiled from its definition. The searches have such ones,
since they are fast and prove nothing. A result that needs one says nothing about the definition, and with both a user could
prove everything. The replacements in the library of Lean belong to its compiler. `clean` are names without one. -/
partial def replaced (env : Environment) (isMine : Name → Bool) (clean : NameSet) (names : Array Name) : Except Name NameSet :=
  names.foldlM go clean
where
  go (seen : NameSet) (n : Name) : Except Name NameSet := do
    if seen.contains n then return seen
    let engine := (env.getModuleIdxFor? n).any fun i => env.header.moduleNames[i.toNat]!.getRoot == `Hence
    unless isMine n || engine do return seen
    if engine && ((Compiler.getImplementedBy? env n).isSome || isExtern env n) then throw n
    let some c := env.find? n | return seen
    if c.isTheorem then return seen
    let used := ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    used.foldlM go (seen.insert n)

/-- What the check has done already: the functions that it has compiled, and those whose code is that of their definition. -/
structure Done where
  compiled : NameSet := {}
  clean : NameSet := {}

/-- The value of `e` with functions that are compiled now. -/
def evaluate (isMine : Name → Bool) (done : IO.Ref Done) (e : Expr) : MetaM (Except String Bool) := do
  match replaced (← getEnv) isMine (← done.get).clean e.getUsedConstants with
  | .error n => return .error s!"the code of {n} is not that of its definition"
  | .ok clean => done.modify ({· with clean})
  let (_,(_,todo)) := (e.getUsedConstants.forM (uncompiled (← getEnv) isMine)).run ((← done.get).compiled,#[])
  try
    for n in todo do
      compile n
      done.modify fun d => {d with compiled := d.compiled.insert n}
  catch x => return .error (← x.toMessageData.toString)
  Tactic.Trust.again e

inductive Ground where
  | logic | native | solver | sorry
  /-- An axiom that somebody wrote down, or one of the other kinds whose check has failed, and why. -/
  | other (why : String)

/-- What an axiom is, checked now. -/
def ground (isMine : Name → Bool) (done : IO.Ref Done) (a : Name) : MetaM Ground := do
  if logic.contains a then return .logic
  if a == ``sorryAx then return .sorry
  let type := (← getConstInfo a).type
  if let some e := Tactic.Trust.computed type then
    return match ← evaluate isMine done e with
      | .ok true => .native
      | .ok false => .other "a result of compiled code that evaluates to false now"
      | .error why => .other s!"a result of compiled code that cannot be evaluated again: {why}"
  for products in [false,true] do
    if (← Tactic.Solver.decide type products).1 == .proved then return .solver
  return .other "an axiom"

/-! ### What they speak about -/

/-- A constant, also a recursor that `Environment.find?` does not know, see `recursor?`. -/
def look (env : Environment) (n : Name) : Option ConstantInfo := env.find? n <|> env.constants.find? n

/-- Everything that the types and values of these constants mention. -/
partial def closure (env : Environment) (roots : List Name) (isMine : Name → Bool) (proofs : Bool := true) : Std.HashSet Name := go {} roots
where
  go (seen : Std.HashSet Name) : List Name → Std.HashSet Name
    | [] => seen
    | n :: rest =>
      if seen.contains n then go seen rest else
      let seen := seen.insert n
      if !isMine n then go seen rest else
      match look env n with
      | none => go seen rest
      | some info =>
        let value := if info.isTheorem && !proofs then none else info.value? (allowOpaque := true)
        let used := info.type.getUsedConstants ++ (value.map (·.getUsedConstants)).getD #[]
        -- What a structure says stands in its constructor.
        let parts := match info with | .inductInfo i => i.ctors | _ => []
        go seen (used.toList ++ parts ++ rest)

/-- Where a specification comes from: the definition with the text, and which contract of the text it is. -/
structure Origin where
  spec : Name
  source : Name
  contract : String

/-- The contract that the text of this source gives. -/
def Origin.read (x : Origin) (text : String) : Except String Core.Spec := Spec.parseNamed x.contract text

/-- The sources that the files read. -/
def sources (find? : Name → Option ConstantInfo) (mine : List Name) : List Origin := mine.filterMap fun n => do
  let .thmInfo info ← find? n | none
  let (``Eq,#[_,parsed,ok]) := info.type.getAppFnArgs | none
  let (``Spec.parseNamed,#[.lit (.strVal contract),.const source _]) := parsed.getAppFnArgs | none
  let (``Except.ok,#[_,_,.const spec _]) := ok.getAppFnArgs | none
  return {spec,source,contract}

/-! ### The words of a source

`h.now.coin` shows the field `coin` only if the view is the one that `hence_import` makes. The files could bring another one with the same
names. So the engine imports the text once more, without the files, and compares.
-/

/-- What an import has made, as this program has found it. -/
structure Words where
  spec : Name
  /-- The text could be imported again. Otherwise nobody knows what the names stand for. -/
  compared : Bool := false
  /-- All names that are as the engine makes them. -/
  made : NameSet := {}
  /-- Names of the import that stand for something else in the files. -/
  others : List Name := []

/-- Private names below `root` lose the file that they come from. Every other one keeps it, since a private name of the user can look like one
of the engine. -/
def named (root n : Name) : Name := if root.isPrefixOf (privateToUserName n) then privateToUserName n else n

/-- The definitions that the engine itself makes of the text. `none` if it cannot read it. -/
def again (env : Environment) (root : Name) (x : Origin) (text : String) : IO (Option (Std.HashMap Name ConstantInfo)) := do
  let .ok spec := x.read text | return none
  let options := maxHeartbeats.set (Lean.maxRecDepth.set {} 100000) 0
  let ref ← IO.mkRef (Elab.Command.mkState env {} options)
  let context : Elab.Command.Context := {fileName := "", fileMap := default, snap? := none, cancelTk? := none}
  match ← (importText (mkIdent root) text spec .missing context ref).toBaseIO with
  | .error _ => return none
  | .ok _ =>
    let done ← ref.get
    if done.messages.hasErrors then return none
    let add := fun (s : Std.HashMap Name ConstantInfo) n c =>
      let n := named root n
      if root.isPrefixOf n then s.insert n (renamedInfo (named root) c) else s
    return some (done.env.constants.foldStage2 add {})

/-- Compares what the files say about a source with what the engine makes of it. A theorem is what its statement says, whoever has made it. -/
def compare (files : Files) (env : Environment) (x : Origin) : IO Words := do
  let spec := x.spec
  let some (.lit (.strVal text)) := (files.constants[x.source]?).bind (·.value?) | return {spec}
  let some made ← again env spec.getPrefix x text | return {spec}
  return files.constants.fold (init := {spec, compared := true}) fun w n c => match made[named spec.getPrefix n]? with
    | none => w
    | some m =>
      -- An axiom is no word. What a theorem may rest on is looked at by `ground`.
      if c.isAxiom && m.isAxiom then w else
      let c := renamedInfo (named spec.getPrefix) c
      if same c m then {w with made := w.made.insert n} else {w with others := n :: w.others}

/-- What `hence_together` has made. Each of these definitions has one form, and only that form counts, whoever has written it. Everything else below
the name of a common history is a word of the files, and the report lists it. -/
def joined (files : Files) : MetaM NameSet := do
  let mut made : NameSet := {}
  let all := files.constants.toList
  -- Proofs inside of a definition have names of their own.
  let proofs := fun (n : Name) => n :: (all.filter fun (m,c) => m.getPrefix == n && (c matches .thmInfo _)).map (·.1)
  for (n,c) in all do
    let .str root "specs" := n | continue
    let who := root ++ `Who
    let (.defnInfo cases_,some (.inductInfo kind)) := (c,files.constants[who]?) | continue
    unless c.type.isArrow && c.type.bindingDomain!.isConstOf who && c.type.bindingBody!.isConstOf ``Core.Spec do continue
    unless kind.type == .sort 1 && kind.ctors.all (files.constants[·]?.any (·.type.isConstOf who)) do continue
    let some sources ← kind.ctors.mapM (fun k => sourceOf (mkApp (.const n []) (.const k []))) <&> (·.mapM id) | continue
    made := (n :: cases_.value.getUsedConstants.toList.filter (·.getPrefix == n)).foldl .insert made
    made := ((who :: kind.ctors) ++ ["rec","casesOn","recOn","ctorIdx","noConfusion","noConfusionType"].map who.str).foldl .insert made
    let value := fun (m : Name) => match files.constants[m]? with | some (.defnInfo d) => some d | _ => none
    -- There is at most one way to decide this, and a list of all contracts differs in its order only.
    let equal := root ++ `instDecidableEqWho
    if (value equal).any fun d => d.type.getForallBody.getAppFn.isConstOf ``Decidable || d.type.isAppOf ``DecidableEq then made := (proofs equal).foldl .insert made
    let family := root ++ `isFamily
    if (value family).any fun d => d.type.isAppOf ``Spec.Family && d.type.appArg!.isConstOf n then made := (proofs family).foldl .insert made
    let models := root ++ `models
    if (value models).isSome then
      let own ← (kind.ctors.zip sources).allM fun (k,spec) => return (← sourceOf (mkApp (.const models []) (.const k [])) "model") == some (spec.getPrefix ++ `model)
      if own then made := made.insert models
    let known := fun (e : Lean.Expr) => e.getUsedConstants.all fun m => made.contains m || m == root || (`Hence.Core.Spec).isPrefixOf m && files.constants[m]?.isNone
    if (value root).any fun d => d.value.isAppOf ``Spec.Together && known d.value then made := made.insert root
    for k in kind.ctors do
      let short := root ++ k.componentsRev.head!
      if (value short).any fun d => match d.value with
          | .lam _ t body _ => t.isConstOf root && body.isAppOf ``Spec.Together.life && known body && body.getAppArgs.contains (.bvar 0) && body.appArg!.isConstOf k
          | _ => false then made := made.insert short
  -- The type says that `balanceOf` answers with this. If `balanceOf` never answers, that says nothing, so it has to be a field of the source.
  for (m,c) in all do
    if let (.str x "balances",.defnInfo d) := (m,c) then
      if (d.value.getAppArgs[2]?.any fun f => f.isConst && (x ++ `State).isPrefixOf f.constName!) &&
          c.type == mkApp2 (.const ``Spec.HasBalances []) (.const (x ++ `spec) []) (.const (x ++ `model) []) then made := (proofs m).foldl .insert made
  return made

/-- This constant of the engine gives a specification, such as the constructor or the parser. One that `hence_import` has written out needs none
of them outside of its own definition. -/
def givesSpec (env : Environment) (n : Name) : Bool := match env.find? n with
  | some c => c.type.getForallBody.getUsedConstants.contains ``Core.Spec
  | none => false

/-- Whether a statement speaks about every specification, or about some. -/
def anySpec (e : Expr) : Bool := (e.find? fun
  | .forallE _ d _ _ | .lam _ d _ _ => d.getForallBody.isConstOf ``Core.Spec
  | _ => false).isSome

/-- The texts in a statement or a definition. -/
def strings (e : Expr) : List String := (go e).run ({},[]) |>.2.2
where
  go (e : Expr) : StateM (Std.HashSet Expr × List String) Unit := do
    if (← get).1.contains e then return
    modify fun (seen,out) => (seen.insert e,out)
    match e with
    | .lit (.strVal s) => modify fun (seen,out) => (seen,s :: out)
    | .app f a => go f; go a
    | .lam _ d b _ | .forallE _ d b _ => go d; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => return

/-! ### The deployed contract -/

/-- What is missing in a statement so that it speaks about every life of a specification, or the specification and what it
says about a life. Definitions are unfolded as long as no life shows. -/
partial def aboutLives (type : Expr) : MetaM (Except String (Expr × Expr)) := do
  match type.consumeMData with
  | .forallE x d b _ =>
    match (← whnf d).getAppFnArgs with
    | (``Spec.Life,#[p]) => return .ok (p,.lam x d b .default)
    | (``Spec.Together,_) => return .error "it is about several contracts in one history, and that deployed contracts have such a history is not proved"
    | _ => return .error "it does not begin with a life of the specification"
  | t => match ← unfoldDefinition? t with
    | some t => aboutLives t.headBeta
    | none => return .error "it does not begin with a life of the specification"

/-- `name.deployed`: what the theorem `name` says about every life holds for the contract behind the certificate. Its axioms are
those of the theorem and those of the certificate, which the run that made the certificate has checked. It gives the specification of this
life. The theorem can speak about others too, and nothing is said about them. -/
def deploy (name certificate : Name) : MetaM (Except String Expr) := do
  let info ← getConstInfo name
  unless info.levelParams.isEmpty do return .error "it is about any universe"
  let (p,says) ← match ← aboutLives info.type with | .ok x => pure x | .error e => return .error e
  let verified := mkConst certificate
  let (``VerifiedOpen,#[_,P,init,need,_,others]) := (← inferType verified).getAppFnArgs
    | return .error "a package of this kind is not supported yet: the code of the contract can be replaced"
  let spec ← mkAppM ``Package.spec #[P]
  -- Both are literals. Anything else than the same text is refused before the program comes here.
  unless ← withTransparency .all (isDefEq spec p) do return .error "it is about another specification than the package"
  let traced := mkApp (mkConst ``Spec.traced) p
  let .ok (.const ``Bool.true _) := Kernel.whnf (← getEnv) {} traced
    | return .error "others can call it while it waits (`during`). To know from its storage what they did, the source has to show that every key \
        of a table is below 2^256. A key like count + 1 can be larger. Declare count as uint256 and store the number first (`let id = count + 1`, `count = id`), \
        or give count a smaller type"
  let traced := mkApp (mkConst ``Package.traced) P
  let .ok (.const ``Bool.true _) := Kernel.whnf (← getEnv) {} traced
    | return .error "the histories of the theorem do not know all calls of such a package"
  let type := mkAppN (mkConst ``Package.Obeys) #[P,init,need,others,says]
  let traced ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) (← mkEq traced (mkConst ``Bool.true))
  let proof ← mkAppOptM ``Open.Certificate.obeys #[P,init,need,others,mkConst (certificate ++ `guarantee ++ `certified),traced,says,mkConst name]
  let full := name ++ `deployed
  addDecl (.thmDecl {name := full, levelParams := [], type, value := proof})
  let known := (← collectAxioms name) ++ (← collectAxioms certificate) ++ logic
  for a in ← collectAxioms full do
    unless known.contains a do return .error s!"the last step needs {a}"
  return .ok p

/-- One thing that a gain in a statement can miss. -/
structure Missed where
  /-- `none` if the statement does not say whose gain it is by the name of a source. -/
  spec : Option Name
  /-- The field with the token, if it stands in one of the contract's own. -/
  token : Option String := none
  /-- The constructor of `Gap`, `me` for the gain at the address of the contract itself, `unread` without a source, and
      `form` for a gain whose arguments are not known. -/
  kind : String
  place : Option Spec.Gap.Place := none
  /-- What the source declares, if the call has the name of a transfer. -/
  declared : Option Spec.Signature := none
  deriving BEq

/-- One row, or one for each declaration of a transfer that is called there. -/
def Missed.of (p : Core.Spec) (spec : Name) (token : Option String) (x : Spec.Gap.Place) : List Missed :=
  let row : Missed := {spec, token, place := x, kind := match x.gap with | .call .. => "call" | .changes => "changes" | .offers _ => "offers"}
  match x.gap with
  | .call m _ =>
    let sigs := (Spec.asks p).filterMap fun a => if a.line == x.line && a.sig.name == m && !a.sig.counted && ["transfer","transferFrom"].contains m then some a.sig else none
    if sigs.isEmpty then [row] else sigs.eraseDups.map ({row with declared := some ·})
  | _ => [row]

/-- A declaration as Solidity writes it. -/
def declaration (sig : Spec.Signature) : String :=
  let outs := ",".intercalate (sig.outputs.map Spec.Slot.abi)
  sig.canonical ++ (if sig.view then " view" else "") ++ if sig.outputs.isEmpty then "" else s!" returns ({outs})"

/-- The calls of `p` that can go to `p` itself, and the payments that its own `receive` can take meanwhile. Where there is none,
`Life.never_itself` holds. -/
def ownCalls (p : Core.Spec) : List (String × Nat × String) := ((p.methods ++ p.receive.toList).flatMap fun m =>
  (m.body.requests.filterMap fun a => if (a.enters p).isEmpty then none else some (m.name,a.line,a.sig.name)) ++
  m.body.payments.filterMap fun (line,during) => if (p.taken during).isEmpty then none else some (m.name,line,"receive")).eraseDups

/-- The calls of `p` that can ask `p` itself for a view, also if its own source doesn't call the method one. -/
def ownViews (p : Core.Spec) : List (String × Nat × String) := ((p.methods ++ p.receive.toList).flatMap fun m =>
  m.body.requests.filterMap fun a => if (a.reads p).isEmpty then none else some (m.name,a.line,a.sig.name)).eraseDups

/-- The words of a history that say nothing about its calls, or that leave out the calls of the contract to itself by their definition.
`NoArbitrageBy` is none of them: it says of every caller which methods they use. -/
def onlyStates : List Name := [``Spec.Life,``Spec.Life.now,``Spec.Life.start,``Spec.Life.me,``Spec.Life.state,``Spec.Life.first,``Spec.Together,
  ``Spec.Together.life,``Spec.Together.me,``Spec.Family,``Spec.Address,``Spec.Group,``Spec.ether,
  ``Spec.Entered,``Spec.Life.others,``Spec.Life.gain,``Spec.Life.gainAfter,``Spec.Life.after,``Spec.NoArbitrage,``Spec.NoInflation]

/-- `gain` reads a call by its name and the number of its arguments. With any other number it counts 0. -/
def readAsTransfer (sig : Spec.Signature) : Bool := (Spec.flat sig.inputs).length == if sig.name == "transfer" then 2 else 3

def Missed.json (x : Missed) : Json :=
  let (method,field) := match x.place.map (·.gap) with
    | some (.call m f) => (some m,f)
    | some (.offers m) => (some m,none)
    | some .changes | none => (none,none)
  Json.mkObj [("spec",toJson (x.spec.map toString)),("token",toJson x.token),("kind",x.kind),("within",toJson (x.place.map (·.within))),
    ("line",toJson (x.place.map (·.line))),("method",toJson method),("field",toJson field),
    ("declared",toJson (x.declared.map declaration)),("view",toJson (x.declared.any (·.view))),("read",toJson (x.declared.any readAsTransfer))]

/-- **All that this gain can miss.** Every condition of the report about a gain comes from here. That an empty list is right is `Life.clear` for
a field and `Life.clear_any` for another address. Ether needs only that nobody answers at the address 0. -/
def missing (env : Environment) (sources : List Origin) (x : Sought) : MetaM (List Missed) := do
  let source := x.spec.bind fun s => sources.find? (·.spec == s)
  if !x.known then return [{spec := none, kind := "form"}]
  match x.token, source with
  | .ether, _ => return []
  | _, none => return [{spec := none, kind := "unread"}]
  | token, some from_ =>
    let spec := from_.spec
    let some (.lit (.strVal text)) := (env.find? from_.source).bind (·.value?) | return [{spec := none, kind := "unread"}]
    let .ok p := from_.read text | return [{spec := none, kind := "unread"}]
    let any := (Spec.gaps p "" [] ++ Spec.offered p).flatMap (Missed.of p spec none)
    match token with
    | .ether => return []
    | .own => return [{spec, kind := "me"}]
    | .other => return (Spec.gaps p "" []).flatMap (Missed.of p spec none)
    | .any => return any
    | .field f ks start => match p.tables.find? fun t => spec.getPrefix ++ `State ++ fieldName t.name == f with
      | some t => return ((Spec.gaps p t.name [ks]).filter fun x => !start || x.gap != .changes).flatMap (Missed.of p spec t.name)
      | none => return any

/-- **The state decides which token is meant.** For each field that can decide it, the places that write it. `specs` are the contracts that the
statement speaks of, and all their fields count if anything can decide. Where a source cannot be read, `missing` has said so. -/
def deciding (env : Environment) (sources : List Origin) (specs : List Name) (found : List (Option Name × Decides)) : List Missed :=
  let writes := fun (spec : Name) (which : Spec.Table → Bool) => match (sources.find? (·.spec == spec)).bind fun s => ((env.find? s.source).bind (·.value?)).map (s,·) with
    | some (s,.lit (.strVal text)) => match s.read text with
      | .ok p =>
        let these := p.tables.filter which
        -- A field that the source does not have is no reason to say less.
        (if these.isEmpty then p.tables else these).flatMap fun t => ((Spec.gaps p t.name []).filter (·.gap == .changes)).map fun x =>
          ({spec := some spec, token := some t.name, kind := "chosen", place := some x} : Missed)
      | .error _ => []
    | _ => []
  (found.flatMap fun (_,d) => match d with
    | .field spec f => writes spec fun t => spec.getPrefix ++ `State ++ fieldName t.name == f
    -- Where no contract writes a field, the number of the calls or their times can still decide.
    | .anything => match specs.flatMap fun spec => writes spec fun _ => true with
      | [] => [{spec := none, kind := "chosen"}]
      | places => places).eraseDups

def report (files : Files) (results : List Name) (certificate : Option Name) (read : List Words) : MetaM Json := do
  let common ← joined files
  let isMine := files.constants.contains
  let env ← getEnv
  let mine := files.constants.toList.map (·.1) |>.filter env.contains
  let home : Std.HashMap Name Name := files.modules.foldl (fun s (m,ns) => ns.foldl (·.insert · m) s) {}
  let sources := sources env.find? mine
  let (known,done) := (← IO.mkRef ({} : Std.HashMap Name Ground),← IO.mkRef ({} : Done))
  let mut rows := #[]
  let direct := mine.filter fun n => match env.find? n with
    | some info => info.getUsedConstantsAsSet.contains ``sorryAx
    | none => false
  for n in mine.toArray.qsort (·.toString < ·.toString) do
    let some (.thmInfo info) := env.find? n | continue
    let some module := home[n]? | continue
    unless results.contains module do continue
    let mut (native,solved,other,open_,logics) := (#[],#[],#[],false,0)
    let axioms ← collectAxioms n
    for a in axioms do
      let g ← match (← known.get)[a]? with
        | some g => pure g
        | none => do let g ← ground isMine done a; known.modify (·.insert a g); pure g
      match g with
      | .logic => logics := logics + 1
      | .native => native := native.push a
      | .solver => solved := solved.push a
      | .sorry => open_ := true
      | .other why => other := other.push (a,why,toString (← ppExpr (← getConstInfo a).type))
    let used := closure env [n] isMine
    -- Whatever an import has made stands in the namespace of the source, such as the relation of one method.
    let belongs := fun (spec : Name) (m : Name) => m != n && spec.getPrefix.isPrefixOf m
    let about := (sources.filter fun x => used.toList.any (belongs x.spec)).map (·.spec)
    -- What the proof uses does not matter here, only what the theorem says.
    let says := closure env info.type.getUsedConstants.toList isMine (proofs := false)
    let together := says.contains ``Spec.Together
    -- What `gain` does not see of the tokens that the statement speaks of.
    let words := says.toList.filter fun m => !isMine m && (granted env (mkConst m)).any (·.startsWith "tokens are honest")
    -- What a definition says stands in its value, and what a structure says in the type of its constructor. Proofs and axioms say nothing here.
    let content := fun (m : Name) => match env.find? m with
      | some (.thmInfo _) | some (.axiomInfo _) => []
      | some c => c.type :: (c.value? (allowOpaque := true)).toList
      | none => []
    let texts := info.type :: (says.toList.filter isMine).flatMap content
    let gains := sought env words.contains isMine texts
    -- A definition of the user can have a name that looks like one of the engine or of the compiler, and it can say anything.
    -- So no name is a reason to leave it out.
    let made := fun m => common.contains m || read.any (·.made.contains m)
    let specs := (sources.filter fun x => says.contains x.spec).map (·.spec)
    let chosen ← if !gains.isEmpty then pure (deciding env sources specs (← decided {word := words.contains, mine := isMine, made, specs} info.type)) else pure []
    let missed := ((← gains.mapM (missing env sources)).flatten ++ chosen).eraseDups.toArray.map Missed.json
    let ours := says.toArray.filter isMine
    let own := ours.filter fun m => !made m && match look env m with
      | some (.defnInfo _) | some (.inductInfo _) | some (.opaqueInfo _) => true
      -- What a theorem says can decide what a word means, for example the word that it says to exist.
      | some (.thmInfo _) => true
      | some (.axiomInfo _) => !axioms.contains m
      | _ => false
    -- What is neither made by an import nor listed: the axioms that `rests` counts, and parts of a type, whose type is listed with them.
    let parts := ours.filter fun m => !made m && match look env m with
      | some (.ctorInfo _) | some (.recInfo _) => true
      | some (.axiomInfo _) => axioms.contains m
      | _ => false
    let accounted := Json.mkObj [("all",ours.size),("made",(ours.filter made).size),("listed",own.size),("parts",parts.size)]
    let own ← own.toList.mapM fun m => return Json.mkObj [
      ("says",toJson (← (match look env m with | some (.thmInfo i) => return some (← ppExpr i.type).pretty | _ => pure none : MetaM (Option String)))),
      ("name",toString (files.user m)),("module",toString (home.getD m .anonymous)),("engine",(files.user m).getRoot == `Hence),
      ("like",toJson (([`Hence.Core.Spec,`Hence.Core.Theory,`Hence.Core].map (· ++ .mkSimple (files.user m).getString!)).find? env.contains |>.map toString))]
    -- A view that the files have made can show every field under the name of another one.
    let given := info.type :: (says.toList.filter fun m => isMine m && !made m).flatMap content
    let foreign := (read.flatMap (·.others.filter says.contains)).map files.user ++
      if given.any fun e => e.getUsedConstantsAsSet.contains ``Spec.Model.mk then [``Spec.Model] else []
    -- Whether it speaks about contracts at all, and whether each of them comes from a source.
    let contract := says.toList.any fun m => m == ``Core.Spec || (env.find? m).any (·.type.getUsedConstantsAsSet.contains ``Core.Spec)
    let named := (sources.filter fun x => says.contains x.spec).map (·.spec)
    let handmade := given.any fun e => e.getUsedConstants.any fun m => !isMine m && givesSpec env m
    let anyone := anySpec info.type
    let parsed : List (Name × Option Core.Spec) := ((about ++ named).eraseDups).map fun spec => (spec,do
      let from_ ← sources.find? (·.spec == spec)
      let some (.lit (.strVal text)) := (env.find? from_.source).bind (·.value?) | none
      (from_.read text).toOption)
    -- Whether it speaks about more than the states of a history: about calls or callers. There are many ways to say that the others do
    -- nothing, so this goes by the words that say nothing about calls, and every other word of the engine counts.
    let inEngine := fun m => ((env.getModuleIdxFor? m).bind (env.header.moduleNames[·.toNat]?)).any (`Hence.Core.Theory).isPrefixOf
    let others := (closure env info.type.getUsedConstants.toList (fun m => isMine m && !made m) (proofs := false)).toList.any fun m =>
      inEngine m && !onlyStates.contains m && !(``Spec.Model).isPrefixOf m
    -- A source that cannot be read gives no answer here.
    let toItself : Option Json := if !others then some (.arr #[]) else do
      let known ← parsed.mapM fun (spec,p) => return (spec,← p)
      return .arr (known.flatMap fun (spec,p) => (ownCalls p).map fun (inside,line,method) =>
        Json.mkObj [("spec",toString spec),("within",inside),("line",line),("method",method)]).toArray
    -- Whether it speaks about a common history. That has no call of a contract that asks a view of its own.
    let shared := says.toList.any fun m => ((env.getModuleIdxFor? m).bind (env.header.moduleNames[·.toNat]?)) == some `Hence.Core.Theory.Together
    let atItself : Option Json := if !shared then some (.arr #[]) else do
      let known ← parsed.mapM fun (spec,p) => return (spec,← p)
      return .arr (known.flatMap fun (spec,p) => (ownViews p).map fun (inside,line,method) =>
        Json.mkObj [("spec",toString spec),("within",inside),("line",line),("method",method)]).toArray
    let specs : Option Bool ← try some <$> given.allM (knownSpecs fun m => isMine m || givesSpec env m) catch _ => pure none
    -- What an import has made has no row, and nobody reads it.
    let statement : Shown ← if made n then pure {text := "", same := false} else shownAs files info.levelParams info.type
    let strings := (given.flatMap strings).eraseDups
    let waits := if !open_ then [] else (direct.filter fun m => m != n && used.contains m).map fun m =>
      Json.mkObj [("name",toString (files.user m)),("module",toString (home.getD m .anonymous))]
    -- The search adds theorems: that this one is false, or that some history meets its premises. Each has to be about the same statement and
    -- to rest on nothing else.
    let shown := fun (name : Name) (type : Expr) => do
      let some no := env.find? name | return false
      unless no.isTheorem && no.type == mkApp (mkConst ``Not) type do return false
      (← collectAxioms no.name).allM fun a => return !((← ground isMine done a) matches .sorry | .other _)
    let refuted ← shown (`_refuted ++ files.user n) info.type
    let met ← if (env.find? (`_met ++ files.user n)).isSome then shown (`_met ++ files.user n) (← Refute.emptied info.type) else pure false
    let mut deployed : List (String × Json) := []
    if let some c := certificate then unless open_ || !other.isEmpty do
      deployed := match ← deploy n c with
        | .ok p => [("deployed",true),("carries",toString p)]
        | .error why => [("deployed",false),("why",why)]
    let ready ← match ← ready env info.type with
      | some (n,says) => pure (Json.mkObj [("name",n.componentsRev.head!.toString (escape := false)),("says",says)])
      | none => pure .null
    let keeps ← if open_ then pure [] else keeps info.value
    -- That the histories of a source leave no call out, see `hence_sure`.
    let sure := match info.type with
      | .app (.const ``Spec.Sure _) (.const spec _) => if sources.any (·.spec == spec) then toJson (toString spec) else .null
      | _ => .null
    let unlocked ← if !together then pure [] else do
      let lockless ← named.filterM fun spec => return (← synthInstance? (← mkAppM ``Spec.OneCallAtATime #[mkConst spec])).isNone
      if lockless.isEmpty then pure [] else do
      let known ← gathered (parsed.filterMap fun (spec,p) => p.map fun p => (spec,p)) info.type
      lockless.mapM fun spec => do
        let (never,back) : Bool × List Json := match known with
          | none => (false,[])
          | some (members,links) =>
            let these := members.filter (·.spec == spec)
            (!these.isEmpty && these.all (neverBack members links),(these.flatMap (callsBack members links)).eraseDups)
        return Json.mkObj [("spec",toString spec),("never",never),("back",.arr back.toArray)]
    let row : List (String × Json) := [("sure",sure),("name",toString (files.user n)),("module",toString module),
      ("ready",ready),("granted",toJson (granted env info.type)),("gaps",.arr missed),
      ("statement",statement.text),("full",toJson statement.full),("same",statement.same),("made",made n),("open",open_),("refuted",refuted),("together",together),("waits",.arr waits.toArray),("uses",.arr own.toArray),("foreign",toJson (foreign.map toString)),
      ("words",accounted),("contract",contract),("named",toJson (named.map toString)),("handmade",handmade),("specs",toJson specs),("anyone",anyone),("strings",toJson strings),
      ("unclear",given.any (·.hasSorry)),("met",met),("gains",gains.length),("spoken",words.length),
      ("rests",Json.mkObj [("all",axioms.size),("logic",logics),("native",native.size),("solvers",solved.size)]),("about",toJson (about.map toString)),
      ("native",toJson (native.map toString)),("solvers",toJson (solved.map toString)),
      ("axioms",.arr (other.map fun (a,why,type) => .mkObj [("name",toString a),("why",why),("statement",type)]))]
    let heard : List (String × Json) := [("keeps",toJson keeps),("others",others),("own",toItself.getD .null),("mirrored",atItself.getD .null),("unlocked",.arr unlocked.toArray)]
    rows := rows.push (.mkObj (row ++ heard ++ deployed))
  let texts ← sources.mapM fun from_ => do
    let spec := from_.spec
    let words := (read.find? (·.spec == spec)).getD {spec}
    let compared := [("spec",toJson (toString spec)),("compared",toJson words.compared)]
    -- Without a text there is nothing to say, and scripts/core_theorem.py sees what is missing.
    let some (.lit (.strVal text)) := (env.find? from_.source).bind (·.value?) | return Json.mkObj compared
    let .ok p := from_.read text | return Json.mkObj compared
    return Json.mkObj (compared ++ [("text",.str text),("contract",.str p.name),("assumes",p.assumesJson),("version",versionOf p.name text),("names",toJson (p.name :: spoken p)),
      ("methods",toJson (p.methods.map (·.name))),("asks",.arr (p.creation.body.refused.map fun (line,why) => Json.mkObj [("line",line),("why",why)]).toArray)])
  return .mkObj [("theorems",.arr rows),("sources",.arr texts.toArray)]

/-- What the theorems say and rest on. `results` are those of the user's modules whose theorems are listed, and `certificate` is a
module that scripts/core.py wrote and checked, with `Certificate.verified`. -/
unsafe def main (modules results : List Name) (certificate : Option Name) : IO Json := do
  initSearchPath (← findSysroot)
  let files ← modules.mapM fun m => do
    let (d,_) ← readModuleData (← findOLean m)
    return {name := m, imports := d.imports, constants := d.constNames.zip d.constants : File}
  let engine := (files.flatMap (·.imports.toList)).filter (!modules.contains ·.module)
  -- For the notations of the engine. No module of the user is imported.
  enableInitializersExecution
  let more : List Import := ([`Hence.Core.Theory.Deployed] ++ certificate.toList).map ({module := ·})
  let env ← importModules (engine ++ more).toArray {} (trustLevel := 0) (loadExts := true)
  let opened : List OpenDecl := [`Hence,`Hence.Core,`Hence.Core.Spec,`Hence.Core.Theory].map fun n => .simple n []
  let deep := Lean.maxRecDepth.set {} 100000
  let context : Core.Context := {fileName := "", fileMap := default, maxHeartbeats := 0, options := deep, openDecls := opened}
  let rows ← (groups files results).mapM fun (results,files) => do
    let files := distinct files
    -- The imports do not know each other, and the rest does not wait for them.
    let words ← (sources files.constants.get? (files.constants.toList.map (·.1))).mapM fun x => IO.asTask (compare files env x)
    let check : MetaM Json := do
      addAll files
      instances files
      report files results (certificate.map fun _ => `Certificate.verified) (← words.mapM fun t => IO.ofExcept t.get)
    return (← check.run'.toIO context {env}).1
  return .arr rows.toArray

end Hence.Core.Theory.Audit
