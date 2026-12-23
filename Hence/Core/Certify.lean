import Hence.Core.Exec.Verify
import Hence.Core.Exec.Example
import Hence.Core.Sound.Refused
import Hence.Core.Spec.Export
import Hence.Core.Spec.Limits

/-! The outer part of a certificate. `core_certificate` proves the guarantee of
a package. The commands here compute the bounds that no compiler has to state,
bind the guarantee to the source text and print what the resulting theorem
says. scripts/core.py writes files that consist of data and of these commands. -/
namespace Hence.Core

/-- What a verified package proves. The source is the approved text, `init` and
`P.runtime` are its bytes. `skip` are the listed reasons to revert that cannot
occur in a valid state within `P.limits`. Every state that a history reaches is one. The guarantee
speaks about every history in which foreign code runs before, between and during the calls of the
contract.
`others` are the sources and the packages of the contracts that the guarantee covers as well, for
example those that this one creates. -/
structure VerifiedOpen (source : String) (P : Package) (init : EVM.Bytes) (need : Nat)
    (skip : List (List Nat)) (others : List (String × Child)) : Prop where
  source : Spec.parse source = .ok P.spec
  guarantee : Open.Guarantee (P.alone init need ++ others.map Prod.snd)
  reasons : P.Reasons skip
  limits : ∀ me s, Open.Reached P me s → ∀ l ∈ P.limits, l.Holds s
  members : ∀ x ∈ others, Spec.parse x.1 = .ok x.2.package.spec

/-- The reasons to revert that a verified package leaves, for the constructor
and every method. Nobody can call a contract statically or a second time before
it exists. -/
def Package.remaining (P : Package) (skip : List (List Nat)) : List (List Spec.Revert) :=
  (P.entries.zip skip).zipIdx.map fun (((first,m),drop),i) =>
    (keep drop (m.reverts P.spec)).filter fun r =>
      if first then !r.cause.later
      -- `receive` takes no arguments, so its calldata always matches
      else i ≤ P.spec.methods.length || r.cause != .arguments

/-- The most calls to other contracts that one run of a block makes. Of two branches only one runs. -/
def Spec.Body.asking : Spec.Body → Nat
  | .stop | .ret _ => 0
  | .step _ _ s rest =>
    (match s with
      | .call .. | .send .. | .create .. => 1
      | _ => 0) + rest.asking
  | .branch _ _ yes no rest => max yes.asking no.asking + rest.asking
  | .inline _ _ _ _ body rest => body.asking + rest.asking

namespace Exec

private def most (f : Leaf → Nat) : Except String (List Leaf) → Nat
  | .ok ls => ls.foldl (fun n l => max n (f l)) 0
  | .error _ => 0

/-- The gas that covers every path which selects no method. -/
def idleGas (p : Core.Spec) (runtime : EVM.Bytes) (cuts : List Cut) (fuel : Nat) : Nat :=
  let gas (w : Way) := most (·.state.need) (exec ((Code.ofBytes runtime).cutting cuts) fuel (w.route p).start)
  max (gas .brief) (gas .unknown)

/-- The gas of a constructor with the deposit of the code. -/
def startGas (runtime init : EVM.Bytes) (fuel : Nat) : Nat :=
  most (fun l => max l.state.need (l.state.cost + EVM.Deployment.deposit runtime))
    (exec (Code.ofBytes init) fuel {})

end Exec

namespace Verify
open Lean Meta Elab Command Term

private def bytes (n : Name) : MetaM EVM.Bytes :=
  evalAs EVM.Bytes (.const ``EVM.Bytes []) (.const n [])

private def package (n : Name) : MetaM Package := evalAs Package (.const ``Package []) (.const n [])

private def resolve (x : Ident) : CommandElabM Name :=
  liftTermElabM (realizeGlobalConstNoOverloadWithInfo x)

/-- `core_idle n for spec runtime` computes a bound for calls without a method.
It is a proposal like every other claim of a package. -/
elab "core_idle " name:ident " for " spec:ident runtime:ident hints:(loopsFrom)? : command => do
  let (spec,runtime) := (← resolve spec,← resolve runtime)
  liftTermElabM do
    let p ← evalAs Core.Spec (.const ``Core.Spec []) (.const spec [])
    let code ← bytes runtime
    let cuts := priced p (Exec.Code.ofBytes code) (← loopsOf hints)
    discard <| define ((← getCurrNamespace) ++ name.getId) (.const ``Nat []) (mkNatLit (Exec.idleGas p code cuts fuel))

/-- `core_laws spec` is the list of the assumptions about others that this specification states and
uses. A package that takes it over has them as premises. -/
elab "core_laws " spec:ident : term => do
  let p ← evalAs Core.Spec (.const ``Core.Spec []) (.const (← realizeGlobalConstNoOverloadWithInfo spec) [])
  return toExpr (p.assumes.map (·.name)).eraseDups

/-- The premises of a certificate, in the form of `Spec.assumesJson`. -/
private def premises (P : Package) : List Json :=
  (P.spec.assumes.filter fun a => P.laws.contains a.name).map fun a =>
    Json.mkObj [("assumption",a.name),("method",a.method.canonical),("condition",a.print P.spec)]

private def owe (at_ : Syntax) (d : Debt) : CommandElabM Unit := do
  logInfoAt at_ m!"hence-open {d.json.compress}"
  logErrorAt at_ m!"{(d.method.map (· ++ ", ")).getD ""}{d.reason}: {d.goal}"

/-- What has to hold before a proof can start, and the prices of all entries. -/
private def sound (at_ : Syntax) (P : Package) (init : EVM.Bytes) (need : Nat) (contract : Option String := none) : CommandElabM Bool := do
  let fault := fun (reason goal : String) => do
    owe at_ {reason, method := none, path := "", pc := 0, goal, contract}
    return false
  unless Abi.static P.spec do
    return ← fault "unsupported" "arguments and answers of other contracts have static types, an array has no texts, and no two methods share a selector"
  unless P.sane do return ← fault "layout" "the storage layout keeps all entries apart"
  let rows := ("constructor",need,P.creationPrice init) :: P.spec.methods.map fun m =>
    (m.canonical,(P.gas.lookup m.canonical).getD 0,Package.callPrice m)
  let rows := rows ++ P.spec.receive.toList.map fun _ => ("receive()",P.bare,21000)
  let rows := (rows.toArray.qsort (·.2.1 > ·.2.1)).filter fun (_,gas,price) => P.block < gas + price
  for (m,gas,price) in rows do
    owe at_ {reason := "gas", method := m, path := "transaction", pc := 0, goal := s!"{price} + {gas} ≤ {P.block}", contract}
  return rows.isEmpty

/-- `core_member m : source spec package init` proves what a family needs to know about one of its
contracts. Conditions that stay open name this contract. -/
elab "core_member " name:ident " : " source:ident spec:ident pkg:ident init:ident hints:(loopsFrom)? : command => do
  let P ← liftTermElabM (package (← resolve pkg))
  let code ← liftTermElabM (bytes (← resolve init))
  let need := Exec.startGas P.runtime code fuel
  unless ← sound name P code need P.spec.name do return
  let part := mkIdent (name.getId ++ `proof)
  elabCommand (← `(core_member $part for $pkg from $init within $(quote need) $[$hints:loopsFrom]?))
  unless (← getEnv).contains ((← getCurrNamespace) ++ part.getId ++ `holds) do return
  elabCommand (← `(theorem $name : Member $source $(mkIdent (part.getId ++ `child)) :=
    ⟨$(mkIdent (spec.getId ++ `parsed)),$(mkIdent (part.getId ++ `holds))⟩))

/-- `core_verified c : source spec package init` proves the statement about a
package, `spec` being the result of `core_spec` for `source`. `with a b` names the other contracts
of its family, each proved by `core_member`. -/
elab "core_verified " name:ident " : " source:ident spec:ident pkg:ident init:ident hints:(loopsFrom)?
    others:(membersWith)? : command => do
  let P ← liftTermElabM (package (← resolve pkg))
  let code ← liftTermElabM (bytes (← resolve init))
  let need := Exec.startGas P.runtime code fuel
  unless ← sound name P code need do return
  let part := mkIdent (name.getId ++ `guarantee)
  let full := (← getCurrNamespace) ++ name.getId
  let members ← match others with
    | none => pure #[]
    | some x => match x with
      | `(membersWith| with $xs*) => pure xs
      | _ => throwUnsupportedSyntax
  -- a member that is still open has reported why
  for m in members do
    if (← liftTermElabM <| observing? (realizeGlobalConstNoOverloadWithInfo m)).isNone then return
  elabCommand (← `(core_certificate $part for $pkg from $init within $(quote need) $[$hints:loopsFrom]? $[$others:membersWith]?))
  unless (← getEnv).contains (full ++ `guarantee) do return
  let reasons := full ++ `guarantee ++ `reasons
  let some known := (← getEnv).find? reasons | throwErrorAt name "{reasons} is missing"
  let some skip := known.type.getAppArgs[1]? | throwErrorAt name "{known.type}"
  let skip ← liftTermElabM (evalAs (List (List Nat)) (toTypeExpr (List (List Nat))) skip)
  let parsed := mkIdent (spec.getId ++ `parsed)
  let each ← members.foldrM (init := ← `(fun _ h => nomatch h)) fun m rest => `(List.forall_mem_cons.mpr ⟨($m).source,$rest⟩)
  elabCommand (← `(theorem $name : VerifiedOpen $source $pkg $init $(quote need) $(quote skip)
      $(mkIdent (part.getId ++ `others)) := ⟨$parsed,$part,$(mkIdent (`_root_ ++ reasons)),fun _ _ h => h.limits $(mkIdent (part.getId ++ `runtime ++ `limited)),$each⟩))
  liftTermElabM (audit full)
  -- a guarantee about all histories is empty if no creation succeeds
  let some x ← P.sample code need | return
  elabCommand (← `(theorem $(mkIdent (name.getId ++ `example)) : Package.Founded $pkg $init $(quote need)
      ⟨$(quote x.args),$(quote x.value),$(quote x.time)⟩ := Package.Founded.of_check (by native_decide)))
  liftTermElabM (audit (full ++ `example))

private def hexOf (bs : EVM.Bytes) : String :=
  let digit := fun (n : UInt8) => "0123456789abcdef".toList[n.toNat]!
  .ofList (bs.flatMap fun b => [digit (b / 16),digit (b % 16)])

/-- The example of a creation that belongs to the certificate `root`, read off its type. -/
private def founded (root pkg init : Name) (need : Nat) : TermElabM Json := do
  let some (.thmInfo info) := (← getEnv).checked.get.find? (root ++ `example) | return .null
  let (``Package.Founded,#[p,i,n,x]) := info.type.getAppFnArgs | throwError "{root ++ `example} is not an example"
  unless p.constName? == some pkg && i.constName? == some init && (← evalAs Nat (.const ``Nat []) n) == need do
    throwError "{root ++ `example} is about another package"
  audit (root ++ `example)
  let x ← evalAs Sample (.const ``Sample []) x
  return .mkObj [("arguments",.arr (x.args.map toJson).toArray),("value",x.value),("time",x.time)]

/-- `core_report c` prints the statement of a certificate as JSON. Everything is
read off the type of `c`, so the driver can compare it with the files. -/
elab "core_report " name:ident : command => liftTermElabM do
  let root ← realizeGlobalConstNoOverloadWithInfo name
  let some (.thmInfo info) := (← getEnv).checked.get.find? root | throwError "{root} is not a theorem"
  let (``VerifiedOpen,#[sourceE,pkgE,initE,needE,skipE,othersE]) := info.type.getAppFnArgs
    | throwError "{root} does not state that a package is verified"
  let others ← evalAs (List (String × Child)) (← mkAppM ``List #[← mkAppM ``Prod #[.const ``String [],.const ``Child []]]) othersE
  let (some pkg,some init) := (pkgE.constName?,initE.constName?) | throwError "{info.type}"
  let P ← package pkg
  let need ← evalAs Nat (.const ``Nat []) needE
  let source ← evalAs String (.const ``String []) sourceE
  let skip ← evalAs (List (List Nat)) (toTypeExpr (List (List Nat))) skipE
  audit root
  let (native,rest) := (← collectAxioms root).toList.partition fun a =>
    a.components.contains `_native && a.components.contains `native_decide
  let mut (solved,logic) := (([] : List Name),([] : List Name))
  for a in rest do if ← Tactic.Solver.justified a then solved := a :: solved else logic := a :: logic
  let entry := fun (title : String) (gas : Nat) (body : Spec.Body) (rows : List Spec.Revert) =>
    Json.mkObj [("signature",title),("gas",gas),("calls",body.asking),("reverts",
      .arr ((rows.map fun r => (r.cause.kind,r.condition P.spec,r.line)).eraseDups.map fun (kind,condition,line) =>
        Json.mkObj [("kind",kind),("condition",condition),
          ("line",if line = 0 then .null else toJson line)]).toArray)]
  let first :: rows := P.remaining skip | throwError "no entries"
  let q := "(hashes + gas/30)"
  let bits := others.foldl (fun n x => max n x.2.package.layout.fieldBits) P.layout.fieldBits
  let names := fun (xs : List Name) => Json.arr (xs.map fun n => toJson n.toString).toArray
  logInfoAt name m!"hence-report {(Json.mkObj [("theorem",root.toString),
    ("histories","foreign code at any point"),("source",source),
    ("creation",hexOf (← bytes init)),("runtime",hexOf P.runtime),("blockGasLimit",P.block),
    ("constructor",entry "constructor" need P.spec.creation.body first),("example",← founded root pkg init need),("idle",P.idle),
    ("methods",.arr (((P.spec.methods.map (·,false) ++ P.spec.receive.toList.map (·,true)).zip rows).map fun ((m,bare),rs) =>
      if bare then entry "receive()" P.bare m.body rs
      else entry m.canonical ((P.gas.lookup m.canonical).getD 0) m.body rs).toArray),
    ("premises",.arr ((P :: others.map (·.2.package)).flatMap premises).toArray),
    ("storage",.mkObj [("queries",q),("bound",s!"{q} * ({q} - 1) * 2^{bits} / 2^256")]),
    ("members",.arr (others.map fun (text,C) => Json.mkObj [("name",C.name),("source",text),("creation",hexOf C.init),
      ("runtime",hexOf C.package.runtime)]).toArray),
    ("clock",P.clock.map toJson |>.getD .null),
    ("axioms",names logic),("native",names native),("solvers",names solved)]).compress}"

end Verify
end Hence.Core
