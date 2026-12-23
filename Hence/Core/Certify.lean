import Hence.Core.Exec.Verify
import Hence.Core.Sound.Initial
import Hence.Core.Spec.Export

/-! The outer part of a certificate. `core_runtime` certifies the code of a
contract. The commands here certify its constructor, put both parts together
and print what the resulting theorem says. scripts/core.py writes files that
consist of data and of these commands. -/
namespace Hence.Core

/-- What a verified package proves. The source is the approved text, `init` and
`P.runtime` are its bytes. -/
structure Verified (source : String) (P : Package) (init : EVM.Bytes) (need : Nat) : Prop where
  source : Spec.parse source = .ok P.spec
  guarantee : P.Guarantee init need

namespace Exec

/-- The gas that covers every path which selects no method. Only a proposal for
`Package.idle`. -/
def idleGas (p : Core.Spec) (runtime : EVM.Bytes) (fuel : Nat) : Nat :=
  [Way.brief,Way.unknown].foldl (init := 0) fun n w =>
    match exec (Code.ofBytes runtime) fuel (w.route p).start with
    | .ok ls => ls.foldl (fun n l => max n l.state.need) n
    | .error _ => n

/-- The gas of a constructor with the deposit of the code. -/
def startGas (runtime : EVM.Bytes) (ls : List Leaf) : Nat :=
  ls.foldl (fun n l => max n (max l.state.need
    (l.state.cost + EVM.Deployment.deposit runtime))) 0

end Exec

namespace Verify
open Lean Meta Elab Command Term

def fuel : Nat := 1000000

private def bytes (n : Name) : MetaM EVM.Bytes :=
  evalAs EVM.Bytes (.const ``EVM.Bytes []) (.const n [])

private def package (n : Name) : MetaM Package := evalAs Package (.const ``Package []) (.const n [])

/-- `core_idle n for spec runtime` computes a bound for calls without a method. -/
elab "core_idle " name:ident " for " spec:ident runtime:ident : command => liftTermElabM do
  let p ← evalAs Core.Spec (.const ``Core.Spec [])
    (.const (← realizeGlobalConstNoOverloadWithInfo spec) [])
  let code ← bytes (← realizeGlobalConstNoOverloadWithInfo runtime)
  discard <| define ((← getCurrNamespace) ++ name.getId) (.const ``Nat [])
    (mkNatLit (Exec.idleGas p code fuel))

/-- `core_creation c for p from init` proves `c : p.Built init c.need`. -/
elab "core_creation " name:ident " for " pkg:ident " from " init:ident : command => do
  let root := (← getCurrNamespace) ++ name.getId
  liftTermElabM do
    let pkgName ← realizeGlobalConstNoOverloadWithInfo pkg
    let initName ← realizeGlobalConstNoOverloadWithInfo init
    let pkgE := Expr.const pkgName []
    let P ← package pkgName
    let code ← bytes initName
    let id := fun (n : Name) => mkIdent (`_root_ ++ n)
    let who : Open := {method := "constructor", first := true, reason := ""}
    prepare name pkgName P
    let m := P.spec.creation
    let mE ← define (root ++ `method) (.const ``Spec.Method []) (toExpr m)
    let size := mkNatLit code.length
    -- the specification as nested cases
    withLocalDecl `inst .instImplicit (.const ``EVM.Hash []) fun inst =>
      withLocalDeclD `σ (.const ``Exec.Val []) fun σ =>
      withLocalDeclD `s (.const ``Spec.State []) fun s => do
        let c ← mkAppM ``ctx #[← mkAppM ``Exec.Val.base #[σ],← mkAppM ``Exec.Val.frame #[σ]]
        let lhs := mkAppN (.const ``Spec.Method.flow []) #[← mkAppM ``Package.spec #[pkgE],toExpr true,mE,
          s,c,mkApp3 (.const ``Exec.supplied []) mE size σ]
        let rhs ← mkFreshExprMVar (Expr.const ``Spec.Flow [])
        let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq lhs rhs)
        let mI := id (root ++ `method)
        let (left,_) ← Elab.runTactic goal.mvarId! (← `(tactic| (core_first $mI:ident; try exact rfl)))
        unless left.isEmpty do throwError "the constructor has no normal form"
        let xs := #[inst,σ,s]
        theorem_ (root ++ `flow) (← mkForallFVars xs (← mkEq lhs (← instantiateMVars rhs)))
          (← mkLambdaFVars xs goal)
    let leaves ← match Exec.exec (Exec.Code.ofBytes code) fuel {} with
      | .error e =>
        complain name {who with reason := "unsupported", goal := m!"the code cannot be followed, {e}"}
        throwErrorAt name "the constructor is not certified"
      | .ok ls => pure ls
    let need := mkNatLit (Exec.startGas P.runtime leaves)
    discard <| define (root ++ `need) (.const ``Nat []) need
    let mut open_ : Nat := 0
    let mut entries : Array Expr := #[]
    let mut names : Array Name := #[]
    for (l,j) in leaves.zipIdx do
      let who := {who with path := kindName l.kind, pc := some l.state.pc}
      if l.kind == .returned && l.data.known code != some P.runtime then
        open_ := open_+1
        complain name {who with reason := "condition", goal := "the constructor returns the bytes of the runtime"}
      if let some goal := unusual l then
        open_ := open_+1
        complain name {who with reason := "condition", goal}
      match l.lower P with
      | .error e => open_ := open_+1; complain name {who with reason := "layout", goal := e}
      | .ok low =>
        let tag := fun (s : String) => root ++ Name.mkSimple s!"{s}_{j}"
        let lE ← define (tag "leaf") (.const ``Exec.Leaf []) (toExpr l)
        let LE ← define (tag "tables") (.const ``Exec.Lowered []) (toExpr low)
        entries := entries.push (← mkAppM ``Prod.mk #[lE,LE])
        names := names.push (tag "path")
        try
          solve (tag "path") (mkAppN (.const ``Exec.Opening []) #[pkgE,mE,size,lE,LE]) (path {
            package := pkgE, spec := P.spec, leaf := tag "leaf", low := tag "tables",
            method := root ++ `method, flow := root ++ `flow, kind := l.kind, inputs := m.inputs,
            first := true, base := code.length})
        catch e => open_ := open_+1; complain name {who with reason := "condition", goal := e.toMessageData}
    if open_ > 0 then throwErrorAt name "{open_} open conditions"
    let part ← define (root ++ `part) (.const ``Exec.Part []) (← mkListLit
      (← mkAppM ``Prod #[.const ``Exec.Leaf [],.const ``Exec.Lowered []]) entries.toList)
    let checked ← mkEq (mkAppN (.const ``Package.found [])
      #[pkgE,mE,.const initName [],size,.const (root ++ `need) [],mkNatLit fuel,part]) (.const ``Bool.true [])
    prove (root ++ `checked) checked (← `(by native_decide))
    let all ← names.foldrM (init := ← `(fun _ h => nomatch h)) fun n rest =>
      `(List.forall_mem_cons.mpr ⟨$(id n),$rest⟩)
    prove root (← mkAppM ``Package.Built #[pkgE,.const initName [],.const (root ++ `need) []])
      (← `(Package.found_sound $(id (root ++ `checked)) $all))
    audit root

/-- `core_certificate c : source p init from runs born` states and proves the
theorem about a package. -/
elab "core_certificate " name:ident " : " source:ident spec:ident pkg:ident init:ident
    " from " runs:ident born:ident : command => do
  let root := (← getCurrNamespace) ++ name.getId
  let full := fun (x : TSyntax `ident) =>
    liftTermElabM do return (← realizeGlobalConstNoOverloadWithInfo x)
  let pkgN ← full pkg
  let P ← liftTermElabM (package pkgN)
  let bornN ← full born
  let need ← liftTermElabM do evalAs Nat (.const ``Nat []) (.const (bornN ++ `need) [])
  -- each bound fits a block, together with the price of the transaction
  let initN ← full init
  let code ← liftTermElabM (bytes initN)
  let prices := ("constructor",need,P.creationPrice code) ::
    P.spec.methods.map fun m => (m.canonical,(P.gas.lookup m.canonical).getD 0,Package.callPrice m)
  let prices := (prices.toArray.qsort (·.2.1 > ·.2.1)).toList.map fun (m,a,b) => (m,a+b)
  for (m,n) in prices do
    if P.block < n then
      let goal := m!"needs {n} gas with the price of the transaction, but the limit is {P.block}"
      liftTermElabM <| complain name {method := m, path := "transaction", reason := "gas", goal, needs := n}
  if prices.any (P.block < ·.2) then throwErrorAt name "the bounds do not fit the limit of a transaction"
  let fits := mkIdent (name.getId ++ `fits)
  let needI := mkIdent (`_root_ ++ bornN ++ `need)
  elabCommand (← `(theorem $fits : Package.Affordable $pkg $init $needI ∧
      Abi.static (Package.spec $pkg) = true ∧ Package.runtime $pkg ≠ [] ∧ Package.guard $pkg = none := by
    native_decide))
  elabCommand (← `(theorem $name : Verified $source $pkg $init $needI :=
    ⟨$(mkIdent (spec.getId ++ `parsed)),Package.Certificate.guarantee
      ⟨Package.Runtime.frames $runs (And.right (And.right (And.right $fits))),Package.Built.constructor $born,
        And.left $fits,And.left (And.right $fits),And.left (And.right (And.right $fits))⟩⟩))
  liftTermElabM do audit root

private def hexOf (bs : EVM.Bytes) : String :=
  let digit := fun (n : UInt8) => "0123456789abcdef".toList[n.toNat]!
  .ofList (bs.flatMap fun b => [digit (b / 16),digit (b % 16)])

/-- `core_report c` prints the statement of a certificate as JSON. Everything is
read off the type of `c`, so the driver can compare it with the files. -/
elab "core_report " name:ident : command => liftTermElabM do
  let root ← realizeGlobalConstNoOverloadWithInfo name
  let some (.thmInfo info) := (← getEnv).checked.get.find? root | throwError "{root} is not a theorem"
  let (``Verified,#[sourceE,pkgE,initE,needE]) := info.type.getAppFnArgs
    | throwError "{root} does not state that a package is verified"
  let some pkg := pkgE.constName? | throwError "{pkgE}"
  let some init := initE.constName? | throwError "{initE}"
  let P ← package pkg
  let need ← evalAs Nat (.const ``Nat []) needE
  let source ← evalAs String (.const ``String []) sourceE
  audit root
  let axioms := (← collectAxioms root).toList
  let (native,logic) := axioms.partition fun a =>
    a.components.contains `_native && a.components.contains `native_decide
  let rows := (P.spec.reverts.map fun (title,rs) => (title,(rs.map fun r =>
    (r.cause.kind,r.condition P.spec,r.line)).eraseDups))
  let entry := fun (title : String) (gas : Nat) => Json.mkObj [("signature",title),("gas",gas),("calls",(0 : Nat)),
    ("reverts",.arr (((rows.lookup title).getD []).map fun (kind,condition,line) => Json.mkObj
      [("kind",kind),("condition",condition),("line",if line = 0 then .null else toJson line)]).toArray)]
  let q := "(hashes + gas/30)"
  logInfoAt name m!"core-report {(Json.mkObj [("theorem",root.toString),("source",source),
    ("creation",hexOf (← bytes init)),("runtime",hexOf P.runtime),("blockGasLimit",P.block),
    ("constructor",entry "constructor" need),("idle",P.idle),
    ("methods",.arr (P.spec.methods.map fun m => entry m.canonical ((P.gas.lookup m.canonical).getD 0)).toArray),
    ("storage",.mkObj [("queries",q),("bound",s!"{q} * ({q} - 1) * 2^{P.layout.fieldBits} / 2^256")]),
    ("clock",P.clock.map toJson |>.getD .null),
    ("axioms",.arr (logic.map (toJson ·.toString)).toArray),
    ("native",.arr (native.map (toJson ·.toString)).toArray)]).compress}"

end Verify
end Hence.Core
