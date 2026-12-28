import Hence.Core.Exec.Behind
import Hence.Core.Exec.Served
import Hence.Core.Exec.Succeed
import Hence.Core.Exec.Tries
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
  limits : ∀ me o, (∀ S, o = some S → ∀ s, S s → ∀ t, Open.Onward P me s t → ∀ l ∈ P.limits, l.Holds t) →
    ∀ s, Open.Since P me o s → ∀ l ∈ P.limits, l.Holds s
  members : ∀ x ∈ others, Spec.parse x.1 = .ok x.2.package.spec

/-- The reasons to revert that a verified package leaves, for the constructor
and every method. Nobody can call a contract statically or a second time before
it exists. -/
def Package.remaining (P : Package) (skip : List (List Nat)) : List (List Spec.Revert) :=
  (P.entries.zip skip).zipIdx.map fun (((first,m),drop),i) =>
    (keep drop (m.reverts P.spec)).filter fun r =>
      -- the guarantee speaks only about creations whose arguments match
      if first then !r.cause.later && !r.cause.isArguments
      -- `receive` takes no arguments, so its calldata always matches
      else i ≤ P.spec.methods.length || !r.cause.isArguments

section
open EVM (Bytes Hash)
open World hiding Bytes
open World.Execution Storage Sound

/-- The risk whose cost bounds the chance that `Package.Pledge` fails, where that statement has a bound: `likely` speaks only
about a layout without named inputs. The report of a proxy, of code that can be replaced and of a succession states a bound
only through this. -/
def Package.pledged (P : Package) : Option Risk := if P.layout.named = [] then some P.layout.risk else none

/-- What `Package.pledged` gives is the bound that `Package.Pledge.likely` proves. If that statement gets another premise, this
proof fails, and the report has to follow it. -/
theorem Package.Pledge.bounded {P : Package} {init : Bytes} {need : Nat} {Stage : Type}
    {K : Hash → List Bytes → Address → Course Stage} {first : Spec.State → Stage} {Begins : Address → State → Prop}
    {Link : Address → State → State → Prop} {Time : Nat → Prop} (h : P.Pledge init need K first Begins Link Time)
    {R : Risk} (e : P.pledged = some R) (A : Adversary) (queries gas : Nat) (alone : ∀ H, A.alone P init H ≤ queries)
    (burnt : ∀ H, A.burnt P init H ≤ gas) {domain : List Bytes} (nodup : domain.Nodup)
    (inside : ∀ H, ∀ p ∈ (A.among P init).asked H, p ∈ domain) (H : Hash) :
    Pr domain H (fun G =>
        ¬ P.Unfolds init K first Begins Link Time (H := G) need (A.order.eval G) ((A.among P init).eval G).1) ≤
      ((R.cost (queries + gas/30) : Nat) : Rat) / (2^256 : Nat) := by
  unfold Package.pledged at e
  split at e
  · next plain => cases e; exact h.likely A queries gas alone burnt plain nodup inside H
  · cases e

end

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
    -- a check of one method says nothing about such calls
    let gas ← if leftOut (hence.core.only.get (← getOptions)) "unknown selector" then pure 0 else do
      let cuts := priced p (Exec.Code.ofBytes code) (← loopsOf code hints)
      pure (Exec.idleGas p code cuts fuel)
    discard <| define ((← getCurrNamespace) ++ name.getId) (.const ``Nat []) (mkNatLit gas)

/-- `core_laws spec` is the list of the assumptions about others that this specification states and
uses. A package that takes it over has them as premises. -/
elab "core_laws " spec:ident : term => do
  let p ← evalAs Core.Spec (.const ``Core.Spec []) (.const (← realizeGlobalConstNoOverloadWithInfo spec) [])
  return toExpr (p.assumes.map (·.name)).eraseDups

/-- The premises of a certificate, in the form of `Spec.assumesJson`, with their lines in the source of the package. -/
private def premises (source : String) (P : Package) : List Json :=
  (P.spec.assumes.filter fun a => P.laws.contains a.name).map fun a =>
    Json.mkObj ([("contract",toJson P.spec.name),("assumption",toJson a.name),("method",toJson a.method.canonical),("condition",toJson (a.print P.spec))] ++
      ((Spec.assumedAt source a.name).map (("line",toJson ·))).toList)

/-- What the source says about the ether of its contract. Such a certificate rests on `Pause.keeps`. -/
private def ether (P : Package) : List Json :=
  P.spec.owes.toList.map fun o => Json.mkObj [("contract",.str P.spec.name),("line",toJson o.line),("condition",.str (o.print P.spec))]

/-- The tables that are in no storage cell, with the invariant that determines each. -/
private def computed (P : Package) : List Json :=
  P.unplaced.map fun (t,i) => Json.mkObj [("contract",.str P.spec.name),("table",.str t),("line",toJson i.line),
    ("condition",.str ((Spec.Claim.mk i.line i.rule []).print P.spec))]

private def owe (at_ : Syntax) (d : Debt) : CommandElabM Unit := do
  logInfoAt at_ m!"hence-open {d.json.compress}"
  logErrorAt at_ m!"{(d.method.map (· ++ ", ")).getD ""}{d.reason}: {d.goal}"

/-- What has to hold before a proof can start, and the prices of all entries. -/
private def sound (at_ : Syntax) (P : Package) (init : EVM.Bytes) (need : Nat) (contract : Option String := none)
    (replaceable := false) : CommandElabM Bool := do
  let fault := fun (reason goal : String) => do
    owe at_ {reason, method := none, path := "", pc := 0, goal, contract}
    return false
  unless Abi.static P.spec do
    return ← fault "unsupported" "arrays and answers of other contracts hold no texts, and no two methods share a selector"
  -- The code of such a contract hands calls on, and the other certificates do not speak about that.
  if !replaceable && P.spec.tables.any (·.name == Spec.seat) then
    return ← fault "unsupported" "a contract with upgrades cannot belong to a family or be certified without them"
  if let some (name,_) := P.places.find? fun (name,_) => P.spec.tables.all (·.name != name) then
    return ← fault "layout" s!"the storage has a place for {name}, and the source has no field like this"
  if let some m := (P.spec.creation :: P.spec.methods ++ P.spec.receive.toList).find? (!·.keyed P.spec) then
    return ← fault "layout" s!"{m.name} writes an entry, and nothing in the text of the source keeps its key within the type of the key"
  unless P.sane do return ← fault "layout" "the storage layout keeps all entries apart and has a place for every table that no invariant determines"
  -- The theorem allows an account without code there, and in the model of Cancun it answers nothing. Later forks have added
  -- precompiled contracts, and more will come, so all their numbers are left out, as in `hence build --library`.
  unless P.libraries.all (fun L => 0xFFFF < L.address && L.address < 2^160) do
    return ← fault "callee" "a library has an address of its own, above those that are kept for precompiled contracts"
  let rows := ("constructor",need,P.creationPrice init) :: (P.spec.methods.filter (!P.unbounded.contains ·.canonical)).map fun m =>
    (m.canonical,(P.gas.lookup m.canonical).getD 0,Package.callPrice m)
  let rows := rows ++ P.spec.receive.toList.map fun _ => ("receive()",P.bare,21000)
  let rows := (rows.toArray.qsort (·.2.1 > ·.2.1)).filter fun (_,gas,price) => P.block < gas + price
  for (m,gas,price) in rows do
    owe at_ {reason := "gas", method := m, path := "transaction", pc := 0, goal := s!"{price} + {gas} ≤ {P.block}", contract}
  let sizes := ("constructor",init.length + Abi.size P.spec.creation.inputs) :: P.spec.methods.map fun m => (m.canonical,4 + Abi.size m.inputs)
  let long := sizes.filter fun (_,n) => P.block < Package.floorPrice n
  for (m,n) in long do
    owe at_ {reason := "gas", method := m, path := "transaction", pc := 0, goal := s!"21000 + 40 * {n} bytes of data ≤ {P.block}", contract}
  return rows.isEmpty && long.isEmpty

/-- A library has an address that belongs to nobody else. The code tells it from the contracts of the family, see
`Open.Elsewhere`. Two libraries at one address have to be the same, or one of them is never there. -/
private def separate (at_ : Syntax) (cs : List Child) : CommandElabM Bool := do
  let rows := cs.flatMap fun C => C.package.libraries.map (C.name,·)
  let mut faults := []
  for (caller,L) in rows do
    for D in cs do
      if D.package.runtime = L.runtime then
        faults := s!"{D.name} has the same code as the library of {caller}, so nothing says that their addresses differ" :: faults
  for ((caller,L),i) in rows.zipIdx do
    for (other,M) in rows.drop (i+1) do
      if M.place = L.place ∧ M.runtime ≠ L.runtime then
        faults := s!"the libraries of {caller} and {other} have the same address and different code, so one of them is not there" :: faults
  for goal in faults.reverse do
    owe at_ {reason := "callee", method := none, path := "", pc := 0, goal}
  return faults.isEmpty

/-- An example that comes with the package. -/
syntax tryingThis := " trying " term

private def ownSample (x : TSyntax ``tryingThis) : CommandElabM Sample := match x with
  | `(tryingThis| trying $x) => liftTermElabM do
    let type : Expr := .const ``Sample []
    let e ← Term.elabTermEnsuringType x type
    Term.synthesizeSyntheticMVarsNoPostponing
    evalAs Sample type (← instantiateMVars e)
  | _ => throwUnsupportedSyntax

/-- One creation that succeeds, as the theorem `name`. A guarantee about all histories is empty if there is none,
so without an example the package is rejected. The proofs can take long, so
the search comes before them if no example is given. A package that names one was built before: if this one fails, the
proofs still say first what is wrong with the code. -/
private def exemplify (at_ : Syntax) (name : Name) (pkg init : Ident) (P : Package) (code : EVM.Bytes) (need : Nat)
    (own : Option (TSyntax ``tryingThis) := none) (contract : Option String := none) : CommandElabM (Option Sample) := do
  let own ← own.mapM ownSample
  let known := own.filter (·.founds P code need)
  let found ← match known with
    | some x => pure (some x)
    | none => P.sample code need
  let tried := if own.isSome then "Neither the given example nor any" else "None"
  let later := if own.isSome then "" else
    ". The search comes first, so nothing else of the contract was checked yet and other conditions can be open"
  let some x := found
    | do owe at_ {reason := "example", method := "constructor", path := "creation", pc := 0, contract, goal :=
        s!"no creation of {P.spec.name} that succeeds was found. {tried} of the arguments, payments and senders that were tried creates it. This does not prove that there are none, but if there are none, the theorem says nothing. Look at the conditions of the constructor and at the invariants, or give an example with --example{later}"}
         return none
  elabCommand (← `(theorem $(mkIdent name) : Package.Founded $pkg $init $(quote need)
      ⟨$(quote x.args),$(quote x.value),$(quote x.time),$(quote x.sender)⟩ := Package.Founded.of_check (by native_decide)))
  let full := (← getCurrNamespace) ++ name
  liftTermElabM (audit full)
  if P.libraries.isEmpty then return some x
  let some data ← P.sampleCall code need x | return some x
  elabCommand (← `(theorem $(mkIdent (name ++ `asked)) : Package.Asked $pkg $init $(quote need)
      ⟨$(quote x.args),$(quote x.value),$(quote x.time),$(quote x.sender)⟩ (EVM.write $(quote data.length) $(quote (EVM.read data.length data))) :=
    Package.Asked.of_check (by native_decide)))
  liftTermElabM (audit (full ++ `asked))
  return some x

/-- `core_member m : source spec package init` proves what a family needs to know about one of its
contracts. Conditions that stay open name this contract. -/
elab "core_member " name:ident " : " source:ident spec:ident pkg:ident init:ident hints:(loopsFrom)?
    helps:(helpsFrom)? own:(tryingThis)? : command => do
  let P ← liftTermElabM (package (← resolve pkg))
  let code ← liftTermElabM (bytes (← resolve init))
  let uncreated := leftOut (hence.core.only.get (← getOptions)) "constructor"
  let need := if uncreated then 0 else Exec.startGas P.runtime code Exec.startFuel
  unless ← sound name P code need P.spec.name do return
  if own.isNone && !uncreated then if (← exemplify name (name.getId ++ `example) pkg init P code need none P.spec.name).isNone then return
  let part := mkIdent (name.getId ++ `proof)
  elabCommand (← `(core_member $part for $pkg from $init within $(quote need) $[$hints:loopsFrom]? $[$helps:helpsFrom]?))
  unless (← getEnv).contains ((← getCurrNamespace) ++ part.getId ++ `holds) do return
  elabCommand (← `(theorem $name : Member $source $(mkIdent (part.getId ++ `child)) :=
    ⟨$(mkIdent (spec.getId ++ `parsed)),$(mkIdent (part.getId ++ `holds))⟩))
  if own.isSome then discard <| exemplify name (name.getId ++ `example) pkg init P code need own P.spec.name

/-- `name.onTime` says which reasons need a block time before a moment that the contract remembers. `reasons` is the
theorem about those that cannot occur at all. Without the first theorem there are none. -/
private def timely (name : Ident) (full reasons : Name) (pkg : TSyntax `term) : CommandElabM Unit := do
  let some known := (← getEnv).find? (reasons ++ `onTime) | return
  let some late := known.type.getAppArgs[1]? | throwErrorAt name "{known.type}"
  let late ← liftTermElabM (evalAs (List (List Nat)) (toTypeExpr (List (List Nat))) late)
  elabCommand (← `(theorem $(mkIdent (name.getId ++ `onTime)) : Package.OnTime $pkg $(quote late) := $(mkIdent (`_root_ ++ reasons ++ `onTime))))
  liftTermElabM (audit (full ++ `onTime))

/-- `core_verified c : source spec package init` proves the statement about a
package, `spec` being the result of `core_spec` for `source`. `with a b` names the other contracts
of its family, each proved by `core_member`. `using h` names what `core_helps` proves about its libraries. -/
elab "core_verified " name:ident " : " source:ident spec:ident pkg:ident init:ident hints:(loopsFrom)?
    helps:(helpsFrom)? others:(membersWith)? own:(tryingThis)? : command => do
  let P ← liftTermElabM (package (← resolve pkg))
  let code ← liftTermElabM (bytes (← resolve init))
  -- A check of one method says nothing about the creation, and following its code can take long.
  let uncreated := leftOut (hence.core.only.get (← getOptions)) "constructor"
  let need := if uncreated then 0 else Exec.startGas P.runtime code Exec.startFuel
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
  let family ← liftTermElabM <| members.mapM fun m => do
    let (``Member,#[_,child]) := (← getConstInfo (← realizeGlobalConstNoOverloadWithInfo m)).type.getAppFnArgs
      | throwErrorAt m "{m} is not about a member of a family"
    evalAs Child (.const ``Child []) child
  let family := P.alone code need ++ family.toList
  unless ← separate name family do return
  if own.isNone && !uncreated then if (← exemplify name (name.getId ++ `example) pkg init P code need).isNone then return
  elabCommand (← `(core_certificate $part for $pkg from $init within $(quote need) $[$hints:loopsFrom]?
      $[$helps:helpsFrom]? $[$others:membersWith]?))
  unless (← getEnv).contains (full ++ `guarantee) do return
  let reasons := full ++ `guarantee ++ `reasons
  let some known := (← getEnv).find? reasons | throwErrorAt name "{reasons} is missing"
  let some skip := known.type.getAppArgs[1]? | throwErrorAt name "{known.type}"
  let skip ← liftTermElabM (evalAs (List (List Nat)) (toTypeExpr (List (List Nat))) skip)
  let parsed := mkIdent (spec.getId ++ `parsed)
  let each ← members.foldrM (init := ← `(fun _ h => nomatch h)) fun m rest => `(List.forall_mem_cons.mpr ⟨($m).source,$rest⟩)
  elabCommand (← `(theorem $name : VerifiedOpen $source $pkg $init $(quote need) $(quote skip)
      $(mkIdent (part.getId ++ `others)) := ⟨$parsed,$part,$(mkIdent (`_root_ ++ reasons)),fun _ _ fair _ h => h.limits $(mkIdent (part.getId ++ `runtime ++ `limited)) fair,$each⟩))
  liftTermElabM (audit full)
  timely name full reasons pkg
  if family.any (!·.package.libraries.isEmpty) then
    elabCommand (← `(theorem $(mkIdent (name.getId ++ `elsewhere)) :
        Open.Elsewhere (Package.alone $pkg $init $(quote need) ++ List.map Prod.snd $(mkIdent (part.getId ++ `others))) :=
      Child.elsewhere $(mkIdent (part.getId ++ `certified)) (by native_decide)))
    liftTermElabM (audit (full ++ `elsewhere))
  if own.isSome then discard <| exemplify name (name.getId ++ `example) pkg init P code need own

/-- `core_replaceable c : source version package code init` proves the statement about a version with
`upgradeable by`. `version` is the result of `core_version` for `source`, `code` are the real bytes, and
`package` has those that the checker reads. -/
elab "core_replaceable " name:ident " : " source:ident version:ident pkg:ident real:ident init:ident
    own:(tryingThis)? : command => do
  let P ← liftTermElabM (package (← resolve pkg))
  let code ← liftTermElabM (bytes (← resolve init))
  let v ← liftTermElabM do evalAs Spec.Version (.const ``Spec.Version []) (.const (← realizeGlobalConstNoOverloadWithInfo version) [])
  let some gate := v.upgradeable | throwErrorAt version "nothing says who may upgrade {v.spec.name}"
  let need := Exec.startGas P.runtime code Exec.startFuel
  unless ← sound name P code need (replaceable := true) do return
  if own.isNone then if (← exemplify name (name.getId ++ `example) pkg init P code need).isNone then return
  let full := (← getCurrNamespace) ++ name.getId
  let part := mkIdent (name.getId ++ `guarantee)
  let record := mkIdent (name.getId ++ `contract)
  liftTermElabM do
    discard <| define (full ++ `contract) (.const ``Replaceable []) (← mkAppM ``Replaceable.mk
      #[.const (← realizeGlobalConstNoOverloadWithInfo pkg) [],.const (← realizeGlobalConstNoOverloadWithInfo real) [],
        toExpr gate,mkNatLit v.number,mkNatLit (P.handing gate.signature fuel)])
  elabCommand (← `(core_replaceable $part for $record from $init within $(quote need)))
  unless (← getEnv).contains (full ++ `guarantee) do return
  let reasons := full ++ `guarantee ++ `reasons
  let some known := (← getEnv).find? reasons | throwErrorAt name "{reasons} is missing"
  let some skip := known.type.getAppArgs[1]? | throwErrorAt name "{known.type}"
  let skip ← liftTermElabM (evalAs (List (List Nat)) (toTypeExpr (List (List Nat))) skip)
  elabCommand (← `(theorem $name : VerifiedReplaceable $source $version $record $init $(quote need) $(quote skip) :=
    ⟨$(mkIdent (version.getId ++ `parsed)),by native_decide,by native_decide,by native_decide,$part,$(mkIdent (`_root_ ++ reasons))⟩))
  liftTermElabM (audit full)
  timely name full reasons pkg
  if own.isSome then discard <| exemplify name (name.getId ++ `example) pkg init P code need own

/-- `core_proxied c : source spec package proxy init` proves the statement about a contract behind a proxy. The account has the
bytes `proxy`, which `init` installs, and `package` has the bytes of the other account. -/
elab "core_proxied " name:ident " : " source:ident spec:ident pkg:ident proxy:ident init:ident own:(tryingThis)? : command => do
  let P ← liftTermElabM (package (← resolve pkg))
  let code ← liftTermElabM (bytes (← resolve init))
  let full := (← getCurrNamespace) ++ name.getId
  let R ← liftTermElabM (bytes (← resolve proxy))
  let B := Proxied.find P R
  let (record,whole) := (mkIdent (name.getId ++ `contract),mkIdent (name.getId ++ `whole))
  liftTermElabM do
    let E ← define (full ++ `contract) (.const ``Proxied []) (← mkAppM ``Proxied.mk
      #[.const (← realizeGlobalConstNoOverloadWithInfo pkg) [],.const (← realizeGlobalConstNoOverloadWithInfo proxy) [],toExpr B.front,toExpr B.field])
    discard <| define (full ++ `whole) (.const ``Package []) (← mkAppM ``Proxied.whole #[E])
  for d in B.faults do owe name d
  unless B.faults.isEmpty do return
  let need := Exec.startGas B.proxy code Exec.startFuel
  unless ← sound name B.whole code need do return
  if own.isNone then if (← exemplify name (name.getId ++ `example) whole init B.whole code need).isNone then return
  let part := mkIdent (name.getId ++ `guarantee)
  elabCommand (← `(core_proxied $part for $record from $init within $(quote need)))
  unless (← getEnv).contains (full ++ `guarantee) do return
  let reasons := full ++ `guarantee ++ `reasons
  let some known := (← getEnv).find? reasons | throwErrorAt name "{reasons} is missing"
  let some skip := known.type.getAppArgs[1]? | throwErrorAt name "{known.type}"
  let skip ← liftTermElabM (evalAs (List (List Nat)) (toTypeExpr (List (List Nat))) skip)
  elabCommand (← `(theorem $name : VerifiedProxied $source $record $init $(quote need) $(quote skip) :=
    ⟨$(mkIdent (spec.getId ++ `parsed)),$part,$(mkIdent (`_root_ ++ reasons))⟩))
  liftTermElabM (audit full)
  timely name full reasons pkg
  if own.isSome then discard <| exemplify name (name.getId ++ `example) whole init B.whole code need own

/-- `core_succession c : source version package creation move mover from source' version' package' code' creation'`
proves the statement about a version with `upgrade from`. The first names are those of `core_verified`, `move` is the
result of `core_move`, and `mover` holds the claims about the change of the storage. The others belong to the first
version. -/
elab "core_succession " name:ident " : " source:ident version:ident pkg:ident init:ident move:ident mover:ident " from "
    source':ident version':ident pkg':ident real:ident init':ident here:(tryingThis)? before:(tryingThis)? : command => do
  let full := (← getCurrNamespace) ++ name.getId
  let const (x : Ident) : CommandElabM Expr := return .const (← resolve x) []
  let (P,P') := (← liftTermElabM (package (← resolve pkg)),← liftTermElabM (package (← resolve pkg')))
  let start (P : Package) (x : Ident) : CommandElabM Nat := do
    return Exec.startGas P.runtime (← liftTermElabM (bytes (← resolve x))) Exec.startFuel
  let (need,need') := (← start P init,← start P' init')
  let parsed (x : Ident) : CommandElabM Spec.Version := do
    let n ← resolve x
    liftTermElabM <| evalAs Spec.Version (.const ``Spec.Version []) (.const n [])
  let (v,v') := (← parsed version,← parsed version')
  -- the text of the second version contains the first one
  unless v'.host.wider v.blank = P'.spec ∧ v'.upgradeable = v.upgrade.map (·.gate) ∧ some v'.number = v.upgrade.map (·.number) do
    let goal := s!"the package of {P'.spec.name} has the source that {P.spec.name} replaces"
    owe name {reason := "callee", method := none, path := "", pc := 0, goal}
    return
  unless ← sound name P (← liftTermElabM (bytes (← resolve init))) need (replaceable := true) do return
  unless ← sound name P' (← liftTermElabM (bytes (← resolve init'))) need' (some P'.spec.name) (replaceable := true) do return
  -- the histories of both versions begin with the creation of the first one
  let code' ← liftTermElabM (bytes (← resolve init'))
  let examples : CommandElabM (Option Sample) := do
    if (← exemplify name (name.getId ++ `example) pkg init P (← liftTermElabM (bytes (← resolve init))) need here).isNone then return none
    exemplify name (name.getId ++ `first) pkg' init' P' code' need' before P'.spec.name
  let early := here.isNone && before.isNone
  let first ← if early then examples else pure none
  if early && first.isNone then return
  -- what the specifications have to satisfy
  let upgrade := mkIdent ((← resolve move) ++ `upgrade)
  let u ← liftTermElabM do evalAs Spec.Upgrade (.const ``Spec.Upgrade []) (.const upgrade.getId [])
  let N ← liftTermElabM do define (full ++ `new) (.const ``Core.Spec []) (toExpr P.spec)
  let undone ← liftTermElabM <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) <|
    upgrades (full ++ `sound) u P.spec (.const upgrade.getId []) N
  for x in undone do
    owe name {reason := "condition", method := u.gate.signature, path := "upgrade", pc := 0, goal := x.message, line := x.duty.line}
  unless undone.isEmpty do return
  -- the second version by itself
  let own := mkIdent (name.getId ++ `own)
  elabCommand (← `(core_successor $own for $pkg from $init within $(quote need)))
  unless (← getEnv).contains (full ++ `own) do return
  -- both of them
  let record := mkIdent (name.getId ++ `contract)
  let E := #[← const pkg',← const real,← const pkg,← const mover,.const upgrade.getId [],.const ((← resolve move) ++ `keep) [],
    mkNatLit (P'.handing u.gate.signature fuel)]
  liftTermElabM do discard <| define (full ++ `contract) (.const ``Succession []) (← mkAppM ``Succession.mk E)
  let part := mkIdent (name.getId ++ `guarantee)
  elabCommand (← `(core_succession $part for $record from $init' within $(quote need') after
    $(mkIdent (name.getId ++ `own ++ `runtime ++ `closed)) $(mkIdent (name.getId ++ `sound))))
  unless (← getEnv).contains (full ++ `guarantee) do return
  let reasons := full ++ `own ++ `reasons
  let some known := (← getEnv).find? reasons | throwErrorAt name "{reasons} is missing"
  let some skip := known.type.getAppArgs[1]? | throwErrorAt name "{known.type}"
  let skip ← liftTermElabM (evalAs (List (List Nat)) (toTypeExpr (List (List Nat))) skip)
  let computed ← `(by native_decide)
  elabCommand (← `(theorem $name : VerifiedSuccession $source $version $record $init $(quote need) $(quote skip)
      $source' $version' $init' $(quote need') :=
    ⟨$(mkIdent (version.getId ++ `parsed)),$computed,$computed,$own,$(mkIdent (`_root_ ++ reasons)),
      $(mkIdent (version'.getId ++ `parsed)),$computed,$computed,$computed,$part⟩))
  liftTermElabM (audit full)
  let some x ← if early then pure first else examples | return
  let C ← liftTermElabM do evalAs Succession (.const ``Succession []) (.const (full ++ `contract) [])
  -- the authority can get its address later, so this search may find nothing
  let some who := C.sample code' need' x | return
  let renewed := name.getId ++ `renewed
  elabCommand (← `(theorem $(mkIdent renewed) : Succession.Renewed $record $init' $(quote need')
      ⟨$(quote x.args),$(quote x.value),$(quote x.time),$(quote x.sender)⟩ (Fin.ofNat _ $(quote who.val)) :=
    Succession.Renewed.of_check (by native_decide)))
  liftTermElabM (audit ((← getCurrNamespace) ++ renewed))

/-- The example of a creation that belongs to a certificate, read off its type. -/
private def founded (root pkg init : Name) (need : Nat) : TermElabM (Option Sample) := do
  let some (.thmInfo info) := (← getEnv).checked.get.find? root | return none
  let (``Package.Founded,#[p,i,n,x]) := info.type.getAppFnArgs | throwError "{root} is not an example"
  unless p.constName? == some pkg && i.constName? == some init && (← evalAs Nat (.const ``Nat []) n) == need do
    throwError "{root} is about another package"
  audit root
  evalAs Sample (.const ``Sample []) x

/-- The call after this creation in which a library answers, if the package has a library. -/
private def answered (root pkg init : Name) (need : Nat) (x : Sample) : TermElabM (List (String × Json)) := do
  let P ← package pkg
  if P.libraries.isEmpty then return []
  let some (.thmInfo info) := (← getEnv).checked.get.find? (root ++ `asked) | return [("asks",.null)]
  let (``Package.Asked,#[p,i,n,y,data]) := info.type.getAppFnArgs | throwError "{info.name} is not an example"
  unless p.constName? == some pkg && i.constName? == some init && (← evalAs Nat (.const ``Nat []) n) == need &&
      (← evalAs Sample (.const ``Sample []) y) == x do
    throwError "{info.name} is about another creation"
  audit info.name
  let .method sig args := Abi.input P.spec (← evalAs EVM.Bytes (toTypeExpr EVM.Bytes) data) | throwError "{info.name} calls no method"
  return [("asks",.mkObj [("signature",sig),("arguments",.arr (args.map toJson).toArray)])]

/-- The libraries of these contracts have addresses of their own. This is a theorem next to the one that is reported. -/
private def placed (root : Name) (family : Expr) (cs : List Child) : TermElabM Unit := do
  if cs.all (·.package.libraries.isEmpty) then return
  let some (.thmInfo info) := (← getEnv).checked.get.find? (root ++ `elsewhere) | throwError "nothing says where the libraries are"
  unless ← isDefEq info.type (.app (.const ``Open.Elsewhere []) family) do throwError "{info.name} is about other contracts"
  audit info.name

/-- The example of an upgrade that belongs to a certificate. -/
private def renewal (root : Name) : TermElabM (Option (Sample × World.Address)) := do
  let some (.thmInfo info) := (← getEnv).checked.get.find? root | return none
  let (``Succession.Renewed,#[_,_,_,x,who]) := info.type.getAppFnArgs | return none
  return some (← evalAs Sample (.const ``Sample []) x,← evalAs World.Address (.const ``World.Address []) who)

/-- The same for an upgrade that succeeds. `creator` creates the contract first, and `sender` upgrades it. -/
private def renewed (root record init : Name) (need : Nat) : TermElabM Json := do
  let some (.thmInfo info) := (← getEnv).checked.get.find? root | return .null
  let (``Succession.Renewed,#[c,i,n,x,who]) := info.type.getAppFnArgs | throwError "{root} is not an example"
  unless c.constName? == some record && i.constName? == some init && (← evalAs Nat (.const ``Nat []) n) == need do
    throwError "{root} is about another contract"
  audit root
  let x ← evalAs Sample (.const ``Sample []) x
  let who ← evalAs World.Address (.const ``World.Address []) who
  return .mkObj [("arguments",.arr (x.args.map toJson).toArray),("value",x.value),("time",x.time),("creator",x.sender),
    ("sender",who.val)]

deriving instance ToExpr for Sample
deriving instance ToExpr for Partner
deriving instance ToExpr for Attempt
deriving instance ToExpr for Shown

syntax librariesFrom := " using " ident+

/-- The calls that the package shows, as text in JSON. Without them the report searches some. -/
syntax callsFrom := " showing " str


/-- What the first version accepts and the second one does not. -/
private def removed (old new : Core.Spec) : List String :=
  ((old.methods.filter fun m => !new.methods.any (·.canonical == m.canonical)).map (·.canonical)) ++
    (if old.receive.isSome && new.receive.isNone then ["receive()"] else []) ++
    if old.receiver.isSome && new.receiver.isNone then ["calls that name no method"] else []

/-- Methods that both versions have, but the second one refuses their ether or a static call. -/
private def narrowed (old new : Core.Spec) : List String :=
  old.methods.flatMap fun m => match new.methods.find? (·.canonical == m.canonical) with
    | none => []
    | some n => (if m.payable && !n.payable then [s!"{m.canonical} takes no ether any more"] else []) ++
        if m.view && !n.view then [s!"{m.canonical} is not a view any more"] else []

/-- `core_report c` prints the statement of a certificate as JSON. Everything is
read off the type of `c`, so the driver can compare it with the files. `using a b` names the certificates of its
libraries. They say what the libraries compute and for which arguments. `showing t` names one call for each method. The report
runs them again and keeps those that do what they say. -/
elab "core_report " name:ident libs:(librariesFrom)? calls:(callsFrom)? : command =>
  -- the report of a contract with many reasons to revert takes more than the usual limit
  liftTermElabM <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
  let known ← match libs with
    | none => pure []
    | some x => match x with
      | `(librariesFrom| using $xs*) => xs.toList.mapM fun (n : Ident) => do libraryOf (← realizeGlobalConstNoOverloadWithInfo n)
      | _ => throwUnsupportedSyntax
  let root ← realizeGlobalConstNoOverloadWithInfo name
  let some (.thmInfo info) := (← getEnv).checked.get.find? root | throwError "{root} is not a theorem"
  let (says,args) := info.type.getAppFnArgs
  -- the record of a version is defined with the names of its packages
  let field (record : Expr) (i : Nat) : TermElabM Expr := do
    let some value := (← getConstInfo record.constName!).value? | throwError "{record} has no definition"
    return value.getArg! i
  let (sourceE,pkgE,initE,needE,skipE,othersE) ← match says,args with
    | ``VerifiedOpen,#[a,b,c,d,e,f] => pure (a,b,c,d,e,some f)
    | ``VerifiedReplaceable,#[a,_,b,c,d,e] => pure (a,← field b 0,c,d,e,none)
    | ``VerifiedProxied,#[a,b,c,d,e] => pure (a,← field b 0,c,d,e,none)
    | ``VerifiedSuccession,#[a,_,b,c,d,e,a',_,c',d'] =>
      let old ← mkAppM ``Replaceable.whole #[← mkAppM ``Succession.base #[b]]
      let first ← mkAppM ``Child.mk #[← mkAppM ``Core.Spec.name #[← mkAppM ``Package.spec #[old]],old,c',d']
      let pair ← mkAppM ``Prod #[.const ``String [],.const ``Child []]
      pure (a,← field b 2,c,d,e,some (← mkListLit pair [← mkAppM ``Prod.mk #[a',first]]))
    | _,_ => throwError "{root} does not state that a package is verified"
  let base ← match says,args with
    | ``VerifiedReplaceable,#[_,_,b,_,_,_] => some <$> evalAs Replaceable (.const ``Replaceable []) b
    | _,_ => pure none
  let front ← match says,args with
    | ``VerifiedProxied,#[_,b,_,_,_] => some <$> evalAs Proxied (.const ``Proxied []) b
    | _,_ => pure none
  let pair ← match says,args with
    | ``VerifiedSuccession,#[_,_,b,_,_,_,_,_,_,_] => some <$> evalAs Succession (.const ``Succession []) b
    | _,_ => pure none
  let others ← match othersE with
    | none => pure []
    | some e =>
      let pair ← mkAppM ``Prod #[.const ``String [],.const ``Child []]
      evalAs (List (String × Child)) (← mkAppM ``List #[pair]) e
  let (some pkg,some init) := (pkgE.constName?,initE.constName?) | throwError "{info.type}"
  let P ← package pkg
  let need ← evalAs Nat (.const ``Nat []) needE
  let source ← evalAs String (.const ``String []) sourceE
  let skip ← evalAs (List (List Nat)) (toTypeExpr (List (List Nat))) skipE
  -- The examples and the place of the libraries have theorems of their own, and the report speaks about them too.
  -- This evaluates again what any of them rests on.
  let sides := [root ++ `onTime,root ++ `elsewhere,root ++ `example,root ++ `example ++ `asked,root ++ `renewed]
  let gate := base.map (·.gate)
  -- the method that upgrades calls the next code, which can refuse
  let gives := fun (title : String) => gate.any (·.signature == title)
  let entry := fun (title : String) (gas : Nat) (body : Spec.Body) (rows late : List Spec.Revert) =>
    let text := fun (r : Spec.Revert) => (r.cause.inner,r.cause.kind,r.condition P.spec,r.line)
    let left := late.map text
    -- without a lock nobody is refused because the contract waits for somebody
    let rows := if P.guard.isNone then rows.filter fun r => !(r.cause matches .reentry _) else rows
    Json.mkObj [("signature",title),("gas",gas),("calls",toJson (body.asking + if gives title then 1 else 0)),("reverts",
      .arr (((rows.map text ++
          (if gives title then P.spec.methods.flatMap (·.refused) else []).map fun r => (false,r)).eraseDups).map
        fun r@(inner,kind,condition,line) =>
        -- a row stays in the list if there is no proof that it cannot occur, which does not show that it can
        Json.mkObj [("kind",kind),("condition",condition),("undecided",inner),
          -- it needs a block time before a moment that the contract remembers
          ("backwards",inner && !left.contains r),
          ("line",if line = 0 then .null else toJson line)]).toArray)]
  -- the theorem has the limits of every package, so the report states the lowest clock and the largest block
  let packages := P :: others.map (·.2.package) ++ (pair.map (·.mover)).toList
  let clock := packages.filterMap (·.clock) |>.min?
  let block := packages.foldl (fun n Q => max n Q.block) 0
  let build :: rows := P.remaining skip | throwError "no entries"
  let late ← match (← getEnv).find? (root ++ `onTime) with
    | some info => match info.type.getAppFnArgs with
      | (``Package.OnTime,#[p,e]) => do
        unless p == pkgE do throwError "{root ++ `onTime} is about another package"
        P.remaining <$> evalAs (List (List Nat)) (toTypeExpr (List (List Nat))) e
      | _ => throwError "{info.type}"
    | none => pure (build :: rows)
  let build' :: rows' := late | throwError "no entries"
  let q := "(hashes + gas/30)"
  let risk := others.foldl (fun r x => r.join x.2.package.layout.risk) P.layout.risk
  -- The line about collisions states what the theorem proves: `Open.Guarantee` has a bound for every layout, `Package.Pledge`
  -- only where `Package.pledged` gives one (see `Package.Pledge.bounded`).
  let pledges := (front.map (·.whole)).toList ++ (base.map (·.whole)).toList ++ (pair.map (·.base.whole)).toList
  let unbounded := pledges.any (·.pledged.isNone)
  let load := (risk.fixed.map fun s => s.2 + risk.reach).sum
  -- each named input counts as two more questions for each question
  let pairs := if risk.named.isEmpty then s!"({q} - 1)" else s!"({q} - 1 + {2 * risk.named.length})"
  let bound := if risk.reach == 0 && load == 0 then s!"{q} * {pairs} * 2^{risk.fieldBits} / 2^256"
    else s!"({q} * {pairs} * {2^risk.fieldBits + risk.reach} + {q} * {load}) / 2^256"
  let hex := fun (b : EVM.Bytes) => "0x" ++ String.join (b.map fun x => (Nat.toDigits 16 (x.toNat + 256)).drop 1 |>.asString)
  let names := fun (xs : List Name) => Json.arr (xs.map fun n => toJson n.toString).toArray
  if let some e := othersE then
    if says == ``VerifiedOpen then
      let family ← mkAppM ``HAppend.hAppend #[← mkAppM ``Package.alone #[pkgE,initE,needE],
        ← mkAppM ``List.map #[← mkAppOptM ``Prod.snd #[some (.const ``String []),some (.const ``Child [])],e]]
      placed root family ((P.alone [] need) ++ others.map (·.2))
  -- `init` creates the proxy
  let example_ ← founded (root ++ `example) (if front.isSome then root ++ `whole else pkg) init need
  let behind := (front.map (·.settled)).getD id
  let asks ← match example_ with
    | some x => answered (root ++ `example) pkg init need x
    | none => pure []
  -- both ways end in the same check, so the report is the same if the package keeps what the search has found
  let check := fun (code : EVM.Bytes) (first : Option Stop) (starts : IO (List Stop)) => do
    let holds (x : Shown) := x.holds P code need first pair behind
    match calls with
    | some t => match t with
      | `(callsFrom| showing $text:str) => pure (P.recalled text.getString holds)
      | _ => throwUnsupportedSyntax
    | none => return (← P.searched (← starts)).1.map (·.filter holds)
  let shown ← match says,args with
    | ``VerifiedSuccession,#[_,_,_,_,_,_,_,_,c,d] => do
      let (some C,some (x,who)) := (pair,← renewal (root ++ `renewed)) | pure []
      let (code,need) := (← evalAs EVM.Bytes (.const ``EVM.Bytes []) c,← evalAs Nat (.const ``Nat []) d)
      check code (x.origin C.base.whole code need true) (C.starts code need x who)
    | _,_ => do
      let (code,some x) := (← bytes init,example_) | pure []
      check code (x.origin P code need true behind) (P.starts code need x behind)
  let tried := fun (i : Nat) (row : Json) => row.setObjVal! "example" ((shown[i]?.join.map Shown.json).getD .null)
  -- the report of a caller has no place for what is not known about the gas of its callees
  for (_,C) in others do
    if let n :: _ := C.package.unbounded then
      Debt.say {reason := "unsupported", method := some n, path := "", pc := 0, contract := some C.name, goal := s!"every method of {C.name} has a gas bound, since {P.spec.name} is verified together with it"} name
        m!"{C.name} has no gas bound for {n}"
      return
  let mut uses := []
  let code ← bytes init
  for (m,i) in P.spec.methods.zipIdx do
    if P.unbounded.contains m.canonical then
      let x? := shown[i]?.join.map fun (x : Shown) => {x with creation := x.creation <|> example_}
      let some x := x?.filter fun x => x.holds P code need none none
        | do Debt.say {reason := "example", method := some m.canonical, path := "", pc := 0, goal := s!"a call of {m.canonical} that succeeds. It has no gas bound, so without such a call the theorem would hold for code that never ends as well. None was found, and `examples` in hints.json can name one"} name
              m!"{m.canonical} has no gas bound, and no call of it that succeeds was found"
             return
      let call ← define (root ++ .mkSimple s!"call_{i}") (.const ``Shown []) (toExpr x)
      let use := root ++ .mkSimple s!"usable_{i}"
      prove use (← mkAppM ``Package.Usable #[pkgE,initE,needE,toExpr m.canonical,call]) (← `(Package.Usable.of_check (by native_decide)))
      uses := use :: uses
  let (logic,native,solved) ← Tactic.Trust.shared (root :: uses ++ (← sides.filterM fun n => return (← getEnv).contains n)) (again := true)
  let priced := fun (name : String) (row : Json) => if P.unbounded.contains name then row.setObjVal! "gas" .null else row
  -- Behind a proxy every call is a `Package.Passes`: it says which gas is enough and bounds nothing that a call uses, unlike
  -- `Package.Acts.spent`. So such a row has no `gas` but `enough`.
  let passing := fun (row : Json) => if front.isSome then (row.setObjVal! "enough" (row.getObjValD "gas")).setObjVal! "gas" .null else row
  let first ← match says,args with
    | ``VerifiedSuccession,#[_,_,b,_,_,_,_,_,c,d] =>
      let (some record,some init) := (b.constName?,c.constName?) | throwError "{info.type}"
      renewed (root ++ `renewed) record init (← evalAs Nat (.const ``Nat []) d)
    | _,_ => pure .null
  let found : List (String × Json) := [("theorem",root.toString),
    ("histories","foreign code at any point"),("source",source),
    ("creation",hexOf (← bytes init)),("runtime",hexOf ((base.map (·.code)).getD P.runtime)),("blockGasLimit",block),
    ("constructor",entry "constructor" need P.spec.creation.body build build'),("example",(example_.map fun x => (x.json).mergeObj (.mkObj asks)).getD .null),
     -- With `receive any()` no call is without a method.
     ("idle",if P.spec.receiver.isSome then .null else toJson ((front.map fun B => P.passedIdle B.front.toToll).getD P.idle)),
     ("idleAfterUpgrade",if pair.isSome && P.spec.receiver.isNone then toJson (P.passedIdle .own) else .null),
    ("methods",.arr (((P.spec.methods.map (·,false) ++ P.spec.receive.toList.map (·,true)).zip (rows.zip rows')).zipIdx.map fun (((m,bare),(rs,late)),i) => tried i <|
      -- after an upgrade the call goes through the first version
      let later := fun (gas : Nat) (row : Json) => if pair.isSome then row.setObjVal! "gasAfterUpgrade" (toJson gas) else row
      passing <| if bare then later (P.passedBare .own) (entry "receive()" ((front.map fun B => P.passedBare B.front.toToll).getD P.bare) m.body rs late)
      else later (P.passed .own m) (priced m.canonical (entry m.canonical
        ((front.map fun B => P.passed B.front.toToll m).getD ((P.gas.lookup m.canonical).getD 0)) m.body rs late))).toArray),
    ("premises",.arr (((source,P) :: others.map fun (text,C) => (text,C.package)).flatMap fun (text,Q) => premises text Q).toArray),
    ("libraries",.arr (← (P :: others.map (·.2.package)).flatMapM fun P => librariesJson known P).toArray),
    ("storage",.mkObj ([("queries",toJson q),("bound",if unbounded then .null else toJson bound)] ++
      (if unbounded then [("unbounded",toJson ("The theorem gives no number for this chance here. The layout names inputs whose " ++
        "hashes the code holds as constants, such as the slot of a mapping at a fixed key, and for code behind a proxy or code " ++
        "that can be replaced the bound is proved only without them. Every history in which no two table entries share a slot " ++
        "is still covered."))] else []) ++
      if risk.named.isEmpty then [] else [("named",Json.arr (risk.named.map fun b => toJson (hex b)).toArray)])),
    ("computed",.arr ((P :: others.map (·.2.package)).flatMap computed).toArray),
    -- what `runtime` has in these places does not count
    ("engraved",.arr ((P :: others.map (·.2.package)).flatMap fun Q => Q.holes.map fun h =>
      Json.mkObj ([("contract",(Q.spec.name : Json)),("field",toJson (h.field ++ match h.part with | .limbLow => ".lo" | .limbHigh => ".hi" | _ => "")),("start",(h.start : Json)),("length",(h.bytes : Json))] ++
        if h.keys.isEmpty then [] else [("keys",toJson h.keys)])).toArray),
    ("ether",.arr ((P :: others.map (·.2.package)).flatMap ether).toArray),
    ("members",.arr (others.map fun (text,C) => Json.mkObj [("name",C.name),("source",text),("creation",hexOf C.init),
      ("runtime",hexOf C.package.runtime)]).toArray),
    ("clock",clock.map toJson |>.getD .null),
    -- the fields that remember a moment, if some reason needs a block time before such a moment
    ("moments",toJson (if (← getEnv).contains (root ++ `onTime) then P.spec.stamps else [])),
    ("upgradeable",(base.map fun B => Json.mkObj [("method",B.sig),("by",B.gate.who.print P.spec [] 0),("version",B.number),
      ("trust",s!"{B.gate.who.print P.spec [] 0} is trusted with the whole contract: it can install any code, and nothing is claimed about the contract after that")]).getD .null),
    -- `runtime` is then the code of another account, and the contract itself has `proxy`
    ("behind",(front.map fun B => Json.mkObj [("proxy",hexOf B.proxy),
      ("address",match B.front.site with | .code a => toJson a | _ => .null),
      ("slot",match B.front.site with | .slot k => toJson k | _ => .null),
      ("field",match B.front.site with | .slot _ => toJson B.field | _ => .null)]).getD .null),
    ("upgrade",(pair.map fun C => Json.mkObj [("from",C.old.spec.name),("method",C.sig),("by",C.upgrade.gate.who.print C.old.spec [] 0),
      ("version",toJson (C.upgrade.number+1)),("gas",toJson C.need),("example",first),
      ("trust",s!"until the upgrade {C.upgrade.gate.who.print C.old.spec [] 0} can name any other code instead, and nothing is claimed about the contract after that"),
      ("except",toJson C.upgrade.except),
      ("removed",toJson (removed C.old.spec P.spec)),("narrowed",toJson (narrowed C.old.spec P.spec)),
      ("dropped",toJson (C.upgrade.dropped.filter (· != Spec.seat)))]).getD .null),
    -- contracts that have no lock and let others in during a call
    ("unlocked",toJson ((P :: others.map (·.2.package)).filterMap fun Q =>
      if Q.guard.isNone && (Q.spec.methods ++ Q.spec.receive.toList).any (!·.body.during.isEmpty) then some Q.spec.name else none)),
    ("axioms",names logic)]
  logInfoAt name m!"hence-report {(Json.mkObj (found ++ Tactic.Trust.json native solved)).compress}"

end Verify
end Hence.Core
