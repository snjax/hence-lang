import Hence.Core.Certify

/-! What a reader has to read. Of `Hence/Core/Exec` a statement uses the ABI, the package and the needs of a library.
Everything else there belongs to the prover and may change without a second reading, except for the definitions in `answers` and `known`. -/
open Lean Elab Command

/-- The constants behind the meaning of these ones: the types of all, the bodies of definitions, never a proof. -/
partial def behind (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then behind env rest seen else
    match env.find? n with
    | none => behind env rest seen
    | some c =>
      let body := match c with
        | .defnInfo d => d.value.getUsedConstants
        | .opaqueInfo d => d.value.getUsedConstants
        | .inductInfo i => i.ctors.toArray
        | _ => #[]
      behind env ((c.type.getUsedConstants ++ body).toList ++ rest) (seen.insert n)

def ofStatement (m : Name) : Bool :=
  [`Hence.Core.Exec.Abi,`Hence.Core.Exec.Statement,`Hence.Core.Exec.Needs].contains m ||
    !(`Hence.Core.Exec).isPrefixOf m && !(`Hence.Core.Tactic).isPrefixOf m

/-- How a caller reads an answer, from `Exec/Answer`. The other definitions there are for theorems about specifications. So each one that a certificate
names stands here by its name, and somebody has read it. -/
def answers : List Name := [`Hence.Core.Abi.results,`Hence.Core.Abi.heard]

/-- Definitions that `VerifiedOpen` and `VerifiedReplaceable` still take from files of the prover: which reasons to
revert can occur, and that a contract stands alone. They are read like a statement. The list may only become shorter. -/
def known : List Name :=
  [`Hence.Core.Spec.State.Blank,`Hence.Core.Exec.Way,`Hence.Core.Package.Stored,`Hence.Core.Package.Begin,
    `Hence.Core.Package.Between,`Hence.Core.keep,`Hence.Core.Package.Refuses,`Hence.Core.Package.entries,
    `Hence.Core.Package.Reasons,`Hence.Core.Package.alone,`Hence.Core.VerifiedReplaceable]

/-- The definitions of the prover that a statement needs, with their files. -/
def foreign (env : Environment) (root : Name) : List (Name × Name) :=
  (behind env [root] {}).toList.filterMap fun n => do
    let m := env.header.moduleNames[(← env.getModuleIdxFor? n).toNat]!
    if ofStatement m then none else some (n,m)

run_cmd do
  let env ← getEnv
  for (root,known) in [(`Hence.Core.Open.Guarantee,[]),(`Hence.Core.Library,[]),(`Hence.Core.VerifiedOpen,known),
      (`Hence.Core.VerifiedReplaceable,known)] do
    unless env.contains root do throwError "there is no {root}"
    let found := (foreign env root).filter fun (n,_) => !answers.contains n && !known.any (·.isPrefixOf n)
    unless found.isEmpty do throwError "{root} names definitions of the prover: {found.take 10}"
  -- The controls: without the list the test sees each of its names, and what the executor checks is no statement for a reader.
  let seen := foreign env `Hence.Core.Open.Guarantee
  if let some n := answers.find? fun n => !seen.any (·.1 == n) then throwError "no certificate names {n}, or the test does not see it"
  if (foreign env `Hence.Core.Package.CheckedFor).isEmpty then throwError "the test does not see the files of the prover"
