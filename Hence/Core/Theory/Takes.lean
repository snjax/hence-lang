import Lean

/-! A word of the library can take something for granted, for example that a token moves the amount that it was asked to
move. Such a premise does not stand in the statement, so the word itself carries it, and the report of `hence theorem`
names it for every theorem that uses the word, also through other definitions. -/
namespace Hence.Core.Theory
open Lean

/-- `@[takes_for_granted "tokens move exactly the amount of a transfer"] def gain …` -/
syntax (name := takesForGranted) "takes_for_granted " str : attr

initialize takesForGrantedAttr : ParametricAttribute String ← registerParametricAttribute {
  name := `takesForGranted
  descr := "what every statement with this definition takes for granted"
  getParam := fun _ stx => match stx with
    | `(attr| takes_for_granted $s:str) => return s.getString
    | _ => Elab.throwUnsupportedSyntax }

/-- What a statement takes for granted, by all definitions behind it. -/
partial def granted (env : Environment) (statement : Expr) : List String :=
  ((statement.getUsedConstants.forM go).run ({},[])).2.2.reverse.eraseDups
where
  go (n : Name) : StateM (NameSet × List String) Unit := do
    if (← get).1.contains n then return
    modify fun (seen,out) => (seen.insert n,out)
    if let some x := takesForGrantedAttr.getParam? env n then modify fun (seen,out) => (seen,x :: out)
    -- Below the words of the theory nothing carries a premise, and proofs say nothing.
    unless (`Hence).isPrefixOf n || (env.getModuleIdxFor? n).isNone do return
    match env.find? n with
    | some (.defnInfo d) => for m in d.type.getUsedConstants ++ d.value.getUsedConstants do go m
    -- A structure of the user can be a statement too.
    | some (.inductInfo i) => if (env.getModuleIdxFor? n).isNone then
        for c in i.ctors do for m in ((env.find? c).map (·.type.getUsedConstants)).getD #[] do go m
    | _ => return

/-- The ready property that a statement is, such as `NoArbitrage Pool first second`, with what its documentation says. -/
def ready (env : Environment) (statement : Expr) : CoreM (Option (Name × String)) := do
  let .const n _ := statement.getForallBody.consumeMData.getAppFn | return none
  -- Every statement has a definition of Lean in front, such as `<`. Only words of the library are explained.
  unless (env.getModuleIdxFor? n).any fun i => env.header.moduleNames[i.toNat]!.getRoot == `Hence do return none
  unless (env.find? n matches some (.defnInfo _)) do return none
  return (← findDocString? env n).map fun d => (n,d.trimAscii.toString)

end Hence.Core.Theory
