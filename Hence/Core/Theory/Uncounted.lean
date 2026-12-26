import Hence.Core.Theory.Counted
import Lean

/-! Which tokens a statement about a gain speaks of. `gaps` in Counted.lean says what `h.gain` can miss there, and the report of
`hence theorem` names it. -/
namespace Hence.Core.Theory
open Lean

/-- Where the words of the library have the token, or the tokens, among their arguments. -/
private def tokenAt : List (Name × Nat) := [(``Spec.Life.gain,3),(``Spec.Life.gainAfter,4),(``Spec.NoArbitrage,2),(``Spec.NoArbitrageBy,2),(``Spec.NoInflation,2)]

/-- Every place in `e` where one of `words` stands, with its arguments. -/
private partial def places (words : Name → Bool) (e : Expr) (found : Array (Name × Array Expr) := #[]) : Array (Name × Array Expr) :=
  match e with
  | .const n _ => if words n then found.push (n,#[]) else found
  | .app .. =>
    let args := e.getAppArgs
    let found := match e.getAppFn with
      | .const n _ => if words n then found.push (n,args) else found
      | f => places words f found
    args.foldl (fun found a => places words a found) found
  | .lam _ d b _ | .forallE _ d b _ => places words b (places words d found)
  | .letE _ t v b _ => places words b (places words v (places words t found))
  | .mdata _ b | .proj _ _ b => places words b found
  | _ => found

/-- The tokens that some statements about a gain speak of. Ether is not among them, since `gain` counts all of it. -/
structure GainTokens where
  /-- Fields of the state that hold a token. -/
  fields : List Name := []
  /-- Another contract of the same history, `h.vault.gain G h.coin.me`. -/
  known : Bool := false
  /-- A token that nothing says more about. -/
  any : Bool := false
  /-- The specifications of contracts whose gain is asked at their own address, `h.gain G h.me`. -/
  own : List Name := []

/-- `word` says which names of the engine speak of a gain, `mine` which names are not the engine's. -/
def gainTokens (word mine : Name → Bool) (es : List Expr) : GainTokens := Id.run do
  let mut found : GainTokens := {}
  for e in es do
    for (n,args) in places word e do
      let some t := (tokenAt.lookup n).bind (args[·]?) | found := {found with any := true}; continue
      let t := t.consumeMData
      let named := t.getUsedConstants.toList.filter fun c => mine c && match c.getPrefix with | .str _ s => s == "State" | _ => false
      if named.isEmpty then
        if t.nat? == some 0 || t.rawNatLit? == some 0 || !t.hasLooseBVars && t.getUsedConstants.contains ``Spec.ether then continue
        if t.isAppOfArity ``Spec.Life.me 2 then
          -- `Life.gain p h G token` and `Life.me p h`
          if args[1]? == some t.appArg! then found := {found with own := (args[0]!.constName?.getD .anonymous) :: found.own}
          else found := {found with known := true}
        else found := {found with any := true}
      else found := {found with fields := named ++ found.fields}
  return {found with fields := found.fields.eraseDups, own := found.own.eraseDups}

end Hence.Core.Theory
