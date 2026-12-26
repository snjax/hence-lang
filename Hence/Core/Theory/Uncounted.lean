import Hence.Core.Theory.Words
import Lean

/-! `h.gain` counts the transfers that a contract asks for. Any other call at the same token counts as 0, whatever it moves: a contract
that mints shares for somebody gives them something, and `gain` does not see it. The report of `hence theorem` names these calls. -/
namespace Hence.Core.Theory
open Lean

/-- A call that `gain` does not count and that is no view. -/
structure Uncounted where
  /-- The method of the contract, and the line of the call. -/
  within : String
  line : Nat
  /-- What it calls. -/
  method : String
  /-- The field of the state with the address, if the source names one. -/
  field : Option String
  deriving BEq

private def counted (sig : Spec.Signature) : Bool :=
  let who := sig.inputs.map (·.ty == .address)
  sig.view || sig.name == "transfer" && who == [true,false] || sig.name == "transferFrom" && who == [true,true,false]

private def uncountedIn (within : String) : Spec.Body → List Uncounted
  | .stop | .ret _ => []
  | .step line _ (.call target sig _ _ _ _) rest =>
    (if counted sig then [] else [⟨within,line,sig.name,match target with | .read f _ => some f | _ => none⟩]) ++ uncountedIn within rest
  | .step _ _ _ rest => uncountedIn within rest
  | .branch _ _ yes no rest => uncountedIn within yes ++ uncountedIn within no ++ uncountedIn within rest
  | .inline _ _ _ _ body rest => uncountedIn within body ++ uncountedIn within rest

/-- All calls of a contract that `gain` does not count. -/
def uncounted (p : Core.Spec) : List Uncounted :=
  (p.methods ++ p.receive.toList).flatMap (fun m => uncountedIn m.name m.body) |>.eraseDups

private def writes (table : String) : Spec.Body → Bool
  | .stop | .ret _ => false
  | .step _ _ (.write t _ _) rest => t == table || writes table rest
  | .step _ _ _ rest => writes table rest
  | .branch _ _ yes no rest => writes table yes || writes table no || writes table rest
  | .inline _ _ _ _ body rest => writes table body || writes table rest

private def differs (f g : String) : Spec.Expr → Bool
  | .ite (.op .eq (.read a []) (.read b [])) (.lit 0) (.lit 1) => a == f && b == g || a == g && b == f
  -- both of two conditions
  | .ite x y (.lit 0) => differs f g x || differs f g y
  | _ => false

/-- Do two fields hold different tokens in the whole history? An invariant has to say so, and only the constructor sets them. Otherwise
a token that is in one of them now could have been in the other one before. -/
def apart (p : Core.Spec) (f g : String) : Bool :=
  (p.invariants.any fun i => match i.rule with | .holds e => differs f g e | _ => false) &&
    !(p.methods ++ p.receive.toList).any fun m => writes f m.body || writes g m.body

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

/-- The fields of the state that hold the tokens whose gain is spoken of, and whether there is a token that no field names. Ether is no
such token, since `gain` counts all of it. `word` says which names of the engine speak of a gain, `mine` which names are not the engine's. -/
def gainTokens (word mine : Name → Bool) (es : List Expr) : List Name × Bool := Id.run do
  let mut fields := []
  let mut other := false
  for e in es do
    for (n,args) in places word e do
      let some t := (tokenAt.lookup n).bind (args[·]?) | other := true; continue
      let t := t.consumeMData
      let named := t.getUsedConstants.toList.filter fun c => mine c && match c.getPrefix with | .str _ s => s == "State" | _ => false
      if named.isEmpty then
        if t.nat? == some 0 || t.rawNatLit? == some 0 || !t.hasLooseBVars && t.getUsedConstants.contains ``Spec.ether then continue
        other := true
      fields := named ++ fields
  return (fields.eraseDups,other)

end Hence.Core.Theory
