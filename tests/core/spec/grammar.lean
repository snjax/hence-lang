import Hence.Core.Spec.Import
import Hence.Core.Spec.Export
import Hence.Core.Spec.Reading

/- Usage: lake env lean --run tests/core/spec/grammar.lean FILE
   Every line of the file is one JSON value, and so is every line of the answer:
   {"tree": TEXT}                  how the parser reads an expression, or null
   {"reading": TEXT}               the expression with all parentheses, how the parser reads that, and
                                   whether the text has all of them
   {"body": TEXT}                  how the parser reads the statements of a method, or why it refuses them
   {"claim": TEXT, "before": TEXT} the invariant in the words of a report, and whether that
                                   text means the same if it stands in the source -/

open Lean Hence.Core Spec Surface

partial def tree : Surface.Term → Json
  | .num n => .arr #["num",n]
  | .address n => .arr #["address",n]
  | .text s => .arr #["text",s]
  | .name x => .arr #["name",x]
  | .field t x => .arr #["field",tree t,x]
  | .at t i => .arr #["at",tree t,tree i]
  | .app f xs => .arr #["app",f,.arr (xs.map tree).toArray]
  | .invoke t f xs => .arr #["invoke",tree t,f,.arr (xs.map tree).toArray]
  | .bin o x y => .arr #["bin",o,tree x,tree y]
  | .not x => .arr #["not",tree x]
  | .ite c x y => .arr #["if",tree c,tree x,tree y]
  | .over how x set t => .arr #["over",how,x,set,tree t]
  | .vector xs => .arr #["vector",.arr (xs.map tree).toArray]
  | .tuple xs => .arr #["tuple",.arr (xs.map tree).toArray]

/-- The whole text has to be one expression. -/
def readTree (text : String) : Json :=
  match tokens text >>= expression.run with
  | .ok (t,[]) => tree t
  | _ => .null

def readReading (text : String) : Json :=
  match tokens text with
  | .ok words => match expression.run words with
    | .ok (t,[]) => .mkObj [("text",t.full),("tree",readTree t.full),("complete",.bool (asWritten words t.full))]
    | _ => .null
  | _ => .null

def maybe (t : Option Surface.Term) : Json := t.elim .null tree
def row (ts : List Surface.Term) : Json := .arr (ts.map tree).toArray

def given : Source → Json
  | .term t => .arr #["term",tree t]
  | .choose how t => .arr #["choose",how,maybe t]
  | .call t v during => .arr #["call",tree t,maybe v,toJson during]
  | .create c xs v => .arr #["create",c,row xs,maybe v]

def reason : Option Why → Json
  | none => .null
  | some ⟨text,name,xs⟩ => .arr #[toJson text,name,row xs]

partial def action : Stmt → Json
  | .bind _ xs type s => .arr #["let",toJson xs,type.elim .null fun t => .arr #[t.name,toJson t.size],given s]
  | .gather _ x i set b => .arr #["gather",x,i,set,.arr (b.map action).toArray]
  | .require _ s why => .arr #["require",given s,reason why]
  | .assign _ p op s => .arr #["assign",tree p,op,given s]
  | .emit _ e xs => .arr #["emit",e,row xs]
  | .send _ a b => .arr #["send",tree a,tree b]
  | .perform _ s => .arr #["perform",given s]
  | .branch _ t a b => .arr #["branch",tree t,.arr (a.map action).toArray,.arr (b.map action).toArray]
  | .each _ i set b => .arr #["each",i,set,.arr (b.map action).toArray]
  | .want _ t => .arr #["want",tree t]
  | .ret _ s => .arr #["return",given s]

def readBody (text : String) : Json := match tokens text >>= body.run with
  | .ok (b,[]) => .arr (b.map action).toArray
  | .ok (_,w :: _) => .str s!"line {w.line}: something is left"
  | .error e => .str e

/-- The invariants that a source says itself. The parser adds one to each sum, and that one has no notation. -/
def rules (before claim : String) : Except String (Spec × List Rule) :=
  match Import.parseFiles [{name := "x.hence", text := before ++ " invariant " ++ claim ++ "\n}"}] with
  | .ok (p,_) => .ok (p,(p.invariants.map (·.rule)).filter (!· matches .only ..))
  | .error (_,_,why) => .error why

def readClaim (before claim : String) : Json := match rules before claim with
  | .error why => .mkObj [("refused",why)]
  | .ok (p,rs) => .mkObj [("claims",.arr (rs.map fun r =>
      let shown := Claim.print p {line := 1, rule := r, except := []}
      .mkObj [("text",shown),("same",.bool (match rules before shown with
        | .ok (_,[again]) => again == r
        | _ => false))]).toArray)]

def main (args : List String) : IO Unit := do
  for line in ← IO.FS.lines args.head! do
    let get (x : String) := ((Json.parse line >>= (·.getObjValAs? String x)).toOption)
    IO.println (match get "tree", get "claim", get "reading", get "body" with
      | some t, _, _, _ => readTree t
      | _, some c, _, _ => readClaim ((get "before").getD "") c
      | _, _, some r, _ => readReading r
      | _, _, _, some b => readBody b
      | _, _, _, _ => .null).compress
