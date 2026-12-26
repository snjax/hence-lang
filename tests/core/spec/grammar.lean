import Hence.Core.Spec.Import
import Hence.Core.Spec.Export
import Hence.Core.Spec.Reading

/- Usage: lake env lean --run tests/core/spec/grammar.lean FILE
   Every line of the file is one JSON value, and so is every line of the answer:
   {"tree": TEXT}                  how the parser reads an expression, or null
   {"reading": TEXT}               the expression with all parentheses, how the parser reads that, and
                                   whether the text has all of them
   {"body": TEXT}                  how the parser reads the statements of a method, or why it refuses them
   {"file": TEXT}                  null if the text is a file of the language, or why the parser refuses it
   {"path": FILE}                  null if the file and its imports mean something, or why not
   {"words": TEXT}                 the words of a text, or null
   {"claim": TEXT, "before": TEXT} the invariant in the words of a report, and whether that
                                   text means the same if it stands in the source -/

open Lean Hence.Core Spec Surface

partial def tree : Surface.Term → Json
  | .num n | .hex _ n => .arr #["num",n]
  | .address n => .arr #["address",n]
  | .word n => .arr #["word",n]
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

def reason : Option Why → Json
  | none => .null
  | some {its := true, ..} => .str "its reason"
  | some {invalid := true, ..} => .str "invalid"
  | some w => .arr #[toJson w.text,w.name,row w.args]

def given : Source → Json
  | .term t => .arr #["term",tree t]
  | .choose how t => .arr #["choose",how,maybe t]
  | .call t v during why => .arr #["call",tree t,maybe v,toJson during,reason why]
  | .create c xs v why => .arr #["create",c,row xs,maybe v,reason why]

partial def action : Stmt → Json
  | .bind _ xs type s => .arr #["let",toJson xs,type.elim .null fun t => .arr #[t.name,toJson t.size],given s]
  | .gather _ x type i set b => .arr #["gather",x,type.elim .null fun t => .arr #[t.name,toJson t.size],i,set,.arr (b.map action).toArray]
  | .require _ s why => .arr #["require",given s,reason why]
  | .assign _ p op s => .arr #["assign",tree p,op,given s]
  | .emit _ e xs => .arr #["emit",e,row xs]
  | .send _ a b gas during why => .arr #["send",tree a,tree b,toJson gas,toJson during,reason why]
  | .perform _ s => .arr #["perform",given s]
  | .branch _ t a b => .arr #["branch",tree t,.arr (a.map action).toArray,.arr (b.map action).toArray]
  | .each _ i set b => .arr #["each",i,set,.arr (b.map action).toArray]
  | .ret _ s => .arr #["return",given s]

def readBody (text : String) : Json := match tokens text >>= body.run with
  | .ok (b,[]) => .arr (b.map action).toArray
  | .ok (_,w :: _) => .str s!"line {w.line}: something is left"
  | .error e => .str e

def readFile (text : String) : Json := match Hence.Core.Spec.Surface.read text with
  | .ok f => f.misplaced.elim .null .str
  | .error e => .str e

def readWords (text : String) : Json := match tokens text with
  | .ok ws => .arr (ws.map fun w => match w.token with
      | .text s => .str s!"\"{s}\""
      | .word s | .mark s => .str s).toArray
  | .error _ => .null

def rules (before claim : String) : Except String (Spec × List Rule) :=
  match Import.parseFiles [{name := "x.hence", text := before ++ " invariant " ++ claim ++ "\n}"}] with
  | .ok (p,_) => .ok (p,p.invariants.map (·.rule))
  | .error (_,_,why) => .error why

def readClaim (before claim : String) : Json := match rules before claim with
  | .error why => .mkObj [("refused",why)]
  | .ok (p,rs) => .mkObj [("claims",.arr (rs.map fun r =>
      let shown := Claim.print p {line := 1, rule := r, except := []}
      .mkObj [("text",shown),("same",.bool (match rules before shown with
        | .ok (_,[again]) => again == r
        | _ => false))]).toArray)]

def readers (before : String) : List (String × (String → Json)) :=
  [("tree",readTree),("claim",readClaim before),("reading",readReading),("body",readBody),("file",readFile),("words",readWords)]

def answer (line : String) : Json := Id.run do
  let get (x : String) : Option String := (Json.parse line >>= (·.getObjValAs? String x)).toOption
  for (x,reader) in readers ((get "before").getD "") do
    if let some text := get x then return reader text
  return .null

/-- A file is a protocol, a protocol with its upgrade, or a file of properties. -/
def meaning (path : String) : IO Json := do
  let files ← Import.readFiles path
  let said {α} : Except Import.Fault α → Option String
    | .ok _ => none
    | .error (name,line,e) => some s!"{name}, line {line}: {e}"
  match said (Import.parseFiles files), said (Import.readVersion files), said (Import.readProperties files) with
  | some e, some _, some _ => return .str e
  | _, _, _ => return .null

def main (args : List String) : IO Unit := do
  for line in ← IO.FS.lines args.head! do
    match Json.parse line >>= (·.getObjValAs? String "path") with
    | .ok path => IO.println (← meaning path).compress
    | .error _ => IO.println (answer line).compress
