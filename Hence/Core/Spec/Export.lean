import Hence.Core.Spec.Source
import Hence.Core.Spec.Reverts
import Hence.Core.Spec.Counters
import Hence.Core.Spec.Move
import Lean.Data.Json

/-!
The parsed specification as JSON for the compiler. Nothing trusts this file.
Expressions are arrays headed by a name. A number stands for itself.
-/
namespace Hence.Core.Spec
open Lean (Json)

private def tag (name : String) (xs : List Json) : Json := .arr (Json.str name :: xs).toArray
private def list {α} (f : α → Json) (xs : List α) : Json := .arr (xs.map f).toArray
private def nat (n : Nat) : Json := .num n

def Ty.json : Ty → Json
  | .uint => "uint"
  | .word bits => tag "word" [nat bits]
  | .address => "address"
  | .bool => "bool"
  | .index size => tag "index" [nat size]
  | .bytes32 => "bytes32"
  | .text max => tag "text" [nat max]

def Slot.json (s : Slot) : Json := .mkObj <|
  (if s.name.isEmpty then [] else [("name",Json.str s.name)]) ++
  [("type",s.ty.json),("abi",s.abi)] ++
  (if s.wire == .ack then [("optional",Json.bool true)] else []) ++
  (match s.count with | none => [] | some n => [("count",nat n)])

private def Ambient.name : Ambient → String
  | .sender => "sender" | .self => "self" | .value => "value" | .balance => "balance" | .time => "time"

private def Op.name : Op → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .mod => "mod" | .pow => "pow"
  | .eq => "eq" | .lt => "lt" | .le => "le"

mutual
def Expr.json : Expr → Json
  | .lit n => nat n
  | .var i => tag "var" [nat i]
  | .ctx a => tag "ctx" [a.name]
  | .read t keys => tag "read" [t,.arr (jsons keys).toArray]
  | .op o x y => tag o.name [x.json,y.json]
  | .ite c x y => tag "ite" [c.json,x.json,y.json]
def jsons : List Expr → List Json
  | [] => []
  | e :: es => e.json :: jsons es
end

private def Choice.name : Choice → String
  | .only => "only" | .least => "least" | .greatest => "greatest"

private def Change.json : Change → Json
  | .set e => tag "set" [e.json]
  | .add e => tag "add" [e.json]
  | .sub e => tag "sub" [e.json]
  | .solve c => tag "solve" [c.name]

private def Reason.json : Reason → Json
  | .empty => .null
  | .invalid => tag "invalid" []
  | .text m => tag "text" [m]
  | .passed => tag "passed" []
  | .error name args => tag "error" [name,list Expr.json args]

/-- The reason of a call that fails, if the source names one. -/
private def Reason.behind (why : Reason) (step : List (String × Json)) : List (String × Json) :=
  if why = .empty then step else step ++ [("why",why.json)]

def Trust.json : Trust → Json
  | .abi => tag "abi" []
  | .assumed x law => tag "assumed" [x,law.json]
  | .certified x => tag "certified" [x]

def Signature.json (s : Signature) : Json :=
  let fields : List (String × Json) := [("name",s.name),("signature",s.canonical),("inputs",list Slot.json s.inputs),
    ("outputs",list Slot.json s.outputs),("view",s.view),("payable",s.payable)]
  .mkObj (if s.wide then fields ++ [("wide",.bool true)] else fields)

private def Step.fields : Step → List (String × Json)
  | .bind e => [("op","bind"),("value",e.json)]
  | .choose c t => [("op","choose"),("choice",c.name),("test",t.json)]
  | .require t why => [("op","require"),("test",t.json),("why",why.json)]
  | .write t keys change => [("op","write"),("table",t),("keys",list Expr.json keys),("change",change.json)]
  | .emit e args => [("op","emit"),("event",e),("args",list Expr.json args)]
  | .call target m args v trust during why => why.behind [("op","call"),("target",target.json),("method",m.json),
      ("args",list Expr.json args),("value",v.json),("trust",trust.json),("during",list Json.str during)]
  | .send target v gas during why => why.behind <|
      (if during.isEmpty then id else (· ++ [("during",list Json.str during)])) <|
        (([("op","send"),("target",target.json),("value",v.json)] : List (String × Json)) ++ gas.toList.map fun g => ("gas",Lean.toJson g))
  | .create c inputs args v why => why.behind [("op","create"),("contract",c),("inputs",list Slot.json inputs),
      ("args",list Expr.json args),("value",v.json)]

private def named (names : List String) : List (String × Json) :=
  if names.isEmpty then [] else [("names",list Json.str names)]

def Body.json : Body → List Json
  | .stop => []
  | .ret es => [.mkObj [("op","return"),("values",list Expr.json es)]]
  | .step line names s rest => .mkObj (("line",nat line) :: named names ++ s.fields) :: rest.json
  | .branch line c yes no rest => .mkObj [("line",nat line),("op","branch"),("test",c.json),
      ("yes",.arr yes.json.toArray),("no",.arr no.json.toArray)] :: rest.json
  | .inline line name names args body rest => .mkObj (named names ++ [("line",nat line),("op",.str "inline"),
      ("name",.str name),("args",list Expr.json args),("body",.arr body.json.toArray)]) :: rest.json

private def Method.json (m : Method) : Json := .mkObj
  [("name",m.name),("signature",m.canonical),("line",nat m.line),("inputs",list Slot.json m.inputs),
   ("outputs",list Slot.json m.outputs),("view",m.view),("payable",m.payable),("body",.arr m.body.json.toArray)]

private def Rule.json : Rule → Json
  | .holds t => tag "holds" [t.json]
  | .every keys t => tag "every" [list Ty.json keys,t.json]
  | r@(.sum outer keys part total) => match r.whole? with
    | some (t,_,e) => tag "sum" [t,e.json]
    | none => tag "adds" [list Ty.json outer,list Ty.json keys,part.json,total.json]
  | .grows x y => tag "grows" [x.json,y.json]

private def Due.json : Due → Json
  | .value e => tag "value" [e.json]
  | .sum keys part => tag "sum" [list Ty.json keys,part.json]

private def Table.json (t : Table) : Json := .mkObj
  [("name",t.name),("group",t.group),("keys",list Ty.json t.keys),("value",t.value.json)]

private def Event.json (e : Event) : Json := .mkObj
  [("name",e.name),("signature",e.canonical),
   ("inputs",list (fun (s,i) => (Slot.json s).setObjVal! "indexed" (Json.bool i)) e.inputs)]

private def ErrorDecl.json (e : ErrorDecl) : Json := .mkObj
  [("name",e.name),("signature",e.canonical),("inputs",list Slot.json e.inputs)]

end Spec

/-- The condition as in the source, with the names of the interface. -/
def Spec.Assumption.print (p : Spec) (a : Spec.Assumption) : String :=
  let members (x : String) (s : Spec.Slot) := match s.count with
    | none => [x]
    | some n => (List.range n).map fun i => s!"{x}[{i}]"
  let inputs := a.method.inputs.zipIdx.map fun (s,i) => (if s.name.isEmpty then s!"x{i+1}" else s.name,s)
  let call := s!"{a.method.name}({String.intercalate "," (inputs.map (·.1))})"
  a.law.print p ((inputs ++ a.method.outputs.map (call,·)).flatMap fun (x,s) => (members x s).map (·,s.ty.bound)) 0

/-- What a certificate has to say about the assumptions it uses. For a method without arguments the answer is a
    witness: it proves that the assumption can be met. With arguments it is only a sample, because nobody
    checked all other arguments. -/
def Spec.assumesJson (p : Spec) : Lean.Json := Spec.list (fun a => .mkObj <|
  [("name",Lean.Json.str a.name),("method",a.method.canonical),("condition",a.print p),("law",a.law.json)] ++
  match Spec.example? a.method a.law with
    | .ok (args,vs) => [(if a.method.inputs.isEmpty then "witness" else "sample",Lean.Json.mkObj [("arguments",Spec.list Spec.nat args),("answer",Spec.list Spec.nat vs)])]
    | .error _ => []) p.assumes

/-- A sum in the words of the source. `known` has the names of the outer keys. -/
private def summed (p : Spec) (known : List (String × Option Nat)) (tys : List Spec.Ty) (part : Spec.Expr) : String :=
  let each := (List.range tys.length).map fun i => s!"x{i+1}"
  s!"sum over {String.intercalate ", " each} \{ {part.print p (known ++ each.zip (tys.map (·.bound))) 0} }"

/-- What the contract owes in ether, in the words of the source. -/
def Spec.Owed.amount (p : Spec) (o : Spec.Owed) : String := match o.due with
  | .value e => e.print p [] 0
  | .sum tys part => (Spec.Rule.sum [] tys part (.lit 0)).whole?.elim (summed p [] tys part) fun (t,_) => s!"sum({t})"

def Spec.Owed.print (p : Spec) (o : Spec.Owed) : String := match o.due with
  | .value e => (Spec.Expr.op .le e (.ctx .balance)).print p [] 0
  | .sum .. => s!"{o.amount p} <= self.balance"

/-- A claim in the words of the source. Its exceptions belong to it and are never left out. -/
def Spec.Claim.print (p : Spec) (c : Spec.Claim) : String :=
  let text := match c.rule with
    | .holds e => e.print p [] 0
    | .every tys e =>
      let keys := (List.range tys.length).map fun i => s!"k{i+1}"
      s!"for every {String.intercalate ", " keys}: {e.print p (keys.zip (tys.map (·.bound))) 0}"
    | r@(.sum outer tys part total) => match r.whole? with
      | some (t,_,e) => s!"sum({t}) == {e.print p [] 0}"
      | none =>
        let keys := (List.range outer.length).map fun i => s!"k{i+1}"
        let start := if keys.isEmpty then "" else s!"for every {String.intercalate ", " keys}: "
        let known := keys.zip (outer.map (·.bound))
        s!"{start}{summed p known tys part} == {total.print p known 0}"
    | .grows a (.lit 1) => s!"nondecreasing({a.print p [] 0})"
    | .grows a b => s!"nondecreasing({(Spec.Expr.op .div a b).print p [] 0})"
  if c.except.isEmpty then text else s!"{text} except ({String.intercalate ", " c.except})"

def Spec.Claim.json (p : Spec) (c : Spec.Claim) : Lean.Json := .mkObj
  [("line",c.line),("text",c.print p),("except",Spec.list Lean.Json.str c.except)]

def Spec.json (p : Spec) : Lean.Json :=
  let fields : List (String × Lean.Json) := [
   ("format","hence-core-spec/1"),("name",p.name),
   ("tables",Spec.list Spec.Table.json p.tables),
   -- Tables that only count, and the most that one entry adds to one of their values.
   ("counters",Spec.list (fun (t,n) => .mkObj [("table",t),("step",Spec.nat n)]) p.counters),
   ("assumptions",p.assumesJson),
   ("invariants",Spec.list (fun i => .mkObj [("line",Spec.nat i.line),("rule",i.rule.json)]) p.invariants),
   ("events",Spec.list Spec.Event.json p.events),("errors",Spec.list Spec.ErrorDecl.json p.errors),
   ("constructor",p.creation.json),("methods",Spec.list Spec.Method.json p.methods),
   ("receive",match p.receive with | some m => m.json | none => .null)]
  -- the least ether of the contract, which is no rule about its fields
  let ether : List (String × Lean.Json) := p.owes.toList.map fun o =>
    ("owes",.mkObj [("line",Spec.nat o.line),("text",o.print p),("due",o.due.json)])
  let any : List (String × Lean.Json) := if p.any then [("any",.bool true)] else []
  let decoding : List (String × Lean.Json) := if p.decoding == {} then [] else
    [("decoding",.mkObj [("short",p.decoding.short),("created",p.decoding.created),("wide",p.decoding.wide),("answers",p.decoding.answers)])]
  .mkObj (fields ++ ether ++ any ++ decoding)

/-- The old specification comes whole, because the lines of the upgrade speak about its state. -/
def Spec.Upgrade.json (u : Spec.Upgrade) : Lean.Json := .mkObj
  [("from",u.old.name),("line",Spec.nat u.line),("old",u.old.json),
   ("fields",Spec.list (fun (x,c) => .mkObj (("field",Lean.Json.str x) :: match c with
     | .value e => [("text",.str (e.print u.old [] 0)),("value",e.json)]
     | .table t => [("text",.str t),("table",.str t)])) u.fields),
   ("except",Spec.list Lean.Json.str u.except),("dropped",Spec.list Lean.Json.str u.dropped)]

/-- What the compiler needs to change the storage, see `Spec.Upgrade.move`. `places` names for every table of the
    hosted new version the table of the changed storage at the same place. The tables in `blank` have no place in the
    storage of the old version. -/
def Spec.Upgrade.moving (u : Spec.Upgrade) (blank : List Spec.Table) : Lean.Json :=
  let u := u.host blank
  let keep := u.keeps
  .mkObj [("spec",(u.move keep).json),("keep",Spec.list Lean.Json.str keep),("new",Spec.list Lean.Json.str (u.fresh keep)),
    ("blank",Spec.list Lean.Json.str (blank.map (·.name))),
    ("places",.mkObj ((u.carry keep).map fun (t,x) => (t,Lean.Json.str x)))]

def Spec.Version.json (v : Spec.Version) : Lean.Json := .mkObj
  [("format","hence-core-version/1"),("spec",v.spec.json),("host",v.host.json),("number",Spec.nat v.number),
   ("upgradeable",match v.upgradeable with
     | some x => .mkObj [("by",.str (x.who.print v.spec [] 0)),("who",x.who.json),("method",.str x.signature)]
     | none => .null),
   ("upgrade",match v.upgrade with | some u => u.json | none => .null),
   ("move",match v.upgrade with | some u => u.moving v.blank | none => .null)]

/-- The method hands the contract over to the next version. -/
def Spec.Body.hands : Spec.Body → Bool
  | .stop | .ret _ => false
  | .step _ _ s rest => (match s with | .write t _ _ => t == Spec.seat | _ => false) || rest.hands
  | .branch _ _ yes no rest => yes.hands || no.hands || rest.hands
  | .inline _ _ _ _ body rest => body.hands || rest.hands

/-- The failure that this adds: the next code can refuse. -/
def Spec.Method.refused (m : Spec.Method) : List (String × String × Nat) :=
  if m.body.hands then [("external-call","the code at next does not take over",m.line)] else []

/-- For `hence explain`. The list is complete for valid states whose entries fit
    into one word. It can contain conditions that never occur. `place` gives a line of the source. A file is named if it is not the main one. -/
def Spec.revertsJson (p : Spec) (place : Nat → Option String × Nat := fun n => (none,n)) : Lean.Json :=
  let row : String × String × Nat → Lean.Json := fun (kind,condition,line) =>
    let (file,line) := if line == 0 then (none,0) else place line
    .mkObj ([("kind",.str kind),("condition",.str condition),("line",if line == 0 then .null else Spec.nat line)] ++
      (file.map fun f => ("file",Lean.Json.str f)).toList)
  let at_ : Nat → String := fun n => match place n with
    | (some file,n) => s!"{(file.splitOn "/").getLast?.getD file}, line {n}"
    | (none,n) => s!"line {n}"
  Spec.list (fun (name,rs) => .mkObj [("signature",.str name),("reverts",Spec.list row
    ((rs.map fun r => (r.cause.kind,r.condition p at_,r.line)).eraseDups ++
      ((p.methods.filter (·.canonical == name)).flatMap (·.refused)) ++ [("gas","less gas than the proved bound",0)]))]) p.remaining

end Hence.Core
