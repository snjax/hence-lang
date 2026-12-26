import Hence.Core.Spec.Replay
import Hence.Core.Spec.Export
import Hence.Core.Spec.Import

/- Usage: lake env lean --run scripts/core_replay.lean RECORDS
   Checks recorded runs against the semantics. Every line of RECORDS is a JSON value:
   {"spec": NAME, "file": FILE} reads a specification, any other line is
   one run as tests/core/spec/simulate.py writes it. `replays_sound` says what an
   accepted run means. The exit code is 1 if a run is refused. -/
open Hence.Core Hence.Core.Spec Hence.Core.Spec.Import
open Lean (Json)

abbrev Read := Except String

def items (j : Json) : Read (List Json) := return (← j.getArr?).toList
def nats (j : Json) : Read (List Nat) := do (← items j).mapM (·.getNat?)
def orNull {α} (f : Json → Read α) : Json → Read (Option α)
  | .null => return none
  | j => return some (← f j)

def store (j : Json) : Read Store := do
  (← items j).mapM fun row => do match ← items row with
    | [t,ks,v] => return ((← t.getStr?,← nats ks),← v.getNat?)
    | _ => throw "expected a table, keys and a value"

def window (j : Json) : Read (Store × List String) := do match ← items j with
  | [l,ms] => return (← store l,← (← items ms).mapM (·.getStr?))
  | _ => throw "expected a state and methods"

/-- The methods and contracts that a body uses, found again by their export. -/
def outside : Body → List (String × (Signature × Trust)) × List (String × List Slot)
  | .stop | .ret _ => ([],[])
  | .step _ _ (.call _ sig _ _ trust ..) rest =>
    let (a,b) := outside rest
    (((Json.arr #[sig.json,trust.json]).compress,sig,trust) :: a,b)
  | .step _ _ (.create name slots ..) rest => let (a,b) := outside rest; (a,(name,slots) :: b)
  | .step _ _ _ rest => outside rest
  | .branch _ _ x y rest =>
    let (a,b) := outside x; let (a',b') := outside y; let (a'',b'') := outside rest
    (a ++ a' ++ a'',b ++ b' ++ b'')
  | .inline _ _ _ _ x rest => let (a,b) := outside x; let (a',b') := outside rest; (a ++ a',b ++ b')

structure Source where
  spec : Hence.Core.Spec
  calls : List (String × (Signature × Trust))
  creates : List (String × List Slot)

def Source.of (p : Hence.Core.Spec) : Source :=
  let all := (p.creation :: p.methods ++ p.receive.toList).map (outside ·.body)
  ⟨p,all.flatMap (·.1),all.flatMap (·.2)⟩

def request (p : Source) (j : Json) : Read Request := do match ← items j with
  | [.str "call",a,v,sig,trust,args] =>
    let some (sig,trust) := p.calls.lookup (Json.arr #[sig,trust]).compress | throw "no such call in the source"
    return .call (← a.getNat?) (← v.getNat?) sig (← nats args) trust
  | [.str "send",a,v] => return .send (← a.getNat?) (← v.getNat?) none
  | [.str "send",a,v,g] => return .send (← a.getNat?) (← v.getNat?) (some (← g.getNat?))
  | [.str "create",name,args,v] =>
    let some inputs := p.creates.lookup (← name.getStr?) | throw "no such creation in the source"
    return .create (← name.getStr?) inputs (← nats args) (← v.getNat?)
  | _ => throw "unknown request"

def data (s : String) : Read (List UInt8) := do
  let digit (c : Char) : Read Nat := match "0123456789abcdef".toList.idxOf? c with
    | some n => pure n
    | none => throw "expected hexadecimal digits"
  let rec go : List Char → Read (List UInt8)
    | a :: b :: rest => return UInt8.ofNat (16 * (← digit a) + (← digit b)) :: (← go rest)
    | [] => return []
    | _ => throw "expected two digits for each byte"
  go s.toList

def heard (p : Source) (j : Json) : Read Heard := do
  -- A failed answer is null, or the bytes if the source passes them on.
  let reply ← match ← j.getObjVal? "reply" with
    | .null => pure (.failed [])
    | .str s => .failed <$> data s
    | vs => .returned <$> nats vs
  return ⟨← request p (← j.getObjVal? "request"),← orNull window (← j.getObjVal? "window"),reply,
    ← store (← j.getObjVal? "store")⟩

def failure : Json → Read Failure
  | .null => return .empty
  | j => do match ← items j with
    | [.str "invalid"] => return .invalid
    | [.str "text",m] => return .text (← m.getStr?)
    | [.str "error",name,args] => return .error (← name.getStr?) (← nats args)
    | [.str "invalid"] => return .invalid
    | [.str "passed",s] => return .passed (← data (← s.getStr?))
    | _ => throw "unknown failure"

def result (j : Json) : Read Result := do match ← items j with
  | [.str "done",l,vs,logs] => return .done (← store l) (← nats vs) (← (← items logs).mapM fun x => do
      match ← items x with | [e,vs] => return ⟨← e.getStr?,← nats vs⟩ | _ => throw "expected an event")
  | [.str "fail",why] => return .fail (← failure why)
  | _ => throw "unknown result"

def input (j : Json) : Read Input := do match ← items j with
  | [.str "method",sig,args] => return .method (← sig.getStr?) (← nats args)
  | [.str "plain"] => return .plain
  | _ => throw "unknown input"

def door (j : Json) : Read Door := do match ← items j with
  | [.str "create",args] => return .create (← nats args)
  | [.str "enter",i] => return .enter (← input i)
  | [.str "reenter",w,i] => return .reenter (← orNull window w) (← input i)
  | _ => throw "unknown door"

def record (p : Source) (j : Json) : Read Record := do
  let ctx ← j.getObjVal? "ctx"
  let get := fun name => do (← ctx.getObjVal? name).getNat?
  return {
    door := ← door (← j.getObjVal? "door")
    ctx := ⟨← get "sender",← get "self",← get "value",← get "balance",← get "time"⟩
    store := ← store (← j.getObjVal? "state")
    choices := ← (← items (← j.getObjVal? "choices")).mapM (orNull (·.getNat?))
    calls := ← (← items (← j.getObjVal? "calls")).mapM (heard p)
    result := ← result (← j.getObjVal? "result")}

def main (args : List String) : IO UInt32 := do
  let [file] := args | throw (.userError "usage: core_replay.lean RECORDS")
  let mut sources : List (String × Source) := []
  let mut (good,bad,number) := (0,0,0)
  for line in (← IO.FS.readFile (System.FilePath.mk file)).splitOn "\n" do
    number := number + 1
    if line.isEmpty then continue
    let j ← IO.ofExcept (Json.parse line)
    let name ← IO.ofExcept ((j.getObjVal? "spec").bind (·.getStr?))
    if let .ok (.str file) := j.getObjVal? "file" then
      match parseFiles (← readFiles file) with
      | .ok (p,_) => sources := (name,Source.of p) :: sources
      | .error (file,line,e) => throw (.userError s!"{file}: line {line}: {e}")
      continue
    let some p := sources.lookup name | throw (.userError s!"line {number}: unknown specification {name}")
    let verdict := match record p j with
      | .ok x => if x.replays p.spec then none else some
          (match x.play p.spec with | some _ => "the results differ" | none => "refused")
      | .error e => some e
    match verdict with
    | none => good := good + 1
    | some e =>
      bad := bad + 1
      if bad ≤ 10 then IO.println s!"line {number}: {name}: {e}: {(line.take 600)}"
  IO.println s!"{good} runs agree with the semantics, {bad} do not"
  return if bad == 0 then 0 else 1
