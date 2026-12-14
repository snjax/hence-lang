import FormalEVM.DSL.Inventory.Core
import FormalEVM.DSL.Source.Methods

/- Parse only data. Shared expression, binding, transition and ABI rules
   produce an ordinary Contract before the supported actions are recognized.
   The final comparison retains every statement, including all guards. -/
namespace FormalEVM.DSL.Inventory
open Source

private def assignments (xs : List String) :
    Nat → Tokens → Except String (List (String × Nat) × Tokens)
  | 0, _ => .error "unterminated constructor"
  | _+1, "}" :: rest => .ok ([],rest)
  | n+1, x :: "=" :: v :: more => do
    unless xs.contains x do throw ("unknown initial slot " ++ x)
    let amount ← literal v
    let (ps,rest) ← assignments xs n more
    return ((x,amount) :: ps,rest)
  | _, _ => .error "expected a literal assignment inside constructor()"

private def start (slots : List String) (ts : Tokens) :
    Except String (List (String × Nat) × Tokens) := do
  if let "constructor" :: "(" :: ")" :: "{" :: more := ts then
    return ← assignments slots (slots.length+1) more
  return ([],ts)

/-- A declaration can spell out the total, in slot order. If omitted, the
    invariant is inferred from the initial assignments including all zeros. -/
private def totalAssertion (xs : List String) (total : Nat) (ts : Tokens) :
    Except String Tokens := do
  let "invariant" :: more := ts | return ts
  let lhs := List.intercalate ["+"] (xs.map (fun x => [x]))
  let "==" :: n :: rest := more.drop lhs.length | throw "expected invariant x + y == total"
  unless more.take lhs.length == lhs do throw "list all slots in declaration order"
  unless (← literal n) == total do throw "invariant disagrees with constructor"
  return rest

def declarations (raw : List Nat) : Except String (Contract × List (String × Nat)) := do
  let "contract" :: name :: "{" :: ts ← tokenize raw | throw "expected contract name {"
  fresh {} [] name
  let (slots,addresses,env,ts) ← state {} (ts.length+1) [] ts
  unless !slots.isEmpty && addresses.isEmpty && !slots.contains "constructor" do
    throw "expected state declarations of type Nat"
  let (ps,ts) ← start slots ts
  let total := balance slots (initialState ps)
  let ts ← totalAssertion slots total ts
  let ms ← plainMethods {} false env (ts.length+1) ts
  unless !ms.isEmpty && ms.all (·.name != "constructor") do throw "expected external methods"
  return ({name, scalars := slots, creation := ps.map assign, methods := ms,
           invariants := [.holds (.eq (sumExpr slots) (.lit total))]},ps)

private def entry (m : Method) : Except String Entry := do
  let op ← match m.body, m.result with
    | [], .scalar x => pure (Action.read x)
    | [_,⟨_,.write (.scalar x) _⟩,⟨_,.write (.scalar y) _⟩],_ => pure (Action.move x y)
    | _,_ => throw ("expected a read or a guarded transfer in " ++ m.name)
  let e := Entry.mk m.name op
  unless e.method == m do
    throw ("expected a scalar view or require n <= src followed by src -= n and dst += n in " ++ m.name)
  return e

private def recognize (c : Contract) (ps : List (String × Nat)) : Except String Scheme :=
  match c.methods.mapM entry with
  | .error e => .error e
  | .ok es =>
    let d : Scheme := ⟨c.name,c.scalars,ps,es⟩
    if d.Valid then
      if c = d.contract then .ok d else .error "contract structure changed during recognition"
    else .error "invalid inventory, duplicate name, overlapping transfer or total beyond uint256"

def parse (raw : List Nat) : Except String Scheme :=
  match declarations raw with
  | .error e => .error e
  | .ok (c,ps) => recognize c ps

structure Translation (raw : List Nat) (d : Scheme) : Prop where
  decoded : (parse raw).toOption = some d
  valid : d.Valid

theorem Translation.unique {raw : List Nat} {d e : Scheme} (h : Translation raw d)
    (g : Translation raw e) : d = e :=
  Option.some.inj (h.decoded.symm.trans g.decoded)

theorem Translation.model {raw : List Nat} {d : Scheme} (h : Translation raw d) :
    (declarations raw).toOption = some (d.contract,d.initial) := by
  have decoded := h.decoded
  unfold parse at decoded
  cases src : declarations raw with
  | error e =>
    rw [src] at decoded
    contradiction
  | ok pair =>
    obtain ⟨c,ps⟩ := pair
    rw [src] at decoded
    change (recognize c ps).toOption = some d at decoded
    unfold recognize at decoded
    split at decoded
    · contradiction
    · dsimp only at decoded
      split at decoded
      · split at decoded
        · next eq =>
            change some _ = some d at decoded
            rw [← Option.some.inj decoded]
            exact congrArg (fun a => some (a,ps)) eq
        · contradiction
      · contradiction

end FormalEVM.DSL.Inventory
