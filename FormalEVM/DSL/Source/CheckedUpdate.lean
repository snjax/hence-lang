import FormalEVM.DSL.Source.Pipeline
import FormalEVM.DSL.Fixed.Core

/-! A checked update computes a batch of replacements from one snapshot.
    Direct field names in the return expression denote the committed values.
    A bound local keeps the value it captured before the assignments. -/
namespace FormalEVM.DSL.Checked

structure Update extends Pipeline where
  signed : List Nat := []
  fields : List String
  viewOnly : Bool
  timed : Bool
  writes : List (String × Expr)
  deriving Repr

def Update.signature (s : Update) : Fixed.Header :=
  ⟨s.method, (List.range s.names.length).map fun i =>
      .scalar (if s.signed.contains i then .int128 else .uint),
    [.scalar .uint], s.viewOnly⟩

/-- A Nat via int128 must be a canonical *nonnegative* index. This is
    intentionally stricter than decoding a general signed ABI argument. -/
def Update.accepts (s : Update) (args : List Nat) :=
  s.signed.all (fun k => decide (args[k]?.getD 0 < 2^127))

theorem Update.index_iff (n : Nat) :
    n < 2^127 ↔ Fixed.Atom.int128.accepts n ∧ Fixed.index (Fixed.signed n) (2^127) = some n := by
  constructor
  · intro valid
    have h : Fixed.Atom.int128.accepts n := by simp [Fixed.Atom.accepts,valid]
    exact ⟨h,by rw [Fixed.signed_index h (Nat.le_refl _),ite_eq_left valid]⟩
  · intro h
    exact (Fixed.index_iff.mp h.2).2

def Update.indices (s : Update) := s.writes.map fun w => s.fields.idxOf w.1

def Update.outputs (s : Update) := s.writes.map Prod.snd ++ [s.result]

def Update.run (es : List Expr) : List Stage → List Nat → Option (List Nat)
  | [], a => gather a es
  | s::ss, a => s.eval a >>= run es ss

/-- The last word is returned and all preceding words are writes in source order. -/
def Update.eval (s : Update) (fields : List Nat) (time : Nat) (args : List Nat) :=
  run s.outputs s.stages (fields ++ (if s.timed then [time] else []) ++ args)

end FormalEVM.DSL.Checked

namespace FormalEVM.DSL.Source.CheckedUpdate
open Checked (expression)
open Prepared (Bindings substitute size)

private def declarations : Nat → List String → List String →
    Except String (List String × List String)
  | n+1, slots, "state"::x::":"::"Nat"::ts => do
    unless Pipeline.fresh slots x && x != "state" do throw "expected a fresh state field"
    declarations n (slots ++ [x]) ts
  | _, [], _ => .error "expected state fields"
  | _, slots, ts => .ok (slots,ts)

private def writes (slots : List String) (env : Bindings) :
    Nat → Bindings → List String → Except String (Bindings × List String)
  | k+1, ws, x::"="::ts => do
    unless slots.contains x && !(ws.map Prod.fst).contains x do
      throw "expected one assignment per written state field"
    let (e,rest) ← expression (env.map Prod.fst) ts
    let rhs ← substitute env e
    unless size rhs ≤ 512 do throw "expanded write exceeds 512 nodes"
    writes slots env k (ws ++ [(x,rhs)]) rest
  | _, [], _ => .error "expected a state assignment"
  | _, ws, "return"::ts => .ok (ws,ts)
  | _, _, _ => .error "expected state assignments followed by return"

private def ambient : List String → List String
  | "block"::"."::"timestamp"::ts => "block.timestamp" :: ambient ts
  | t::ts => t :: ambient ts
  | [] => []

def parse (raw : List Nat) : Except String Checked.Update := do
  let (contract,ts) ← BinarySource.header raw
  let (fields,rest) ← declarations 15 [] ts
  let (viewOnly,rest) := match rest with
    | "external"::"view"::ts => (true,"external"::ts)
    | other => (false,other)
  let (method,names,signed,ts) ← Checked.wireHead rest "{" true
  unless names.all (Pipeline.fresh fields) do throw "reserved or shadowed parameter"
  let ts := ambient ts
  let timed := ts.contains "block.timestamp"
  let keys := fields ++ (if timed then ["block.timestamp"] else []) ++ names
  unless keys.length ≤ 16 do throw "expected up to 16 fields and arguments combined"
  let body ← Pipeline.statements 64 keys keys (Pipeline.args keys) [] ts
  let (changes,ts) ← if viewOnly then do
      let "return"::ts := body.rest | throw "expected return in checked view"
      pure ([],ts)
    else writes fields body.env fields.length [] body.rest
  -- The first binding wins. A reference to a field in a right hand side
  -- above still used body.env, even after an earlier textual assignment.
  let post := changes ++ body.env
  let (e,["}","}"]) ← expression (post.map Prod.fst) ts | throw "expected end of method"
  let result ← Pipeline.guarded body.checks (← substitute post e)
  return {contract,method,names,signed,result,fields,viewOnly,timed,writes := changes,stages := body.stages}

end FormalEVM.DSL.Source.CheckedUpdate
