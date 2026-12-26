import Hence.Core.Refute.Saga
import Hence.Core.Spec.Quote

/-!
A story as a term of Lean. A term with thousands of calls is too large for Lean, but most of these calls differ in their numbers
only. So a long story is written as a few models of a call and a text with the numbers. `Story.good` checks what is read from it,
so nothing here has to be trusted.
-/
namespace Hence.Core.Refute
open Spec
deriving instance Lean.ToExpr for Reply
deriving instance Lean.ToExpr for Spec.Log
deriving instance Lean.ToExpr for Input
deriving instance Lean.ToExpr for Ctx
deriving instance Lean.ToExpr for Request
deriving instance Lean.ToExpr for Heard
deriving instance Lean.ToExpr for Step
deriving instance Lean.ToExpr for Entry
deriving instance Lean.ToExpr for Story
deriving instance Lean.ToExpr for Scene
deriving instance Lean.ToExpr for Saga

section
variable {m : Type → Type} [Monad m] (f : Nat → m Nat)

def storeM (l : Store) : m Store := l.mapM fun ((t,ks),v) => return ((t,← ks.mapM f),← f v)

def Request.mapM : Request → m Request
  | .call a v sig args trust => return .call (← f a) (← f v) sig (← args.mapM f) trust
  | .send a v gas => return .send (← f a) (← f v) gas
  | .create c slots args v => return .create c slots (← args.mapM f) (← f v)

def Heard.mapM (x : Heard) : m Heard := do
  let window ← match x.window with
    | some (l,ms) => pure (some (← storeM f l,ms))
    | none => pure none
  let reply ← match x.reply with
    | .returned vs => pure (.returned (← vs.mapM f))
    | .failed data => pure (.failed data)
  return ⟨← Request.mapM f x.request,window,reply,← storeM f x.store⟩

def Step.mapM (e : Step) : m Step := do
  let c := e.ctx
  let ctx : Ctx := {c with sender := ← f c.sender, self := ← f c.self, value := ← f c.value, balance := ← f c.balance, time := ← f c.time}
  let input ← match e.input with
    | .method s args => pure (.method s (← args.mapM f))
    | x => pure x
  let choices ← e.choices.mapM fun
    | some n => return some (← f n)
    | none => return none
  return ⟨ctx,input,← storeM f e.store,choices,← e.calls.mapM (Heard.mapM f),← storeM f e.after,← e.values.mapM f,
    ← e.logs.mapM fun l => return ⟨l.event,← l.args.mapM f⟩⟩

/-- Replaces all numbers of a call, in a fixed order. -/
def Entry.mapM (e : Entry) : m Entry := do
  return {← Step.mapM f e.toStep with inside := ← e.inside.mapM (·.mapM (Step.mapM f))}
end

def Entry.numbers (e : Entry) : List Nat :=
  ((e.mapM (m := StateM (List Nat)) fun n => do modify (n :: ·); return n).run []).2.reverse
/-- The model with these numbers. -/
def Entry.fill (e : Entry) (ns : List Nat) : Entry :=
  ((e.mapM (m := StateM (List Nat)) fun _ => modifyGet fun | n :: ns => (n,ns) | [] => (0,[])).run ns).1

/-- Each line of the text has the place of a model and then the numbers of a call. -/
def Story.written (t : Story) (models : List Entry) (text : String) : Story :=
  {t with entries := (text.splitOn "\n").filterMap fun line => match (line.splitOn " ").map fun x => x.toNat?.getD 0 with
    | k :: ns => models[k]?.map (·.fill ns)
    | [] => none}

/-- The story as a term, short even if there are many calls. -/
def Story.quote (t : Story) : Lean.Expr := Id.run do
  if t.entries.length ≤ 40 then return Lean.toExpr t
  let mut models : Array (Lean.Expr × Entry) := #[]
  let mut lines := #[]
  for e in t.entries do
    let model : Entry := e.fill []
    let shape := Lean.toExpr model
    let k ← match models.findIdx? (·.1 == shape) with
      | some k => pure k
      | none => models := models.push (shape,model); pure (models.size-1)
    lines := lines.push (" ".intercalate ((k :: e.numbers).map toString))
  return Lean.mkApp3 (.const ``Story.written []) (Lean.toExpr {t with entries := []}) (Lean.toExpr (models.toList.map (·.2)))
    (Lean.toExpr ("\n".intercalate lines.toList))

end Hence.Core.Refute
