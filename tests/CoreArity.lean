import Hence.Core.Arity
import Hence.Core.Exec.Verify

/-! A step that counts the arguments of a constant finds nothing any more once the constant gets another one, and nothing says so. Here each way to
count is wrong once and right once, and the check of the build has to name exactly the wrong ones. -/
open Lean Meta Hence.Core.Arity

namespace Count
/-- A request that has got a third field. The steps `two…` were written for the first two. -/
inductive Request where
  | call (target : Nat) (args : List Nat) (spare : Bool)
  | send (target : Nat)
  | stop

def twoArity (e : Expr) : Bool := e.isAppOfArity ``Request.call 2
def threeArity (e : Expr) : Bool := e.isAppOfArity ``Request.call 3

def twoLet (e : Expr) : Expr := let_expr Request.call t _ := e | e; t
def threeLet (e : Expr) : Expr := let_expr Request.call t _ _ := e | e; t

def twoRow (e : Expr) : Option Expr := match e.getAppFnArgs with | (``Request.call,#[t,_]) => some t | _ => none
def threeRow (e : Expr) : Option Expr := match e.getAppFnArgs with | (``Request.call,#[t,_,_]) => some t | _ => none

def twoSpine : Expr → Option Expr | .app (.app (.const ``Request.call _) t) _ => some t | _ => none
def threeSpine : Expr → Option Expr | .app (.app (.app (.const ``Request.call _) t) _) _ => some t | _ => none

/-- The request stands inside of another pattern, whose own number is right. -/
def twoInside (e : Expr) : Option Expr := match e.getAppFnArgs with | (``Eq,#[_,_,.app (.app (.const ``Request.call _) t) _]) => some t | _ => none
def threeInside (e : Expr) : Option Expr :=
  match e.getAppFnArgs with | (``Eq,#[_,_,.app (.app (.app (.const ``Request.call _) t) _) _]) => some t | _ => none

/-- The whole expression is the constant. It had no field before. -/
def noConst (e : Expr) : Bool := e.isConstOf ``Request.call
def goodConst (e : Expr) : Bool := e.isConstOf ``Request.stop
def noAlone : Expr → Bool | .const ``Request.call _ => true | _ => false
def goodAlone : Expr → Bool | .const ``Request.stop _ => true | _ => false
/-- The head of a term, and its arguments stand behind it. -/
def goodHead (e : Expr) : Bool := e.getAppFn.isConstOf ``Request.call

def twoSize (e : Expr) : Bool := match e.getAppFn with | .const n _ => n == ``Request.call && e.getAppArgs.size == 2 | _ => false
def threeSize (e : Expr) : Bool := match e.getAppFn with | .const n _ => n == ``Request.call && e.getAppArgs.size == 3 | _ => false

/-- Nobody sees this one before it runs, and a `try` around it hides the error. -/
def twoBuilt (t args : Expr) : MetaM Expr := mkAppM ``Request.call #[t,args]
def threeBuilt (t args spare : Expr) : MetaM Expr := mkAppM ``Request.call #[t,args,spare]

/-- Inside of a function that is defined in the step itself. -/
def twoWithin (es : List Expr) : MetaM (List Expr) := do
  let mut out := []
  for e in es do
    let good := fun (e : Expr) => e.isAppOfArity ``Request.send 1 || e.isAppOfArity ``Request.call 2
    if good (← instantiateMVars e) then out := e :: out
  return out
end Count

/-- All wrong ones, no right one, and each with the place and both numbers. -/
def wrong : MetaM Unit := do
  let ps ← all fun c => (`Count).isPrefixOf c
  let found ← (← faults ps).mapM (·.toString)
  let twos := ["Arity","Let","Row","Spine","Inside","Size","Built","Within"].map ("two" ++ ·,2)
  let all := twos ++ [("noConst",0),("noAlone",0)]
  for (x,n) in all do
    let some m := found.find? fun m => (m.splitOn s!"Count.{x} ").length == 2 | throwError "nobody notices {x}: {found}"
    unless m.startsWith "this file, line " && (m.splitOn "Count.Request.call").length == 2 && (m.splitOn s!"{n} arguments, and it has 3").length == 2 do
      throwError "the message does not say what is wrong: {m}"
  unless found.size == all.length do throwError "somebody is accused who is right: {found}"
  for x in ["Arity","Let","Row","Spine","Inside","Size","Built"] do
    unless ps.any fun p => p.decl.toString.startsWith s!"Count.three{x}" && p.const == ``Count.Request.call && p.args == 3 do
      throwError "the right number of {x} is not read"
#eval wrong

/-- An entry that allows a part of the arguments holds for this number only. -/
def allowed : MetaM Unit := do
  for (c,n,all) in partly do
    unless (← arity (← getConstInfo c)).1 == all do throwError "{c} has another number now"
    unless (← Place.fault? ⟨`x,c,n,false⟩).isNone do throwError "{c} is not allowed with {n}"
    if n != 1 && (← Place.fault? ⟨`x,c,n-1,false⟩).isNone then throwError "{c} is allowed with fewer than {n}"
#eval allowed

/-- The engine itself is read, and not only what the test wrote down. -/
def engine : MetaM Unit := do
  let ps ← all fun c => (`Hence.Core.Verify).isPrefixOf (privateToUserName c)
  unless ps.any fun p => p.const == ``Hence.Core.Spec.Request.call && !p.builds do throwError "the step that learns from a call is not read"
#eval engine
