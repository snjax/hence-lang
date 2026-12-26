import Hence.Core.Spec.Meaning

/-!
What a protocol assumes about contracts that it does not know. An assumption is
a law about one answer: a condition on the arguments and the results of a call.
It says nothing about the state of anybody. A certificate promises nothing from
the first answer that breaks a law, and everything before it.
-/
namespace Hence.Core.Spec

/-- The condition speaks only about the first `n` variables, here the arguments and results. -/
def Expr.about (n : Nat) : Expr → Bool
  | .lit _ => true
  | .var i => i < n
  | .ctx _ | .read .. => false
  | .op _ x y => x.about n && y.about n
  | .ite c x y => c.about n && x.about n && y.about n

/-- These results obey the law. A condition without a value is not obeyed. -/
def lawful (law : Expr) (args results : List Nat) : Bool := law.eval .empty nobody (args ++ results) == some 1

/-- The reply does not break an assumption. A failed call never does. -/
def Request.keeps : Request → Reply → Bool
  | .call _ _ _ args (.assumed _ law), .returned vs => lawful law args vs
  | _, _ => true

def Exchange.keeps (x : Exchange) : Bool := x.request.keeps x.reply

/-- The calls of an execution up to the first answer that breaks an assumption, this one included.
    They follow the specification without any assumption. After them nothing is promised. -/
def trusted : List Exchange → List Exchange
  | [] => []
  | x :: xs => if x.keeps then x :: trusted xs else [x]

theorem trusted_all {xs : List Exchange} (h : ∀ x ∈ xs, x.keeps = true) : trusted xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [trusted,ite_eq_left (h x List.mem_cons_self),ih fun y m => h y (List.mem_cons_of_mem _ m)]

/- ## Examples -/

/-- Some answer obeys the law, whatever the arguments are. Without this a certificate would be empty. -/
def Satisfiable (m : Signature) (law : Expr) : Prop :=
  ∀ args, accepts m.inputs args = true → ∃ vs, accepts m.outputs vs = true ∧ lawful law args vs = true

/-- Numbers next to the values of all parts of the law that these arguments determine, and their quotients. -/
private def Expr.near (args : List Nat) (e : Expr) : List Nat :=
  let rec parts : Expr → List Expr
    | .op o x y => .op o x y :: parts x ++ parts y
    | .ite c x y => .ite c x y :: parts c ++ parts x ++ parts y
    | e => [e]
  let ns := ((parts e).filterMap (·.eval .empty nobody args)).eraseDups
  let ns := ns ++ ns.flatMap fun a => (ns.filter (· != 0)).map (a / ·)
  ([1,0,2] ++ ns.flatMap fun n => [n,n+1,n-1]).eraseDups

private def Slot.pick (s : Slot) (ns : List Nat) : List Nat :=
  let top := match s.ty.bound with | some b => b-1 | none => 2^256-1
  (ns ++ [top,2^255-1]).eraseDups.filter s.accepts

/-- The first combination that passes the test. -/
private def search (test : List Nat → Bool) : List (List Nat) → List Nat → Option (List Nat)
  | [], picked => let vs := picked.reverse; if test vs then some vs else none
  | ns :: rest, picked => ns.findSome? fun n => search test rest (n :: picked)

/-- An answer to these arguments that obeys the law, among the numbers that occur in it. -/
def answer (m : Signature) (law : Expr) (args : List Nat) : Option (List Nat) :=
  let near := law.near args
  let slots := flat m.outputs
  search (lawful law args) (slots.map fun s => let ns := s.pick near; if slots.length = 1 then ns else ns.take 8) []

/-- Arguments of every size, all combinations if there are few. -/
def samples (m : Signature) (law : Expr) : List (List Nat) :=
  let ns := (flat m.inputs).map (·.pick (law.near []))
  if ns.length ≤ 2 then ns.foldr (fun xs rest => xs.flatMap fun x => rest.map (x :: ·)) [[]]
  else (List.range (ns.foldl (max · ·.length) 0)).map fun i => ns.map fun xs => (xs[i]?).getD (xs.headD 0)

/-- An example of the arguments and the answer, or arguments for which none was found. -/
def example? (m : Signature) (law : Expr) : Except (List Nat) (List Nat × List Nat) := do
  let rows ← (samples m law).mapM fun args => match answer m law args with
    | some vs => .ok (args,vs)
    | none => .error args
  match rows with
  | row :: _ => .ok row
  | [] => .error []

theorem answer_lawful {m : Signature} {law : Expr} {args vs : List Nat} (h : answer m law args = some vs) :
    lawful law args vs = true := by
  have go : ∀ (test : List Nat → Bool) (rows : List (List Nat)) (picked vs : List Nat),
      search test rows picked = some vs → test vs = true := by
    intro test rows
    induction rows with
    | nil => intro picked vs h; simp only [search] at h; split at h <;> simp_all
    | cons ns rest ih =>
      intro picked vs h
      obtain ⟨n,_,h⟩ := List.exists_of_findSome?_eq_some h
      exact ih _ vs h
  exact go _ _ _ vs h

/- ## The assumptions of a contract -/

structure Assumption where
  name : String
  method : Signature
  law : Expr
  deriving Repr, DecidableEq

def Step.assumes : Step → List Assumption
  | .call _ m _ _ (.assumed name law) _ _ => if law == .lit 1 then [] else [⟨name,m,law⟩]
  | _ => []

def Body.assumes : Body → List Assumption
  | .stop | .ret _ => []
  | .step _ _ s rest => s.assumes ++ rest.assumes
  | .branch _ _ yes no rest => yes.assumes ++ no.assumes ++ rest.assumes
  | .inline _ _ _ _ body rest => body.assumes ++ rest.assumes

end Spec

/-- An answer that a certified contract can give: its specification allows it in some valid state.
    The state may be another one at the next call. So its invariants hold for its answers, and
    this is proved and not assumed. -/
def Spec.Answers (p : Spec) (signature : String) (args results : List Nat) : Prop :=
  ∃ s c calls r, Spec.Valid p s ∧ (p.enter s c (.method signature args)).Permits calls (.success r) ∧ r.values = results

/-- What the calls of this contract rely on. An assumption about a method that it never calls is not here. -/
def Spec.assumes (p : Spec) : List Spec.Assumption :=
  ((p.creation :: p.methods ++ p.receive.toList).flatMap (·.body.assumes)).eraseDups

end Hence.Core
