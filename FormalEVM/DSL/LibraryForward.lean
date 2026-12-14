import FormalEVM.DSL.StaticForward

/-! Closed input grammar for an ordered public subset of a binary library.
Each declaration denotes one view and one call to the same certified peer. -/
namespace FormalEVM.DSL.LibraryForward

structure Spec where
  name : String
  target : String
  methods : List String
  deriving DecidableEq, Repr

private def views : Nat → List String → Spec → Except String Spec
  | 0, _, _ => .error "method list exceeds token budget"
  | _+1, ["}"], s =>
    if s.methods.length < 2 then .error "expected multiple library views"
    else .ok {s with methods := s.methods.reverse}
  | fuel+1, "external" :: "view" :: name :: "(" :: x :: ":" :: "Nat" :: "," ::
      y :: ":" :: "Nat" :: ")" :: "via" :: target :: "certified" :: ts, s => do
    unless [name,x,y,target].all BinarySource.identifier && x != y do
      throw "expected names and two distinct Nat arguments"
    unless s.target.isEmpty || s.target == target do throw "expected a single certified library"
    if s.methods.contains name then throw "duplicate forwarded method"
    views fuel ts {s with target, methods := name :: s.methods}
  | _, _, _ => .error "expected external view method(x: Nat, y: Nat) via Library certified"

def parse (raw : List Nat) : Except String Spec := do
  let (name,ts) ← BinarySource.header raw
  views (ts.length+1) ts ⟨name,"",[]⟩

def description (raw : List Nat) := (parse raw).toOption.getD ⟨"","",[]⟩

def Spec.member (s : Spec) (m : String) : StaticForward.Spec :=
  ⟨s.name,m,2,s.target,.certified⟩

def Spec.contract (s : Spec) (a : Nat) : Contract :=
  {name := s.name, methods := s.methods.map fun m => (s.member m).forward a}

theorem admits {s : Spec} {a : Nat} {m : String} {c : Context} {r : Reply}
    (valid : (s.contract a).valid = true)
    (found : (s.contract a).method m = some ((s.member m).forward a))
    (addr : Ty.address.fits a = true)
    (caller : Ty.address.fits c.sender = true) (args : StaticForward.Args c.args 2)
    (hr : Forward.WellFormed r) (out : Outcome) (state : State) :
    (s.contract a).admits m c [r] out state ↔
      out = (s.member m).outcome a c.args r ∧ state = c.read := by
  have inv (st) := Contract.stateless_invariant (contract := s.contract a) rfl rfl st
  simp [Contract.admits,valid,caller,found,StaticForward.action (s := s.member m) addr args hr,inv]
  cases r <;> simp [Plan.realizes,StaticForward.Spec.outcome,StaticForward.replyResult,
    Equations.nil_iff,inv,eq_comm]

end FormalEVM.DSL.LibraryForward
