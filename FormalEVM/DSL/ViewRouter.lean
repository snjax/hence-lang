import FormalEVM.DSL.StaticForward

/-! Public views on one peer. Each entry carries its own ABI and, optionally,
a relation on successful replies. The original expression tokens are retained
for the human-readable report. -/
namespace FormalEVM.DSL.ViewRouter
open StaticForward

structure View where
  spec : Spec
  names : List String
  claim : List String
  deriving DecidableEq, Repr

structure Group where
  name : String
  target : String
  entries : List View
  deriving DecidableEq, Repr

private def views : Nat → List String → Group → Except String Group
  | 0, _, _ => .error "method list exceeds token budget"
  | _+1, ["}"], s =>
    .ok {s with entries := s.entries.reverse}
  | fuel+1, "external" :: "view" :: method :: ts, s => do
    let (ps,"via" :: target :: ts) ← Source.arguments (Source.parameter {}) ts
      | throw "expected via ContractName"
    unless [method,target].all BinarySource.identifier do throw "expected method and contract names"
    unless s.target.isEmpty || s.target == target do throw "expected a single peer"
    if s.entries.any (·.spec.method == method) then throw "duplicate forwarded method"
    unless ps.length ≤ 7 && ps.all (·.kind == .nat) do throw "expected up to seven Nat parameters"
    let env ← Source.parameters {} [] ps false
    let (mode,claim,tail) ← match ts with
      | "certified" :: rest => pure (Mode.certified,[],rest)
      | "assume" :: "result" :: "=" :: xs => do
        let (v,rest) ← Source.value {} env xs
        pure (Mode.assumed (← v.nat),xs.take (xs.length-rest.length),rest)
      | _ => pure (Mode.abi,[],ts)
    let item : View := ⟨⟨s.name,method,ps.length,target,mode⟩,ps.map (·.name),claim⟩
    views fuel tail {s with target, entries := item :: s.entries}
  | _, _, _ => .error "expected external view method(args) via Peer [certified | assume result = expression]"

def readViews (raw : List Nat) : Except String Group := do
  let (name,ts) ← BinarySource.header raw
  views (ts.length+1) ts ⟨name,"",[]⟩

def Group.linked (g : Group) := g.entries.all (·.spec.mode == .certified)

def parse (raw : List Nat) : Except String Group := do
  let g ← readViews raw
  if g.entries.isEmpty || (!g.linked && g.entries.length < 2) then
    throw "expected multiple external views or a certified view"
  if !g.linked && g.entries.any (·.spec.mode == .certified) then
    throw "all forwarded views must be certified when linking a peer package"
  return g

def description (raw : List Nat) := (parse raw).toOption.getD ⟨"","",[]⟩

def Group.rows (s : Group) := s.entries.map View.spec

def Group.contract (s : Group) (a : Nat) : Contract :=
  {name := s.name, methods := s.rows.map fun m => m.forward a}

theorem admits {g : Group} {s : Spec} {a : Nat} {c : Context} {r : Reply}
    (valid : (g.contract a).valid = true) (single : (s.contract a).valid = true)
    (found : (g.contract a).method s.method = some (s.forward a))
    (out : Outcome) (state : State) :
    (g.contract a).admits s.method c [r] out state ↔
      (s.contract a).admits s.method c [r] out state := by
  have one : (s.contract a).method s.method = some (s.forward a) := by
    simp [Contract.method,Spec.contract,Spec.forward,Spec.signature]
  have inv (st) := Contract.stateless_invariant (contract := g.contract a) rfl rfl st
  have small (st) := Contract.stateless_invariant (contract := s.contract a) rfl rfl st
  simp [Contract.admits,valid,found,inv,single,one,small,Plan.realizes]

end FormalEVM.DSL.ViewRouter
