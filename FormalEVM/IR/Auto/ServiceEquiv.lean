import FormalEVM.IR.Auto.ServicePrefixEquiv
import FormalEVM.DSL.Service.Route
import FormalEVM.DSL.Service.Source
import FormalEVM.DSL.Service.Json

/-! Compare two complete services by their public surface and executable
    relations. A client may reorder or duplicate pure, untyped checks only
    within the same uninterrupted block. -/
namespace FormalEVM.DSL.Service

structure Equivalence (p q : Program) : Prop where
  base : p.base = q.base
  events : p.events = q.events
  valid : p.valid = true
  endpoints : p.endpoints = q.endpoints
  abi : p.abiJson.compress = q.abiJson.compress
  route : ∀ selector bytes, p.route selector bytes = q.route selector bytes
  execute : ∀ target env ctx rs, p.execute target env ctx rs = q.execute target env ctx rs
  admits : ∀ target env ctx rs out post,
    p.admits target env ctx rs out post ↔ q.admits target env ctx rs out post

namespace Equivalence

private def sameEntry (x y : Option Entry) : Bool :=
  match x,y with
  | some u,some v => PrefixEquiv.matchesEntry u v
  | none,none => true
  | _,_ => false

private def names (p q : Program) := (p.methods ++ q.methods).map Entry.name

private def sameReceive : Option Body → Option Body → Bool
  | some x, some y => PrefixEquiv.agrees x y
  | none, none => true
  | _, _ => false

def check (p q : Program) : Bool :=
  decide (p.base = q.base ∧ p.events = q.events ∧ p.endpoints = q.endpoints ∧
    p.abiJson.compress = q.abiJson.compress ∧ sameReceive p.receive q.receive = true ∧
    p.valid = true ∧ q.valid = true) &&
    (names p q).all (fun s => sameEntry (p.method s) (q.method s))

private theorem missing {p : Program} {s : String}
    (h : s ∉ p.methods.map Entry.name) : p.method s = none := by
  apply List.find?_eq_none.mpr
  intro e mem
  simp only [beq_iff_eq]
  exact fun eq => h (List.mem_map.mpr ⟨e,mem,eq⟩)

theorem sound {p q : Program} (ok : check p q = true) : Equivalence p q := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨base,events,eps,abi,rcv,v,w⟩,each⟩ := ok
  have entry (s : String) : sameEntry (p.method s) (q.method s) = true := by
    by_cases mem : s ∈ names p q
    · exact each s mem
    simp only [names,List.map_append,List.mem_append,not_or] at mem
    rw [missing mem.1,missing mem.2]
    rfl
  have run (target : Target) (env : Ambient) (c : Context) (rs : List Answer) :
      p.execute target env c rs = q.execute target env c rs := by
    cases target with
    | invalid => rfl
    | empty =>
      cases hp : p.receive <;> cases hq : q.receive <;>
        simp only [hp,hq,sameReceive,Bool.false_eq_true] at rcv
      · simp only [Program.execute,hp,hq]
      · simp only [Program.execute,hp,hq,PrefixEquiv.agrees_run rcv]
    | named s =>
      have h := entry s
      cases hp : p.method s <;> cases hq : q.method s <;>
        simp only [hp,hq,sameEntry,Bool.false_eq_true] at h
      · simp only [Program.execute,base,hp,hq]
      · simp only [Program.execute,base,hp,hq,PrefixEquiv.execute h]
  refine ⟨base,events,v,eps,abi,fun _ _ => ?_,run,fun _ _ _ _ _ _ => ?_⟩
  · simp only [Program.route,eps]
  · simp only [Program.admits,base,run,v,w]

/-- An untrusted optimizer can reuse a previously certified implementation
only if all the method semantics and ABI still agree after linking. -/
def accepts (raw : List Nat) (imports : Imports) (q : Program) : Bool :=
  (parse raw imports).toOption.any (check · q)

theorem accepted {raw : List Nat} {imports : Imports} {q : Program}
    (ok : accepts raw imports q = true) :
    ∃ p, Translation raw imports p ∧ Equivalence p q := by
  unfold accepts at ok
  cases parsed : (parse raw imports).toOption with
  | none => rw [parsed] at ok; contradiction
  | some p =>
    rw [parsed] at ok
    exact ⟨p,⟨parsed⟩,sound ok⟩

end Equivalence
end FormalEVM.DSL.Service
