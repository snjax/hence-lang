import FormalEVM.IR.Auto.ServiceEarlyBody
import FormalEVM.IR.Auto.ServiceGuardPrefix
import FormalEVM.IR.Auto.ServiceRefusal

/-! Bind early branch failures to the original demands. The same check works
    for reordered conditions, shared prefixes and the empty entry. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open DSL.Service EVM World.Execution ServiceGuardPrefix

structure Early where
  entry : Option Endpoint
  guards : List Guard

namespace Early

def target (r : Early) : Target :=
  match r.entry with
  | some e => .named e.name
  | none => .empty

def present (gs : List Guard) (n : Nat) (b : Body) : Bool :=
  gs.all fun g => within n g && decide (g.demand ∈ Conjunction.initial b)

def check (p : Program) (r : Early) : Bool :=
  match r.entry with
  | some e => decide (e ∈ p.endpoints) &&
    match p.method e.name with
    | some m => present r.guards e.types.length m.body
    | none => false
  | none => match p.receive with
    | some b => present r.guards 0 b
    | none => false

def linked (raw : List Nat) (deps : Imports) (rows : List Early) : Bool :=
  match parse raw deps with
  | .ok p => rows.all (check p)
  | .error _ => false

variable {p : Program} {d : Snapshot} {args : List Nat} {n : Nat} {b : Body}
  {gs : List Guard} {raw : List Nat} {deps : Imports} {code : Bytes} {q : Bucket.Plan}
  {ts : Targets} {receiver : Nat} {rows : List Early}

private theorem stops (words : args = ServiceRoute.values d.input.data 4 n)
    (ok : present gs n b = true) (bad : ¬passes d gs)
    (st : DSL.State) (static : Bool) (out : List DSL.Ty) (rs : List Answer) :
    b.run out (DSL.Exchange.Full.Liquidity.frame (frameEnv d) st d.caller args static)
      {pending := rs} = DSL.Service.reject rs := by
  have failed : ∃ g ∈ gs, ¬g.holds d := by
    clear ok
    induction gs with
    | nil => exact absurd trivial bad
    | cons g gs ih =>
      by_cases yes : g.holds d
      · obtain ⟨h,m,no⟩ := ih fun tail => bad ⟨yes,tail⟩
        exact ⟨h,List.mem_cons_of_mem _ m,no⟩
      · exact ⟨g,List.mem_cons_self,yes⟩
  obtain ⟨g,mem,no⟩ := failed
  obtain ⟨bound,has⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok g mem)
  apply Conjunction.fails (e:=g.clause) (of_decide_eq_true has)
  intro passed
  apply no
  have get {i : Nat} (lt : i < n) : args[i]? = some (arg d i) := by
    rw [words,List.getElem?_eq_getElem (by simpa)]
    simp [ServiceRoute.values,arg]
  cases g <;> simp only [within,decide_eq_true_eq] at bound
  all_goals
    simp only [Guard.clause,DSL.Expr.eval,DSL.Exchange.Full.Liquidity.frame] at passed
    try rw [get bound] at passed
    simpa [Guard.holds,frameEnv,DSL.Ambient.inject,Nat.pos_iff_ne_zero] using passed

def Selected (r : Early) (i : Input) : Prop :=
  match r.entry with
  | some e => Region.sig i = ServiceRoute.tag e
  | none => i.data = []

def Failures (raw : List Nat) (deps : Imports) (code : Bytes) (rows : List Early) : Prop :=
  ∀ {p : Program}, Translation raw deps p → ∀ r ∈ rows, ∀ {j : State} {f : World.Frame},
    j.ledger.code f.codeAt = code → World.Calls.precompile f.codeAt = false →
    (ServiceRoute.route p (World.Pure.input f)).1 = r.target →
    ¬passes (snapshot (start j f)) r.guards → Rejected p j f

theorem certify (c : Certificate raw deps code q ts receiver)
    (checked : linked raw deps rows = true)
    (paths : ∀ {p}, Translation raw deps p → ∀ r ∈ rows, ∀ {j : State} {f : World.Frame},
      j.ledger.code f.codeAt = code → World.Calls.precompile f.codeAt = false →
      r.Selected (World.Pure.input f) → ¬passes (snapshot (start j f)) r.guards → refused j f) :
    Failures raw deps code rows := by
  intro p src r mem j f img native key bad
  obtain ⟨_,parsed,valid,_,_,_,link⟩ := c.elaborated
  cases Translation.unique src parsed
  unfold linked at checked
  rw [translated src] at checked
  have ok := List.all_eq_true.mp checked r mem
  have evm (hit : r.Selected (World.Pure.input f)) : refused j f :=
    paths src r mem img native hit bad
  cases r with
  | mk entry gs =>
    cases entry with
    | none =>
      have empty := ServiceRoute.empty_iff.mp key
      refine Rejected.of valid (ServiceRoute.empty empty) (evm empty) ?_
      intro st answers d
      cases recv : p.receive with
      | none => simp [check,recv] at ok
      | some body =>
        simp only [check,recv] at ok
        simp only [Program.execute,recv]
        exact stops (d:=d) (n:=0) (args:=[]) (by simp [ServiceRoute.values])
          ok bad st f.readOnly [] answers
    | some e =>
      obtain ⟨member,ok⟩ := Bool.and_eq_true_iff.mp ok
      have entry : e ∈ p.endpoints := of_decide_eq_true member
      obtain ⟨args,route⟩ : ∃ args, ServiceRoute.route p (World.Pure.input f) = (.named e.name,args) :=
        ⟨_,Prod.ext key rfl⟩
      obtain ⟨long,hit,decoded⟩ := (ServiceRoute.named_iff valid
        (GatedService.distinct c.checked link) entry).mp route
      have words := ((ServiceRoute.decode_iff long).mp decoded).2.2
      refine Rejected.of valid route (evm hit) ?_
      intro st answers d
      cases find : p.method e.name with
      | none => simp [find] at ok
      | some m =>
        simp only [find] at ok
        unfold Program.method at find
        have matchesName := List.find?_some find
        have same : m.name = e.name := eq_of_beq matchesName
        have base := (selectEntry (e:=m) valid (List.mem_of_find?_eq_some find)).1
        rw [same] at base
        simp only [Program.execute,base,Program.method,find,DSL.Service.Entry.execute]
        split
        · exact stops (d:=d) words ok bad st f.readOnly m.outputs answers
        · rfl

end Early

theorem CheckedPath.denied {d : Snapshot} {code : Bytes} {a : EVM.Frame}
    {ok : Prop} {pc bad : Nat} {stack : List Nat}
    (path : CheckedPath code d a ok pc bad stack) (no : ¬ok) : Reach code d a bad := by
  unfold CheckedPath at path
  rw [ite_eq_right no] at path
  exact path

end FormalEVM.IR.Auto.ServiceReplay
