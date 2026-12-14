import FormalEVM.Proof.ViewRouter.Run

/-! The complete public surface of a read-only ABI client. The peer code and
its behaviour are unrestricted. Result equations are conditional corollaries. -/
namespace FormalEVM.Proof.ViewRouter
open World World.Execution DSL.ViewRouter DSL.StaticForward
open StaticForward (widths selector level Refines Assumes ctx)
open IR.Region (charge sig lookup)
set_option maxHeartbeats 500000

def bad (g : Group) := 5+11*g.rows.length
def arm (g : Group) (s : Spec) :=
  bad g + 4 + 64 * ((g.rows.map Spec.arity).eraseDups.idxOf s.arity)

def block (c : Bytes) (a : Address) (g : Group) (s : Spec) : Bool :=
  let w := widths s.arity
  let pc := arm g s
  IR.Region.gate c pc w.wire.toNat (bad g) && send c (pc+11) a w && resume c (pc+11+35)

def declaredFor (linked : Bool) (g : Group) (a : Address) (s : Spec) : Bool :=
  (s.contract a.val).valid && decide (s.arity ≤ 7) && decide ((level s.mode == 2) = linked) &&
  decide ((g.contract a.val).method s.method = some (s.forward a.val)) &&
  decide (lookup selector (selector s) g.rows = some s)

abbrev declared := declaredFor false

def program (c : Bytes) (a : Address) (g : Group) : Bool :=
  IR.Region.header c && IR.Region.dispatch selector (arm g) c (bad g) 5 g.rows &&
  IR.Region.reject c (bad g) && g.rows.all (block c a g)

def charged (g : Group) (f : Frame) :=
  debit (charge selector (sig (Pure.input f)) g.rows - 6) f

def Eligible (g : Group) (f : Frame) (s : Spec) : Prop :=
  lookup selector (sig (Pure.input f)) g.rows = some s ∧
  IR.Region.allowed (widths s.arity).wire.toNat (Pure.input f)

variable {linked : Bool} {c : Bytes} {a : Address} {g : Group} {s : Spec} {j : State} {f : Frame}

theorem matched (ok : g.rows.all (declaredFor linked g a) = true) {i : EVM.Input} :
    Surface.Single (g.contract a.val) i ↔
    ∃ s, lookup selector (sig i) g.rows = some s ∧
      IR.Region.allowed (widths s.arity).wire.toNat i := by
  have link (s : Spec) (mem : s ∈ g.rows) :
      Surface.Matches s.signature i ↔
      lookup selector (sig i) g.rows = some s ∧
      IR.Region.allowed (widths s.arity).wire.toNat i := by
    have h := List.all_eq_true.mp ok s mem
    simp only [declaredFor,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨_,small⟩,_⟩,_⟩,hit⟩ := h
    have args := DSL.StaticForward.accepts (s := s) (StaticForward.args s i)
    have len : s.signature.inputs.length = s.arity := by simp [Spec.signature]
    rw [Surface.Matches,args,len,StaticForward.wireSize small,IR.Region.allowed]
    constructor
    · rintro ⟨zero,wide,eq,_⟩
      exact ⟨by rw [show sig i = selector s from eq,hit],zero,wide⟩
    · rintro ⟨sel,zero,wide⟩
      have same := List.find?_some sel
      exact ⟨zero,wide,of_decide_eq_true same,rfl⟩
  have entries (t : DSL.Signature) :
      t ∈ (g.contract a.val).abi.functions ↔ ∃ s ∈ g.rows, s.signature = t := by
    simp [Group.contract,DSL.Contract.abi,Spec.forward]
  constructor
  · rintro ⟨t,⟨m,matchT⟩,_⟩
    obtain ⟨s,mem,rfl⟩ := (entries _).mp m
    exact ⟨s,(link _ mem).mp matchT⟩
  · rintro ⟨s,hit,ok⟩
    have mem : s ∈ g.rows := List.mem_of_find?_eq_some hit
    refine ⟨s.signature,⟨(entries _).mpr ⟨s,mem,rfl⟩,(link _ mem).mpr ⟨hit,ok⟩⟩,?_⟩
    rintro t ⟨m,matchT⟩
    obtain ⟨u,member,rfl⟩ := (entries _).mp m
    exact congrArg Spec.signature (Option.some.inj (hit.symm.trans ((link _ member).mp matchT).1))

/-- Unknown selectors, dirty value and truncated calls are rejected locally,
including when the peer itself has unsupported bytecode. -/
theorem closed (h : program c a g = true) (ok : g.rows.all (declaredFor linked g a) = true) :
    Surface.Closed (g.contract a.val) c := by
  intro j f native loaded invalid
  simp only [program,Bool.and_eq_true] at h
  obtain ⟨⟨⟨head,dispatch⟩,failed⟩,blocks⟩ := h
  let i := Pure.input f
  have first := IR.Region.start selector (arm g) g.rows (i := i) head dispatch
  have deny {cost : Nat} (path : EVM.Path c i {} cost ⟨bad g,[sig i],[]⟩) : Surface.Refused j f := by
    have eq := LibraryRouter.denied (p := Execution.start j f) (j := j) failed loaded path (by simp)
    refine Surface.refused ⟨cost+5,?_⟩
    rw [run,native]
    change eval j (Execution.start j f) = _
    rw [eq,LibraryClient.refuse]
    change (some (if f.gas < cost+5 then _ else _)) = _
    split <;> rfl
  cases hit : lookup selector (sig i) g.rows with
  | none =>
    rw [hit] at first
    exact deny first
  | some s =>
    rw [hit] at first
    have armOk := List.all_eq_true.mp blocks s (List.mem_of_find?_eq_some hit)
    simp only [block,Bool.and_eq_true] at armOk
    have gate := IR.Region.guard (i := i) (x := sig i) armOk.1.1 failed
    rw [ite_eq_right (fun valid => invalid ((matched ok).mpr ⟨s,hit,valid⟩))] at gate
    exact deny (first.trans gate)

theorem runtime (h : program c a g = true) (ok : g.rows.all (declaredFor linked g a) = true)
    (native : Calls.precompile f.codeAt = false) (loaded : j.ledger.code f.codeAt = c)
    (hit : Eligible g f s) :
    Refines s a j (charged g f) f := by
  simp only [program,Bool.and_eq_true] at h
  obtain ⟨⟨⟨head,dispatch⟩,failed⟩,blocks⟩ := h
  obtain ⟨selected,accepted⟩ := hit
  have mem : s ∈ g.rows := List.mem_of_find?_eq_some selected
  have armOk := List.all_eq_true.mp blocks s mem
  have decl := List.all_eq_true.mp ok s mem
  simp only [block,declaredFor,Bool.and_eq_true,decide_eq_true_eq] at armOk decl
  obtain ⟨⟨gate,site⟩,resume⟩ := armOk
  obtain ⟨⟨⟨⟨single,small⟩,_⟩,_⟩,_⟩ := decl
  have first := IR.Region.start selector (arm g) g.rows (i := Pure.input f) head dispatch
  rw [selected] at first
  have last := IR.Region.guard (i := Pure.input f) (x := sig (Pure.input f)) gate failed
  rw [ite_eq_left accepted] at last
  have cost : 22 ≤ charge selector (sig (Pure.input f)) g.rows := by
    cases eq : g.rows with
    | nil => rw [eq] at mem; contradiction
    | cons => rw [charge]; split <;> omega
  apply StaticForward.of_cost small single
  rw [run,native]
  have same := List.find?_some selected
  exact perform (sig := selector s) (offset := charge selector (sig (Pure.input f)) g.rows - 6) small site resume loaded
    (first.trans last) (by omega) ⟨accepted,of_decide_eq_true same⟩

structure Delivery (raw : List Nat) (a : Address) (init rt : Bytes) (base total : Nat) (linked : Bool := false) : Prop where
  parsed : (DSL.ViewRouter.parse raw).toOption = some (description raw)
  valid : ((description raw).contract a.val).valid = true
  creation : Deployment.Price ((description raw).contract a.val) init rt base total
  selected : (description raw).rows.all (declaredFor linked (description raw) a) = true
  checked : program rt a (description raw) = true
  closed : Surface.Closed ((description raw).contract a.val) rt
  calls : ∀ (j : State) (f : Frame) (s : Spec), Calls.precompile f.codeAt = false →
    j.ledger.code f.codeAt = rt → Eligible (description raw) f s →
    Refines s a j (charged (description raw) f) f

variable {raw : List Nat} {init rt : Bytes} {base total : Nat}

theorem certifyFor
    (parsed : (DSL.ViewRouter.parse raw).toOption = some (description raw))
    (valid : ((description raw).contract a.val).valid = true)
    (creation : Deployment.Price ((description raw).contract a.val) init rt base total)
    (selected : (description raw).rows.all (declaredFor linked (description raw) a) = true)
    (checked : program rt a (description raw) = true) :
    Delivery raw a init rt base total linked :=
  ⟨parsed,valid,creation,selected,checked,closed checked selected,fun _ _ _ => runtime checked selected⟩

theorem certify
    (parsed : (DSL.ViewRouter.parse raw).toOption = some (description raw))
    (valid : ((description raw).contract a.val).valid = true)
    (creation : Deployment.Price ((description raw).contract a.val) init rt base total)
    (selected : (description raw).rows.all (declared (description raw) a) = true)
    (checked : program rt a (description raw) = true) :
    Delivery raw a init rt base total :=
  certifyFor parsed valid creation selected checked

namespace Delivery
variable (d : Delivery raw a init rt base total linked)
include d

theorem dispatch (i : EVM.Input) :
    Surface.Single ((description raw).contract a.val) i ↔
      ∃ s, lookup selector (sig i) (description raw).rows = some s ∧
        IR.Region.allowed (widths s.arity).wire.toNat i := matched d.selected

/-- Every observed child response, including refusals, is interpreted against
the complete contract in the source file. -/
theorem method (hit : Eligible (description raw) f s) {context : DSL.Context}
    {r : DSL.Reply} (out : DSL.Outcome) (st : DSL.State) :
    ((description raw).contract a.val).admits s.method context [r] out st ↔
      (s.contract a.val).admits s.method context [r] out st := by
  have h := List.all_eq_true.mp d.selected s (List.mem_of_find?_eq_some hit.1)
  simp only [declaredFor,Bool.and_eq_true,decide_eq_true_eq] at h
  exact DSL.ViewRouter.admits d.valid h.1.1.1.1 h.1.2 out st

/-- Only the secondary arithmetic claim is conditional. The runtime theorem
does not use this hypothesis, even if a peer returns a contradictory word. -/
theorem conditional {e : DSL.Expr} {out : Outcome} {data : Bytes}
    (native : Calls.precompile f.codeAt = false) (loaded : j.ledger.code f.codeAt = rt)
    (hit : Eligible (description raw) f s) (declared : s.mode = .assumed e)
    (promise : Assumes s a e j (charged (description raw) f))
    (ran : run j f = some out) (success : out.exit = .returned data) :
    ∃ v, e.eval (ctx s f) = some v ∧ v < 2^256 ∧ data = EVM.write 32 v :=
  (d.calls j f s native loaded hit).conditional declared promise ran success

end Delivery
end FormalEVM.Proof.ViewRouter
