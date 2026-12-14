import FormalEVM.DSL.Cell.Precision
import FormalEVM.Proof.Cell.Certified

namespace FormalEVM.Proof.Cell
open EVM
set_option maxHeartbeats 700000
set_option maxRecDepth 6000

/-- Pin the halt kind as well as the returned payload. The machine receipt
    separately specifies all gas amounts and the post-call journal. -/
def Answers (o : DSL.Outcome) (r : Result) : Prop :=
  match r with
  | .exception => o.result = .failure .staticViolation
  | .done true data _ => data = [] ∧ o.result = .failure .empty
  | .done false data _ => ∃ n, o.result = .success n ∧ data = write 32 n
  | .unsupported => False

/-- Uniform progress and precise halt kinds, for every matching method and
    every valid source state. An exceptional halt consumes the frame budget. -/
def Strict (c : DSL.Contract) (rt : Bytes) (slot : String) (bound : Nat) : Prop :=
  ∀ (i : Input) (e : Storage.Env) (gas : Nat) (s : Storage.State) (z : DSL.State)
    (method : DSL.Signature) (o : DSL.Outcome) (next : DSL.State),
    e.caller < 2^160 → Represents slot s z → World.Surface.Decodes c method i →
    c.admits method.name
      {args := World.Surface.args method i, sender := e.caller, read := z, static := e.static}
      [] o next → bound ≤ gas → Answers o (Storage.run rt i e gas s).1

variable {slot v u : String} {c : DSL.Contract} {g : Bool} {expr : DSL.Expr}
  {prices : Prices} {rt init : Bytes} {intrinsic paid fee : Nat}

private theorem exit {slot : String} {s : Storage.State} {z : DSL.State} {o : DSL.Outcome}
    {gas bound : Nat} {r : Storage.Outcome} (h : Observes slot s o z gas bound r)
    (enough : bound ≤ gas)
    (revert : ∀ data left, r.1 = .done true data left → o.result ≠ .failure .staticViolation) :
    Answers o r.1 := by
  have body := h.2
  cases eq : r.1 with
  | unsupported => rw [eq] at body; exact body
  | exception =>
    rw [eq] at body
    exact body.2.resolve_left (Nat.not_lt_of_ge enough)
  | done flag data left =>
    rw [eq] at body
    cases flag
    · exact body.2
    · exact ⟨body.2.1,body.2.2.resolve_right (revert _ _ eq)⟩

private theorem correctlyRejected (shape : DSL.Cell.Shape c slot v u expr g)
    (precise : DSL.Cell.Precise c ∨ prices.late = true) (diff : methodID (v ++ "()") ≠ methodID (u ++ "(uint256)"))
    (actual : Exact prices rt v u expr fee)
    (i : Input) (e : Storage.Env) (gas : Nat) (s : Storage.State) (z : DSL.State)
    (method : DSL.Signature) (o : DSL.Outcome) (next : DSL.State)
    (addr : e.caller < 2^160) (rep : Represents slot s z) (dec : World.Surface.Decodes c method i)
    (adm : c.admits method.name
      {args := World.Surface.args method i, sender := e.caller, read := z, static := e.static}
      [] o next) (data : Bytes) (left : Nat)
    (halt : (Storage.run rt i e gas s).1 = .done true data left) :
    o.result ≠ .failure .staticViolation := by
  rcases dec with ⟨mem,val,size,sel,_⟩
  rw [DSL.Contract.abi,shape.methods] at mem
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rw [actual i e gas s (fun _ _ => rep.2),receipt] at halt
  rcases mem with rfl|rfl
  · simp only [DSL.Cell.getter,DSL.Signature.canonical,String.append_assoc] at sel
    change read 4 i.data = methodID (v ++ "()") at sel
    rw [ite_eq_right (mt (sel.symm.trans ·) diff),ite_eq_left ⟨val,size,sel⟩,viewed] at halt
    split at halt <;> cases halt
  · simp only [DSL.Cell.setter,DSL.Signature.canonical,String.append_assoc] at sel
    change read 4 i.data = methodID (u ++ "(uint256)") at sel
    rw [ite_eq_left sel,ite_eq_left ⟨val,size⟩,answer] at halt
    have hs : DSL.Ty.address.fits e.caller = true := decide_eq_true addr
    have hy : DSL.Ty.uint.fits (read 32 (i.data.drop 4)) = true := decide_eq_true (read_lt 32 _)
    have ho := ((DSL.Cell.update (s := z) (static := e.static) shape hs hy).mp adm).1
    rw [ho]
    split at halt
    next yes =>
      rw [rep.1] at halt
      unfold DSL.Cell.outcome
      cases hv : expr.eval {args := [z (.scalar slot),read 32 (i.data.drop 4)]} with
      | none => simp
      | some n =>
        cases ro : e.static
        · simp only [Bool.false_eq_true,ite_false]; split <;> simp <;> split <;> simp
        · simp [delayed,hv,pending,ro] at halt
    next early =>
      have precise := precise.resolve_right early
      rw [evaluate,rep.1] at halt
      cases hv : expr.output .uint {args := [z (.scalar slot),read 32 (i.data.drop 4)]} with
      | some n =>
        rw [hv] at halt
        simp only [updateResult,writeResult] at halt
        split at halt <;> cases halt
      | none =>
        rcases DSL.Cell.failure hv e.static g with empty|⟨_,unguarded,⟨n,value,big⟩,_⟩
        · rw [empty]; simp
        · have range := (precise _ _ _ _ _ shape).resolve_left (by simp [unguarded])
          exact False.elim (Nat.not_lt_of_ge big (range _ _ n (rep.1 ▸ rep.2) (read_lt 32 _) value))

theorem Package.exits (cert : Package prices c init rt intrinsic paid fee)
    (precise : DSL.Cell.Precise c ∨ prices.late = true) :
    ∃ slot, c.scalars = [slot] ∧ Strict c rt slot (22113+prices.updateCost+fee) := by
  obtain ⟨slot,v,u,expr,g,shape,diff,refines,actual,_⟩ := cert.model
  refine ⟨slot,congrArg DSL.Contract.scalars shape.2.2.2,?_⟩
  intro i e gas s z method o next addr rep dec adm enough
  obtain ⟨out,t,unique,_,obs⟩ := refines i e gas s z method addr rep dec
  obtain ⟨rfl,rfl⟩ := (unique o next).mp adm
  exact exit obs enough (correctlyRejected shape precise diff actual i e gas s z method _ _ addr rep dec adm)

theorem Package.strict (cert : Package prices c init rt intrinsic paid fee)
    (precise : DSL.Cell.Precise c) :
    ∃ slot, c.scalars = [slot] ∧ Strict c rt slot (22113+prices.updateCost+fee) :=
  cert.exits (.inl precise)

end FormalEVM.Proof.Cell
