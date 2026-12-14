import FormalEVM.Proof.Cell.Spec
import FormalEVM.Proof.Cell.Run

namespace FormalEVM.Proof.Cell
open EVM
set_option maxHeartbeats 800000
set_option maxRecDepth 6000

variable {s : Storage.State} {z : DSL.State} {slot : String} {gas fee : Nat} {prices : Prices}

private theorem load_le (s : Storage.State) : load s ≤ 2100 := by
  unfold load Storage.sloadCost
  split <;> decide

theorem observedView (cheap : prices.viewCost ≤ 20000) (rep : Represents slot s z) :
    Observes slot s {result := .success (z (.scalar slot))} z gas (22113+prices.updateCost+fee) (viewed prices.viewCost s gas) := by
  have := load_le s
  unfold viewed
  split
  · exact ⟨fun _ _ => rfl,rfl,.inl (by omega)⟩
  · exact ⟨fun _ _ => rfl,rep,_,rfl,congrArg (write 32) rep.1⟩

private theorem observedRevert {err : DSL.Failure}
    (ok : err = .empty ∨ err = .staticViolation) :
    Observes slot s {result := .failure err} z gas (22113+prices.updateCost+fee)
      (refused s (prices.updateCost+load s+fee) gas) := by
  have := load_le s
  unfold refused
  split
  · exact ⟨fun _ _ => rfl,rfl,.inl (by omega)⟩
  · exact ⟨fun _ _ => rfl,rfl,rfl,ok.imp (congrArg _) (congrArg _)⟩

theorem observedUpdate (e : Storage.Env) (y : Nat)
    (expr : DSL.Expr) (guarded : Bool) :
    let o := DSL.Cell.outcome (z (.scalar slot)) y e.static expr guarded
    o.trace = [] ∧ Observes slot s o (DSL.Cell.after z slot y e.static expr guarded) gas
      (22113+prices.updateCost+fee) (updateResult prices.updateCost s e fee gas (expr.output .uint {args := [z (.scalar slot),y]})) := by
  dsimp only
  unfold DSL.Cell.after
  cases hv : expr.output .uint {args := [z (.scalar slot),y]} with
  | none =>
    rcases DSL.Cell.failure hv e.static guarded with err|⟨_,_,_,err⟩
    · rw [err]; exact ⟨rfl,observedRevert (.inl rfl)⟩
    · rw [err]; exact ⟨rfl,observedRevert (.inr rfl)⟩
  | some n =>
    rw [DSL.Cell.success hv]
    cases ro : e.static
    · have := load_le s
      have le : Storage.sstoreCost true (e.original 0) (s.current 0) n ≤ 20000 := by
        unfold Storage.sstoreCost
        rw [ite_eq_left rfl]
        split
        · decide
        split <;> decide
      simp only [updateResult,writeResult,ro,Bool.false_or,decide_eq_true_eq,
        Bool.false_eq_true,ite_false]
      refine ⟨trivial,?_⟩
      split
      · exact ⟨fun _ _ => rfl,rfl,.inl (by omega)⟩
      · refine ⟨fun k h => Storage.State.store_other s e h,?_,n,rfl,rfl⟩
        simp [Represents,DSL.Cell.put,DSL.Cell.fits hv]
    · simp only [updateResult,writeResult,ro,Bool.true_or,ite_true]
      exact ⟨trivial,fun _ _ => rfl,rfl,.inr rfl⟩

theorem observedDelayed (e : Storage.Env) (y : Nat) (expr : DSL.Expr)
    (price : 13 ≤ prices.updateCost) :
    let o := DSL.Cell.outcome (z (.scalar slot)) y e.static expr false
    o.trace = [] ∧ Observes slot s o (DSL.Cell.after z slot y e.static expr false) gas
      (22113+prices.updateCost+fee) (delayed prices.updateCost s e fee gas
        (expr.eval {args := [z (.scalar slot),y]})) := by
  have := load_le s
  dsimp only
  unfold DSL.Cell.after DSL.Cell.outcome delayed
  cases hv : expr.eval {args := [z (.scalar slot),y]} with
  | none =>
    simp only [refused]
    refine ⟨trivial,?_⟩
    split
    · exact ⟨fun _ _ => rfl,rfl,.inl (by omega)⟩
    · exact ⟨fun _ _ => rfl,rfl,rfl,.inl rfl⟩
  | some n =>
    have le : Storage.sstoreCost true (e.original 0) (s.current 0) (n % modulus) ≤ 20000 := by
      unfold Storage.sstoreCost
      rw [ite_eq_left rfl]
      split
      · decide
      split <;> decide
    cases ro : e.static
    · by_cases fit : n < modulus
      · rw [Nat.mod_eq_of_lt fit] at le
        simp only [pending,ro,show n < 2^256 from fit,decide_eq_false (Nat.not_le_of_lt fit),
          Nat.mod_eq_of_lt fit,Bool.false_and,Bool.false_or,decide_eq_true_eq,Bool.false_eq_true,
          ite_false,ite_true]
        refine ⟨trivial,?_⟩
        split
        · exact ⟨fun _ _ => rfl,rfl,.inl (by omega)⟩
        · refine ⟨fun k h => Storage.State.store_other s e h,?_,n,rfl,rfl⟩
          simp [Represents,DSL.Cell.put,show n < 2^256 from fit]
      · simp only [pending,ro,show ¬ n < 2^256 from fit,decide_eq_true (Nat.le_of_not_lt fit),
          Bool.false_and,Bool.false_or,decide_eq_true_eq,Bool.false_eq_true,ite_false,ite_true]
        refine ⟨trivial,?_⟩
        split
        · exact ⟨fun _ _ => rfl,rfl,.inl (by omega)⟩
        · exact ⟨fun _ _ => rfl,rfl,rfl,.inl rfl⟩
    · simp only [pending,ro,Bool.false_and,Bool.true_or,Bool.false_eq_true,ite_false,ite_true]
      exact ⟨trivial,fun _ _ => rfl,rfl,.inr rfl⟩

variable {c : DSL.Contract} {viewName updateName : String} {expr : DSL.Expr} {guarded : Bool}
  {rt : Bytes}

abbrev Exact (prices : Prices) (rt : Bytes) (viewName updateName : String) (expr : DSL.Expr) (fee : Nat) :=
  ∀ i e gas (s : Storage.State),
    (read 4 i.data = methodID (updateName ++ "(uint256)") →
      i.value = 0 ∧ 36 ≤ i.data.length → s.current 0 < modulus) →
    Storage.run rt i e gas s =
      receipt prices (methodID (viewName ++ "()")) (methodID (updateName ++ "(uint256)")) expr fee i e gas s

theorem refineReceipt (shape : DSL.Cell.Shape c slot viewName updateName expr guarded)
    (distinct : methodID (viewName ++ "()") ≠ methodID (updateName ++ "(uint256)"))
    (cheap : prices.viewCost ≤ 20000)
    (later : prices.late = true → guarded = false ∧ 13 ≤ prices.updateCost) (actual : Exact prices rt viewName updateName expr fee) :
    Refines c slot rt (22113+prices.updateCost+fee) := by
  intro i e gas s z method addr rep dec
  have hs : DSL.Ty.address.fits e.caller = true := decide_eq_true addr
  rcases dec with ⟨mem,val,size,sel,_⟩
  rw [DSL.Contract.abi,shape.methods] at mem
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rw [actual i e gas s (fun _ _ => rep.2)]
  rcases mem with rfl|rfl
  · simp only [DSL.Cell.getter,DSL.Signature.canonical,String.append_assoc] at sel
    change read 4 i.data = methodID (viewName ++ "()") at sel
    have fit : DSL.Ty.uint.fits (z (.scalar slot)) = true :=
      decide_eq_true (rep.1 ▸ rep.2 : z (.scalar slot) < modulus)
    refine ⟨_,_,fun _ _ => DSL.Cell.read shape hs fit,rfl,?_⟩
    rw [receipt,ite_eq_right (mt (sel.symm.trans ·) distinct),ite_eq_left ⟨val,size,sel⟩]
    exact observedView cheap rep
  · simp only [DSL.Cell.setter,DSL.Signature.canonical,String.append_assoc] at sel
    change read 4 i.data = methodID (updateName ++ "(uint256)") at sel
    have fit : DSL.Ty.uint.fits (read 32 (i.data.drop 4)) = true := decide_eq_true (read_lt 32 _)
    refine ⟨_,_,fun _ _ => DSL.Cell.update shape hs fit,?_⟩
    rw [receipt,ite_eq_left sel,ite_eq_left ⟨val,size⟩,answer]
    split
    next yes =>
      obtain ⟨rfl,price⟩ := later yes
      rw [rep.1]
      exact observedDelayed _ _ _ price
    · rw [evaluate,rep.1]
      exact observedUpdate _ _ _ _

end FormalEVM.Proof.Cell
