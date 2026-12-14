import FormalEVM.Proof.Account.Spec
import FormalEVM.DSL.Account

namespace FormalEVM.Proof.Account
open EVM
set_option maxHeartbeats 800000
set_option maxRecDepth 6000

variable {s : Storage.State} {z : DSL.State} {slot : String} {gas fee : Nat} {prices : Prices}

private theorem load_le (s : Storage.State) (key : Nat) : load s key ≤ 2100 := by
  unfold load Storage.sloadCost
  split <;> decide

theorem Represents.store (rep : Represents slot s z) (e : Storage.Env)
    {n : Nat} (fit : n < modulus) :
    Represents slot (s.store e e.caller n) (DSL.Account.put z slot e.caller n) := by
  intro who hw
  by_cases eq : who = e.caller
  · subst who
    simp [DSL.Account.put,fit]
  · simpa [Storage.State.store_other s e eq,DSL.Account.put,eq] using rep who hw

theorem observedView (cheap : prices.viewCost ≤ 20000) (rep : Represents slot s z)
    {who caller : Nat} (hw : who < 2^160) :
    Observes slot caller s {result := .success (z (.field slot who))} z gas
      (22113+prices.updateCost+fee) (viewed prices.viewCost who s gas) := by
  have := load_le s who
  unfold viewed
  split
  · exact ⟨fun _ _ => rfl,rfl,.inl (by omega)⟩
  · exact ⟨fun _ _ => rfl,rep,_,rfl,congrArg (write 32) (rep who hw).1⟩

private theorem observedRevert {caller : Nat} :
    Observes slot caller s {result := .failure .empty} z gas (22113+prices.updateCost+fee)
      (refused s (prices.updateCost+load s caller+fee) gas) := by
  have := load_le s caller
  unfold refused
  split
  · exact ⟨fun _ _ => rfl,rfl,.inl (by omega)⟩
  · exact ⟨fun _ _ => rfl,rfl,rfl,rfl⟩

theorem observedUpdate (e : Storage.Env) (y : Nat)
    (expr : DSL.Expr) (guarded : Bool)
    (rep : Represents slot s z)
    (safe : guarded = true ∨ ∀ n,
      expr.eval {args := [z (.field slot e.caller),y]} = some n → n < 2^256) :
    let o := DSL.Cell.outcome (z (.field slot e.caller)) y e.static expr guarded
    o.trace = [] ∧ Observes slot e.caller s o (DSL.Account.after z slot e.caller y e.static expr guarded) gas
      (22113+prices.updateCost+fee) (updateResult prices.updateCost s e fee gas (expr.output .uint {args := [z (.field slot e.caller),y]})) := by
  dsimp only
  unfold DSL.Account.after
  cases hv : expr.output .uint {args := [z (.field slot e.caller),y]} with
  | none =>
    rcases DSL.Cell.failure hv e.static guarded with err|⟨_,no,⟨n,eval,high⟩,_⟩
    · rw [err]; exact ⟨rfl,observedRevert⟩
    · exact (Nat.not_lt_of_ge high ((safe.resolve_left (by simp [no])) n eval)).elim
  | some n =>
    rw [DSL.Cell.success hv]
    cases ro : e.static
    · have := load_le s e.caller
      have le : Storage.sstoreCost true (e.original e.caller) (s.current e.caller) n ≤ 20000 := by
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
        exact rep.store e (DSL.Cell.fits hv)
    · simp only [updateResult,writeResult,ro,Bool.true_or,ite_true]
      exact ⟨trivial,fun _ _ => rfl,rfl,.inr rfl⟩

theorem observedDelayed (e : Storage.Env) (y : Nat) (expr : DSL.Expr)
    (price : 13 ≤ prices.updateCost) (rep : Represents slot s z) :
    let o := DSL.Cell.outcome (z (.field slot e.caller)) y e.static expr false
    o.trace = [] ∧ Observes slot e.caller s o (DSL.Account.after z slot e.caller y e.static expr false) gas
      (22113+prices.updateCost+fee) (delayed prices.updateCost s e fee gas
        (expr.eval {args := [z (.field slot e.caller),y]}) prices.domain) := by
  have := load_le s e.caller
  dsimp only
  unfold DSL.Account.after DSL.Cell.outcome delayed
  cases hv : expr.eval {args := [z (.field slot e.caller),y]} with
  | none =>
    have upper : ((prices.domain.map Fin.val).getD (prices.updateCost - 13 + load s e.caller + fee)) ≤
        22113 + prices.updateCost + fee := by cases prices.domain <;> simp <;> omega
    simp only [refused]
    refine ⟨trivial,?_⟩
    split
    · exact ⟨fun _ _ => rfl,rfl,.inl (by omega)⟩
    · exact ⟨fun _ _ => rfl,rfl,rfl,rfl⟩
  | some n =>
    have le : Storage.sstoreCost true (e.original e.caller) (s.current e.caller) (n % modulus) ≤ 20000 := by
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
          exact rep.store e fit
      · simp only [pending,ro,show ¬ n < 2^256 from fit,decide_eq_true (Nat.le_of_not_lt fit),
          Bool.false_and,Bool.false_or,decide_eq_true_eq,Bool.false_eq_true,ite_false,ite_true]
        refine ⟨trivial,?_⟩
        split
        · exact ⟨fun _ _ => rfl,rfl,.inl (by omega)⟩
        · exact ⟨fun _ _ => rfl,rfl,rfl,rfl⟩
    · simp only [pending,ro,Bool.false_and,Bool.true_or,Bool.false_eq_true,ite_false,ite_true]
      exact ⟨trivial,fun _ _ => rfl,rfl,.inr rfl⟩

variable {c : DSL.Contract} {viewName updateName : String} {expr : DSL.Expr} {guarded : Bool}
  {rt : Bytes}

theorem refineReceipt (shape : DSL.Account.Shape c slot viewName updateName expr guarded)
    (distinct : methodID (viewName ++ "(address)") ≠ methodID (updateName ++ "(uint256)"))
    (cheap : prices.viewCost ≤ 20000)
    (later : prices.late = true → guarded = false ∧ 13 ≤ prices.updateCost)
    (precise : DSL.Account.Precise c ∨ prices.late = true)
    (actual : Exact prices rt viewName updateName expr fee) :
    Refines c slot rt (22113+prices.updateCost+fee) := by
  intro i e gas s z method addr rep dec
  have hs : DSL.Ty.address.fits e.caller = true := decide_eq_true addr
  rcases dec with ⟨mem,val,size,sel,accepted⟩
  rw [DSL.Contract.abi,shape.methods] at mem
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  have caller := rep e.caller addr
  rw [actual i e gas s (fun _ _ => caller.2)]
  rcases mem with rfl|rfl
  · simp only [DSL.Account.getter,DSL.Signature.canonical,String.append_assoc] at sel
    change read 4 i.data = methodID (viewName ++ "(address)") at sel
    change (true && (DSL.Ty.address.fits (read 32 (i.data.drop 4)) && true)) = true at accepted
    simp only [Bool.true_and,Bool.and_true] at accepted
    have hw : read 32 (i.data.drop 4) < 2^160 := of_decide_eq_true accepted
    have key := rep _ hw
    have fit : DSL.Ty.uint.fits (z (.field slot (read 32 (i.data.drop 4)))) = true :=
      decide_eq_true (key.1 ▸ key.2 : z (.field slot (read 32 (i.data.drop 4))) < modulus)
    refine ⟨_,_,fun _ _ => DSL.Account.read shape hs accepted fit,rfl,?_⟩
    rw [receipt,ite_eq_right (mt (sel.symm.trans ·) distinct),ite_eq_left ⟨val,size,sel,hw⟩]
    exact observedView cheap rep hw
  · simp only [DSL.Account.setter,DSL.Signature.canonical,String.append_assoc] at sel
    change read 4 i.data = methodID (updateName ++ "(uint256)") at sel
    have fit : DSL.Ty.uint.fits (read 32 (i.data.drop 4)) = true := decide_eq_true (read_lt 32 _)
    refine ⟨_,_,fun _ _ => DSL.Account.update shape hs fit,?_⟩
    rw [receipt,ite_eq_left sel,ite_eq_left ⟨val,size⟩,answer]
    split
    next yes =>
      obtain ⟨rfl,price⟩ := later yes
      rw [caller.1]
      exact observedDelayed _ _ _ price rep
    next early =>
      rw [evaluate,caller.1]
      refine observedUpdate _ _ _ _ rep ?_
      rcases (precise.resolve_right early) _ _ _ _ _ shape with ok|safe
      · exact .inl ok
      · exact .inr fun n => safe _ _ n (caller.1 ▸ caller.2 : z (.field slot e.caller) < modulus)
          (read_lt 32 _)

end FormalEVM.Proof.Account
