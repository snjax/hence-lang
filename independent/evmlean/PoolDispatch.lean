import PoolRouter

namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State)
open FormalEVM.EVM
open FormalEVM.V1 (router Method sig arg body fee Decodes clean)
open Pure.Client (Span)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {i : Input} {s : State} {n : Nat} {m : Method}

private theorem address (i : Input) :
    Span V1.code i ⟨77,[],[]⟩ 28
      ⟨if arg i 4 >>> 160 = 0 then 87 else 58,[arg i 4],[]⟩ := by
  refine Span.first (fee:=3) (b:=⟨79,[4],[]⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨80,[arg i 4],[]⟩)
    (Pure.context .load rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨81,[arg i 4,arg i 4],[]⟩)
    (Pure.simple .dup1 rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨83,[160,arg i 4,arg i 4],[]⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨84,[arg i 4 >>> 160,arg i 4],[]⟩)
    (Pure.simple .right rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨86,[58,arg i 4 >>> 160,arg i 4],[]⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  exact .first (Pure.branchTransition rfl denyDest (by simp)) (by decide) (.refl _)

private theorem hit (ok : router.Matches m i) :
    Span V1.code i router.start (router.fee m) ⟨router.bodyPC m,[],[]⟩ := by
  have h := Router.jumpTable i
  have g := Router.checked m i
  rw [Proof.Router.target,V1.checked.located ok] at h
  rw [ite_eq_left ok] at g
  exact h.trans g

private theorem chosen (ok : Decodes m i) :
    Span V1.code i router.start (fee m) (body i m) := by
  have h := hit ok.2.1
  by_cases view : m = .balanceOf
  · subst m
    have tail := address i
    rw [ite_eq_left ((V1.clean_iff _ _).mp ok.2.2 rfl)] at tail
    exact h.trans tail
  simp only [fee,body,ite_eq_right view,Nat.add_zero]
  exact h

/-- Budget to denyDest malformed calldata with an unlocked, nonpayable entry.
    If the 5-bit index hits a real method, its guard always runs. A separately
    charged address check occurs only after a successful balanceOf guard. -/
def rejectCost (i : Input) :=
  120 + (router.cost + match router.lookup (read 4 i.data) with
    | none => 0
    | some m => router.guardCost m +
        if router.Matches m i then 28 else 0) + 5

private theorem miss (zero : i.value = 0) (bad : ∀ m, ¬ Decodes m i) :
    ∃ c st, Span V1.code i router.start c ⟨58,st,[]⟩ ∧ st.length ≤ 1 ∧
      rejectCost i = 120 + c + 5 := by
  have h := Router.jumpTable i
  unfold Proof.Router.target at h
  cases selected : router.lookup (read 4 i.data) with
  | none =>
    rw [selected] at h
    exact ⟨_,_,h,by simp,by simp [rejectCost,selected]⟩
  | some m =>
    rw [selected] at h
    by_cases ok : router.Matches m i
    · have notClean : ¬ clean m i :=
        fun a => bad m ⟨zero,ok,(V1.clean_iff _ _).mpr a⟩
      have view : m = .balanceOf := Classical.byContradiction
        (fun ne => notClean (fun e => (ne e).elim))
      subst m
      have dirty : arg i 4 >>> 160 ≠ 0 := fun e => notClean (fun _ => e)
      have tail := address i
      rw [ite_eq_right dirty] at tail
      exact ⟨_,_,(hit ok).trans tail,by simp,by
        simp only [rejectCost,selected,ite_eq_left ok,Proof.Router.fee,Nat.add_assoc]⟩
    have g := Router.checked m i
    rw [ite_eq_right ok] at g
    exact ⟨_,_,h.trans g,by simp,by simp [rejectCost,selected,ok]⟩

/-- Every successful dispatch starts at the DSL method's body, with the
    exact arguments, stack shape and deterministic price for that method. -/
theorem decoded (initial : Pure.Entry V1.code s) (budget : gas s < n)
    (free : (lock s).toNat = 0) (ok : Decodes m (Pure.input s)) :
    Resume s (Pure.input s) (120 + fee m) (body (Pure.input s) m) (reference s n) := by
  have h := guarded initial budget
  rw [free,ok.1] at h
  exact h.more (chosen ok)

theorem malformed (initial : Pure.Entry V1.code s) (budget : gas s < n)
    (free : (lock s).toNat = 0) (zero : (Pure.input s).value = 0)
    (bad : ∀ m, ¬ Decodes m (Pure.input s)) :
    Denied (gas s) (rejectCost (Pure.input s)) (reference s n) := by
  have h := guarded initial budget
  rw [free,zero] at h
  obtain ⟨c,st,path,len,cost⟩ := miss zero bad
  rw [cost]
  exact (h.more path).denied (by omega)

/-- No calldata or gas precondition. This is an exhaustive classification
    of the entrance to the deployed pool, including re-entrant reads. -/
theorem dispatch (initial : Pure.Entry V1.code s) (budget : gas s < n) :
    (((lock s).toNat ≠ 0 ∨ (Pure.input s).value ≠ 0) ∧
      Denied (gas s) 125 (reference s n)) ∨
    ((lock s).toNat = 0 ∧ (Pure.input s).value = 0 ∧
      (((∀ m, ¬ Decodes m (Pure.input s)) ∧
        Denied (gas s) (rejectCost (Pure.input s)) (reference s n)) ∨
       ∃ m, Decodes m (Pure.input s) ∧ (∀ j, Decodes j (Pure.input s) → j = m) ∧
        Resume s (Pure.input s) (120 + fee m) (body (Pure.input s) m) (reference s n))) := by
  by_cases denied : (lock s).toNat ≠ 0 ∨ (Pure.input s).value ≠ 0
  · exact Or.inl ⟨denied,blocked initial budget denied⟩
  have free : (lock s).toNat = 0 := by omega
  have zero : (Pure.input s).value = 0 := by omega
  refine Or.inr ⟨free,zero,?_⟩
  by_cases h : ∃ m, Decodes m (Pure.input s)
  · obtain ⟨m,ok⟩ := h
    exact Or.inr ⟨m,ok,fun _ p => V1.unambiguous p ok,decoded initial budget free ok⟩
  exact Or.inl ⟨not_exists.mp h, malformed initial budget free zero (not_exists.mp h)⟩

end FormalEVM.Bridge.ERC20.Pool
