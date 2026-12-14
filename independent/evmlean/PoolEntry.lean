import TokenPrepare

/-! The transient guard precedes dispatch for every V1 request, including
    all read-only entries. A nested call reads the code owner's lock. -/
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State UInt256)
open FormalEVM.EVM
open Pure.Client (Span)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {s t : State} {i : Input} {f : Frame} {n charge : Nat}
  {st : List Nat} {m : Bytes} {out : Result}

def lock (s : State) : UInt256 :=
  s.accountMap.get? s.executionEnv.codeOwner |>.option ⟨0⟩
    (fun acc => acc.tstorage.getD ⟨0⟩ ⟨0⟩)

theorem lock_same (h : Pure.Untouched s t) : lock t = lock s := by
  rw [lock,lock,h.accounts,h.env]

/-- The exact cost of a path to a continuation, including the case where
    the budget runs out within this path. -/
def Resume (s : State) (i : Input) (cost : Nat) (f : Frame) (r : Result) : Prop :=
  if gas s < cost then r = .error .OutOfGass
  else ∃ t k, Pure.Ready V1.code i f t ∧ Pure.Untouched s t ∧
    gas t = gas s-cost ∧ gas t < k ∧ r = reference t k

def Denied (budget cost : Nat) (r : Result) : Prop :=
  if budget < cost then r = .error .OutOfGass
  else ∃ g : UInt256, r = .ok (.revert g .empty) ∧ g.toNat = budget-cost

theorem Resume.more {b : Frame} {extra : Nat}
    (h : Resume s i charge f out) (path : Span V1.code i f extra b) :
    Resume s i (charge+extra) b out := by
  unfold Resume at *
  by_cases low : gas s < charge
  · rw [ite_eq_left low] at h
    rwa [ite_eq_left (show gas s < charge+extra by omega)]
  rw [ite_eq_right low] at h
  obtain ⟨u,k,a,same,g,lt,eq⟩ := h
  rw [eq]
  have result := path.run a lt
  split
  next small => rwa [ite_eq_left (show gas u < extra by omega)] at result
  next high =>
    rw [ite_eq_right (show ¬ gas u < extra by omega)] at result
    obtain ⟨v,l,b,hv,spent,lim,r⟩ := result
    exact ⟨v,l,b,⟨hv.accounts.trans same.accounts,hv.substate.trans same.substate,
      hv.env.trans same.env⟩,by omega,lim,r⟩

theorem Resume.denied (h : Resume s i charge ⟨58,st,m⟩ out)
    (height : st.length ≤ 1022) :
    Denied (gas s) (charge+5) out := by
  have j := h.more (rollback height)
  unfold Resume at j
  unfold Denied
  split
  next low => rwa [ite_eq_left low] at j
  next high =>
    rw [ite_eq_right high] at j
    obtain ⟨u,(_|k),final,_,spent,limit,r⟩ := j
    · omega
    obtain ⟨g,b,e,d,left⟩ := Pure.terminal (fuel:=k) true rfl final (Nat.zero_le _) (by omega)
    have empty : b = .empty := ByteArray.eq_of_toList_eq (by simpa [slice] using d)
    rw [r,e,empty]
    exact ⟨g,rfl,by omega⟩

theorem destination {pc : Nat} (ok : pc ∈ jumpdests V1.code) : Pure.Destination V1.code pc := by
  refine ⟨ok,?_⟩
  rw [V1.destinations] at ok
  rw [Slots.scanEq]
  have check : (jumpdests V1.code).all fun d => (Ethereum.EVM.D_J ⟨V1.code.toArray⟩ 0).contains (UInt256.ofNat d) := by
    rw [V1.destinations,Slots.scanEq]; decide +kernel
  rw [V1.destinations,Slots.scanEq] at check
  exact List.all_eq_true.mp check pc ok

theorem denyDest : Pure.Destination V1.code 58 :=
  destination (by rw [V1.destinations]; decide)

private theorem guardRest (i : Input) (v : Nat) :
    Span V1.code i ⟨2,[v],[]⟩ 18
      ⟨if i.value ||| v = 0 then 7 else 58,[],[]⟩ := by
  refine Span.first (fee:=2) (b:=⟨3,[i.value,v],[]⟩)
    (Pure.context .value rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨4,[i.value ||| v],[]⟩)
    (Pure.simple .bor rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨6,[58,i.value ||| v],[]⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  exact .first (Pure.branchTransition rfl denyDest (by simp)) (by decide) (.refl _)

private theorem tload (ready : Pure.Ready V1.code i ⟨1,[0],[]⟩ s) :
    ∃ t, refStep s = (if gas s < 100 then .error .OutOfGass else .ok (t,.none)) ∧
      Pure.Ready V1.code i ⟨2,[(lock s).toNat],[]⟩ t ∧ gas t = gas s-100 ∧
      Pure.Untouched s t := by
  obtain ⟨pos,stack,mem⟩ := Frame.mk.inj ready.projected
  obtain ⟨a,t,ha,addr,rest⟩ := Pure.map_cons stack
  have empty : t = [] := List.map_eq_nil_iff.mp rest
  have zero : a = ⟨0⟩ := (Word.eq_nat _ _).mpr addr
  subst t a
  have op : (image s)[(frame s).pc]? = some 0x5c := by
    rw [ready.installed,ready.projected]; rfl
  have small := Pure.pcSmall (by rw [ready.installed]; exact ready.size) op
  apply Pure.throughAdvance (st:=[lock s]) ready (by simp) small
  · simp only [pos,mem,List.map_cons,List.map_nil]
  · rw [refStep,Ethereum.EVM.step_tload s (by unfold Ethereum.EVM.decode; rw [lookup op]; rfl),ha]
    rfl

theorem guarded (initial : Pure.Entry V1.code s) (budget : gas s < n) :
    Resume s (Pure.input s) 120
      ⟨if (Pure.input s).value ||| (lock s).toNat = 0 then 7 else 58,[],[]⟩ (reference s n) := by
  apply Resume.more (charge:=102) _ (guardRest _ _)
  have r : Pure.Ready V1.code (Pure.input s) {} s :=
    ⟨initial.installed,rfl,initial.initial,initial.active,by decide +kernel,initial.length⟩
  have edge : Pure.Transition V1.code (Pure.input s) {} 2 ⟨1,[0],[]⟩ :=
    Pure.simple .push0 rfl (by decide) rfl (by decide)
  obtain ⟨u,first,a,g,same⟩ := edge s r
  cases n with
  | zero => omega
  | succ n =>
    unfold Resume
    by_cases low : gas s < 2
    · rw [ite_eq_left low] at first
      rw [ite_eq_left (show gas s < 102 by omega)]
      exact Pure.Client.fail first
    rw [ite_eq_right low] at first
    rw [Pure.Client.resume first same.env]
    obtain ⟨v,second,b,h,other⟩ := tload a
    cases n with
    | zero => omega
    | succ n =>
      split
      next low =>
        rw [ite_eq_left (show gas u < 100 by omega)] at second
        exact Pure.Client.fail second
      next high =>
        rw [ite_eq_right (show ¬ gas u < 100 by omega)] at second
        rw [lock_same same] at b
        exact ⟨v,n,b,⟨other.accounts.trans same.accounts,other.substate.trans same.substate,
          other.env.trans same.env⟩,by omega,by omega,Pure.Client.resume second other.env⟩

theorem blocked (initial : Pure.Entry V1.code s) (budget : gas s < n)
    (closed : (lock s).toNat ≠ 0 ∨ (Pure.input s).value ≠ 0) :
    Denied (gas s) 125 (reference s n) := by
  have h := guarded initial budget
  have ne : (Pure.input s).value ||| (lock s).toNat ≠ 0 := by
    rw [Ne,Nat.or_eq_zero_iff]; omega
  rw [ite_eq_right ne] at h
  exact h.denied (by simp)

end FormalEVM.Bridge.ERC20.Pool
