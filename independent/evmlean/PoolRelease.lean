import PoolLock

namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State UInt256)
open FormalEVM.EVM
set_option maxRecDepth 16000
set_option maxHeartbeats 1050000

variable {s t : State} {i : Input} {cost need pc : Nat}
  {stack : List Nat} {m : Bytes} {st : Storage.State} {out : Result}

theorem stop (ready : Slots.Ready V1.code i 457 [] m s) (mirror : Slots.Mirror s st)
    (n : Nat) (budget : gas s < n) :
    Answer s 0 0 [] st (reference s n) := by
  cases n with
  | zero => omega
  | succ k =>
    have len : s.machineState.stack.length = 0 := by
      rw [← List.length_map (f:=UInt256.toNat),ready.stackEq]; rfl
    rw [Answer,ite_eq_right (Nat.not_lt_zero _)]
    have hit : V1.code[457]? = some 0 := rfl
    unfold reference
    rw [Ethereum.EVM.X,Ethereum.EVM.step_stop s
      (by unfold Ethereum.EVM.decode; rw [lookup (ready.hit hit)]; rfl)]
    simp only [len, Nat.sub_zero, Nat.zero_add, show ¬ 0 > 1024 by decide, ↓reduceIte, bind, Except.bind]
    refine ⟨_,_,rfl,rfl,?_,.same ⟨rfl,rfl,rfl⟩,mirror.same ⟨rfl,rfl,rfl⟩⟩
    exact Ethereum.Sat256.subNat_toNat _ _

theorem sameLock (same : Slots.Outside s t)
    (a : ∃ x, s.accountMap.get? s.executionEnv.codeOwner = some x)
    (b : ∃ x, t.accountMap.get? t.executionEnv.codeOwner = some x) :
    lock t = lock s := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  rw [same.env] at hy
  have eq := congrArg Ethereum.Account.tstorage (same.metadata x y hx hy)
  change y.tstorage = x.tstorage at eq
  rw [lock,lock,same.env,hy,hx]
  simp only [Option.option,eq]

def Settled (s : State) (cost need : Nat) (extra : Nat) (d : Bytes) (post : Storage.State)
    (out : Result) : Prop :=
  if gas s < max need (cost + 100 + extra) then out = .error .OutOfGass
  else ∃ u t data, out = .ok (.success t data) ∧ data.data.toList = d ∧
    gas t = gas s - (cost + 100 + extra) ∧ Slots.Mirror t post ∧ lock t = ⟨0⟩ ∧
    Slots.Outside s u ∧ Slots.Outside (mark u ⟨0⟩) t

theorem Access.release {d : Bytes} {extra : Nat}
    (h : Access s i cost need ⟨pc,0::0::stack,m⟩ st out)
    (w : s.executionEnv.perm = true) (hit : V1.code[pc]? = some 0x5d)
    (height : stack.length ≤ 1024)
    (rest : ∀ t k, Slots.Ready V1.code i (pc+1) stack m t → Slots.Mirror t st →
      gas t < k → Answer t extra extra d st (reference t k)) :
    Settled s cost need extra d st out := by
  have ht := h.temp hit height
  unfold Temp at ht
  rw [ite_eq_right (not_not.mpr w)] at ht
  unfold Settled
  split at ht
  next low =>
    rwa [ite_eq_left (show gas s < max need (cost+100+extra) by omega)]
  next enough =>
    obtain ⟨u,t,k,same,clear,hist,ready,_,left,budget,rfl⟩ := ht
    have after := rest t k ready hist budget
    unfold Answer at after
    split
    next low =>
      rwa [ite_eq_left (show gas t < extra by omega)] at after
    next funded =>
      rw [ite_eq_right (show ¬gas t < extra by omega)] at after
      obtain ⟨v,data,ok,bytes,spent,hv,post⟩ := after
      have last : Slots.Outside (mark u ⟨0⟩) v :=
        (Slots.Outside.same clear).trans hist.existsOwner hv
      exact ⟨u,v,data,ok,bytes,by omega,post,
        (sameLock last ⟨_,markOwner _ _⟩ post.existsOwner).trans (markedLock _ _),same,last⟩

end FormalEVM.Bridge.ERC20.Pool
