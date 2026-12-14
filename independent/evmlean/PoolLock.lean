import PoolFill
import PoolPricing

namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State UInt256)
open FormalEVM.EVM
open Slots.Token.Runtime (rt)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {s t u : State} {i : Input} {pc v cost need : Nat} {stack : List Nat}
  {st : Storage.State} {m : Bytes} {out : Result}

structure Mounted (s : State) : Prop where
  self : s.executionEnv.codeOwner = 256
  first : Pure.Installed s.accountMap 30 rt
  second : Pure.Installed s.accountMap 40 rt

theorem Mounted.transport (h : Mounted s) (env : t.executionEnv = s.executionEnv)
    (rest : ∀ a, a ≠ s.executionEnv.codeOwner → t.accountMap.get? a = s.accountMap.get? a) :
    Mounted t := by
  refine ⟨by rw [env,h.self],⟨h.first.ordinary,?_⟩,⟨h.second.ordinary,?_⟩⟩
  · rw [rest 30 (by rw [h.self]; decide)]; exact h.first.found
  · rw [rest 40 (by rw [h.self]; decide)]; exact h.second.found

theorem Mounted.same (h : Mounted s) (same : Pure.Untouched s t) : Mounted t :=
  h.transport same.env (fun _ _ => by rw [same.accounts])

def Temp (s : State) (i : Input) (cost need v : Nat) (endAt : Frame)
    (post : Storage.State) (out : Result) : Prop :=
  if gas s < max need (cost+100) then out = .error .OutOfGass
  else if ¬s.executionEnv.perm then out = .error .StaticModeViolation
  else ∃ u t k, Slots.Outside s u ∧ Pure.Untouched (mark u (.ofNat v)) t ∧
      Slots.Mirror t post ∧ Slots.Ready V1.code i endAt.pc endAt.stack endAt.memory t ∧
      (endAt.memory = [] → t.machineState.memory.data.toList = []) ∧
      gas t = gas s - (cost+100) ∧ gas t < k ∧ out = reference t k

theorem Access.temp (h : Access s i cost need ⟨pc,0::v::stack,m⟩ st out)
    (hit : V1.code[pc]? = some 0x5d) (height : stack.length ≤ 1024) :
    Temp s i cost need v ⟨pc+1,stack,m⟩ st out := by
  unfold Access at h
  unfold Temp
  by_cases low : gas s < need
  · rw [ite_eq_left low] at h
    rwa [ite_eq_left (show gas s < max need (cost+100) by omega)]
  rw [ite_eq_right low] at h
  obtain ⟨u,(_|k),ready,hist,same,mem,left,lt,eq⟩ := h
  · omega
  obtain ⟨t,step,r,memory,spent,hv⟩ := tstore ready hist hit height
  rw [eq]
  split
  next short =>
    rw [ite_eq_left (show gas u < 100 by omega)] at step
    exact Pure.Client.fail step
  next enough =>
    rw [ite_eq_right (show ¬gas u < 100 by omega),same.env] at step
    split
    next forbidden =>
      rw [ite_eq_left forbidden] at step
      unfold refStep at step
      unfold reference
      rw [Ethereum.EVM.X]
      simp only [step,bind,Except.bind]
    next allowed =>
      rw [ite_eq_right allowed] at step
      exact ⟨u,t,k,same,hv,(markedMirror hist _).same hv,r,
        fun e => by rw [memory,mem e],by omega,by omega,Pure.Client.resume step hv.env⟩

structure Locked (s t : State) (post : Storage.State) : Prop where
  mounted : Mounted t
  env : t.executionEnv = s.executionEnv
  active : lock t = ⟨1⟩
  writable : t.executionEnv.perm = true
  installed : Slots.Mirror t post
  other : ∀ a, a ≠ s.executionEnv.codeOwner → t.accountMap.get? a = s.accountMap.get? a

theorem Locked.same (h : Locked s t st) (ht : Pure.Untouched t u) : Locked s u st :=
  ⟨h.mounted.same ht,ht.env.trans h.env,(lock_same ht).trans h.active,
    by rw [ht.env,h.writable],h.installed.same ht,by rw [ht.accounts]; exact h.other⟩

def Protected (s : State) (i : Input) (cost pc : Nat) (stack : List Nat)
    (post : Storage.State) (out : Result) : Prop :=
  if gas s < cost+100 then out = .error .OutOfGass
  else if ¬s.executionEnv.perm then out = .error .StaticModeViolation
  else ∃ t, Locked s t post ∧ gas t = gas s - (cost+100) ∧
    Resume t i 24 ⟨pc+12,t.executionEnv.codeOwner.val::stack,
      write 32 0x23b872dd ++ write 32 t.executionEnv.source.val⟩ out

theorem Access.protect (h : Access s i cost cost ⟨pc,0::1::stack,[]⟩ st out)
    (mounted : Mounted s) (whereAt : pc = 300 ∨ pc = 602) (height : stack.length ≤ 6) :
    Protected s i cost (pc+1) stack st out := by
  have r := h.temp (by rcases whereAt with rfl|rfl <;> rfl) (by omega)
  unfold Temp at r
  rw [max_eq_right (Nat.le_add_right _ _)] at r
  unfold Protected
  split
  next low => rwa [ite_eq_left low] at r
  next high =>
    rw [ite_eq_right high] at r
    split
    next forbidden => rwa [ite_eq_left forbidden] at r
    next allowed =>
      rw [ite_eq_right allowed] at r
      obtain ⟨u,t,k,same,hv,hist,ready,mem,spent,lt,eq⟩ := r
      have mu := mounted.transport same.env same.other
      have mt := (mu.transport (t:=mark u (.ofNat 1)) rfl (markedOther _ _)).same hv
      have env : t.executionEnv = s.executionEnv := hv.env.trans same.env
      have initial : Pure.Ready V1.code i ⟨pc+1,stack,[]⟩ t :=
        ⟨ready.installed,ready.args,by unfold frame; rw [ready.pos,ready.stackEq,mem rfl],
          ready.active,ready.size,ready.bound⟩
      refine ⟨t,⟨mt,env,(lock_same hv).trans (markedLock _ _),
        by rw [env]; exact not_not.mp allowed,hist,?_⟩,spent,fill ?_ ?_ height⟩
      · intro a neq
        rw [hv.accounts,markedOther _ _ a (by rw [same.env]; exact neq),same.other a neq]
      · rw [Resume,ite_eq_right (Nat.not_lt_zero _)]
        exact ⟨t,k,initial,⟨rfl,rfl,rfl⟩,rfl,lt,eq⟩
      · omega

end FormalEVM.Bridge.ERC20.Pool
