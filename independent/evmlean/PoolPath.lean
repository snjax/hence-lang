import StoragePath
import PoolEntry
import Terminal

namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State)
open FormalEVM.EVM
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {s t : State} {i : Input} {a b : Frame} {n charge fee need : Nat}
  {st post : Storage.State} {out : Result}

theorem asSlots (h : Pure.Ready V1.code i a s) (small : a.memory.length ≤ 2^32) :
    Slots.Ready V1.code i a.pc a.stack a.memory s := by
  have pos := congrArg Frame.pc h.projected
  have stack := congrArg Frame.stack h.projected
  have memory := congrArg Frame.memory h.projected
  change s.machineState.memory.data.toList = _ at memory
  exact ⟨h.installed,h.args,pos,stack,by rw [memory]; exact fun _ => rfl,
    h.active,h.size,h.bound,small⟩

def Access (s : State) (i : Input) (cost minimum : Nat) (a : Frame)
    (st : Storage.State) (out : Result) : Prop :=
  if gas s < minimum then out = .error .OutOfGass
  else ∃ t k, Slots.Ready V1.code i a.pc a.stack a.memory t ∧
    Slots.Mirror t st ∧ Slots.Outside s t ∧
    (a.memory = [] → t.machineState.memory.data.toList = []) ∧
    gas t = gas s-cost ∧ gas t < k ∧ out = reference t k

theorem Resume.access (h : Resume s i charge a out) (mirror : Slots.Mirror s st)
    (small : a.memory.length ≤ 2^32) : Access s i charge charge a st out := by
  unfold Resume at h
  unfold Access
  split
  next low => rwa [ite_eq_left low] at h
  next high =>
    rw [ite_eq_right high] at h
    obtain ⟨t,k,ready,same,left,lt,r⟩ := h
    exact ⟨t,k,asSlots ready small,mirror.same same,.same same,
      fun noMem => (congrArg Frame.memory ready.projected).trans noMem,left,lt,r⟩

theorem Access.follow {minimum : Nat}
    (h : Access s i charge minimum a st out)
    (funded : charge ≤ minimum)
    (region : Slots.Region V1.code i a.pc a.stack)
    (path : Storage.Path V1.code i (Slots.env s) a st fee need b post) :
    Access s i (charge+fee) (max minimum (charge+need)) b post out := by
  unfold Access at *
  by_cases low : gas s < minimum
  · rw [ite_eq_left low] at h
    rwa [ite_eq_left (show gas s < max minimum (charge+need) by omega)]
  rw [ite_eq_right low] at h
  obtain ⟨u,k,a',hist,same,empty,g,lt,eq⟩ := h
  rw [← same.original] at path
  have result := Slots.replay region path a' hist lt
  unfold Slots.Segment at result
  rw [eq]
  by_cases enough : gas s < max minimum (charge+need)
  · rw [ite_eq_left enough]
    rw [ite_eq_left (show gas u < need by omega)] at result
    exact result
  rw [ite_eq_right enough]
  rw [ite_eq_right (show ¬gas u < need by omega)] at result
  obtain ⟨v,l,b',hist',hv,mem,spent,lim,r⟩ := result
  refine ⟨v,l,b',hist',same.trans hist.existsOwner hv,?_,by omega,lim,r⟩
  intro e
  rw [(mem e).2,empty (mem e).1]

theorem Access.more (h : Access s i charge charge a st out)
    (region : Slots.Region V1.code i a.pc a.stack)
    (path : Storage.Plain V1.code i (Slots.env s) a st fee b post) :
    Access s i (charge+fee) (charge+fee) b post out := by
  simpa only [max_eq_right (Nat.le_add_right charge fee)] using h.follow (Nat.le_refl _) region path

def Answer (s : State) (cost minimum : Nat) (d : Bytes) (post : Storage.State)
    (out : Result) : Prop :=
  if gas s < minimum then out = .error .OutOfGass
  else ∃ t data, out = .ok (.success t data) ∧ data.data.toList = d ∧
    gas t = gas s-cost ∧ Slots.Outside s t ∧ Slots.Mirror t post

theorem Access.finish {pc off len : Nat} {m d : Bytes}
    (h : Access s i charge need ⟨pc,[off,len],m⟩ post out)
    (hit : V1.code[pc]? = some 0xf3)
    (last : step V1.code i ⟨pc,[off,len],m⟩ = .halt 0 false d) :
    Answer s charge need d post out := by
  unfold Answer
  unfold Access at h
  split
  next low => rwa [ite_eq_left low] at h
  next high =>
    rw [ite_eq_right high] at h
    obtain ⟨u,k,ready,hist,same,_,left,lt,r⟩ := h
    have rule : Slots.Complete V1.code i pc [off,len] := Slots.halt false hit (by simp)
    have fin := rule m u post post ready hist (gas u+1) k (by omega) lt
    rw [Storage.drive,Storage.step,last] at fin
    change Slots.Matches u post (.done false d (gas u-0), post) (reference u k) at fin
    obtain ⟨v,data,eq,bytes,gasEq,hv,hist'⟩ := fin
    exact ⟨v,data,r.trans eq,bytes,by omega,same.trans hist.existsOwner hv,hist'⟩

end FormalEVM.Bridge.ERC20.Pool
