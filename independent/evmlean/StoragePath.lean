import Stateful
import Span

/-! An independently checked straight-line or branching region. A local
    Storage.Path gives its precise boundary, price, sentry and post-state.
    The only places a proof can stop are instructions at which Storage.step
    cannot make a .next transition. In particular an unsupported instruction
    cannot be silently accepted as the completion of an external frame. -/
namespace FormalEVM.Bridge.Slots
open Ethereum (State)
open FormalEVM.EVM
set_option maxHeartbeats 900000

variable {code m : Bytes} {i : Input} {pc fee need fuel : Nat}
  {stack : List Nat} {s t : State} {st post : Storage.State} {a b : Frame}

def Segment (code : Bytes) (i : Input) (s : State) (a : Frame) (fee need : Nat)
    (b : Frame) (post : Storage.State)
    (out : Except Ethereum.EVM.ExecutionException (Ethereum.ExecutionResult State)) : Prop :=
  if gas s < need then out = .error .OutOfGass else
    ∃ t k, Ready code i b.pc b.stack b.memory t ∧ Mirror t post ∧ Outside s t ∧
      (b.memory = [] → a.memory = [] ∧ t.machineState.memory = s.machineState.memory) ∧
      gas t = gas s-fee ∧ gas t < k ∧ out = reference t k

def Follows (code : Bytes) (i : Input) (pc : Nat) (stack : List Nat) :=
  ∀ (m : Bytes) (s : State) (st : Storage.State),
    Ready code i pc stack m s → Mirror s st →
    ∀ {fee need b post fuel}, gas s < fuel →
      Storage.Path code i (env s) ⟨pc,stack,m⟩ st fee need b post →
      Segment code i s ⟨pc,stack,m⟩ fee need b post (reference s fuel)

private theorem stationary (r : Ready code i pc stack m s) (mirror : Mirror s st)
    (limit : gas s < fuel) :
    Segment code i s ⟨pc,stack,m⟩ 0 0 ⟨pc,stack,m⟩ st (reference s fuel) := by
  rw [Segment,ite_eq_right (Nat.not_lt_zero _)]
  exact ⟨s,fuel,r,mirror,.same ⟨rfl,rfl,rfl⟩,fun h => ⟨h,rfl⟩,rfl,limit,rfl⟩

private theorem following (edge : ∀ m s st, Ready code i pc stack m s → Mirror s st →
    Move (Follows code i) s st code i pc stack m) : Follows code i pc stack := by
  intro m s st ready h fee need b post fuel bound path
  cases path with
  | refl => exact stationary ready h bound
  | @cons _ next _ _ middle _ g guard paid required actual len path =>
    obtain ⟨⟨cost,sentry,forbidden,dest,words,data,t,after,pos,_,localStep,external,nextReady,
      spent,same,updated,empty,tail⟩⟩ := edge m s st ready h
    rw [actual] at localStep
    cases forbidden
    case true => contradiction
    simp only [Bool.false_eq_true,↓reduceIte] at localStep external
    cases localStep
    cases fuel with
    | zero => omega
    | succ k =>
      by_cases low : gas s < g
      · rw [Segment,ite_eq_left (by omega : gas s < max guard (g + required))]
        rw [ite_eq_left low] at external
        exact Pure.Client.fail external
      rw [ite_eq_right low] at external
      by_cases guardLow : gas s < guard
      · rw [Segment,ite_eq_left (by omega : gas s < max guard (g + required))]
        rw [ite_eq_left guardLow] at external
        exact Pure.Client.fail external
      rw [ite_eq_right guardLow] at external
      rw [Pure.Client.resume external same.env]
      rw [←same.original] at path
      have later := tail _ _ _ nextReady updated (by omega : gas t < k) path
      unfold Segment at later ⊢
      split
      next small => rwa [ite_eq_left (show gas t < required by omega)] at later
      next enough =>
        rw [ite_eq_right (show ¬gas t < required by omega)] at later
        obtain ⟨u,n,a,z,safe,mem,left,lt,eq⟩ := later
        refine ⟨u,n,a,z,same.trans updated.existsOwner safe,?_,by omega,lt,eq⟩
        exact fun h => ⟨(empty (mem h).1).1,(mem h).2.trans (empty (mem h).1).2⟩

def region (code : Bytes) (i : Input) : Scheme code i := ⟨Follows code i,following⟩

abbrev Region (code : Bytes) (i : Input) := Proves (region code i)

theorem boundary (stop : ∀ m e st g guard next after,
    Storage.step code i e ⟨pc,stack,m⟩ st ≠ .next g guard next after) :
    Region code i pc stack := by
  intro m s st ready mirror fee need b post fuel limit path
  cases path with
  | refl => exact stationary ready mirror limit
  | cons actual _ _ => exact (stop _ _ _ _ _ _ _ actual).elim

theorem replay (proof : Region code i a.pc a.stack)
    (path : Storage.Path code i (env s) a st fee need b post)
    (ready : Ready code i a.pc a.stack a.memory s) (mirror : Mirror s st)
    (limit : gas s < fuel) :
    Segment code i s a fee need b post (reference s fuel) :=
  proof _ _ _ ready mirror limit path

end FormalEVM.Bridge.Slots
