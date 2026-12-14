import full.SearchEntry
import full.SearchLoop

namespace Proof.Search.VM
open AMM
open Guard (cap)
open Proof.Curve (product)
set_option maxRecDepth 70000
set_option maxHeartbeats 7000000

def costV := fuel true 10 108
def costD := fuel false (costV+21) 108
def invoke (e : Frame) (s : Store) := run e (costD+54) (code 0) [] (fun _ => 0) s []

theorem second (e : Frame) (m s : Store) (a w y z d : Nat)
    (fit : Fits a w d z) (hy : 0 < y) (yc : y < cap) (hd : 0 < d)
    (count : m 0 = 108) (mem : m 32 = d) :
    head e m s true costV a w d z 0 y = .ok s [d,virtual a w y z d] [] := by
  obtain ⟨b,m',stored,h⟩ := iterations e m s true 10 a w d z 0 y 107 fit hy yc.le
    (by decide) count (by simp [ok,product,hd])
  rw [returned,stored,mem] at h
  exact h

theorem first (e : Frame) (m s : Store) (a x y z : Nat)
    (fit : Fits a x y z) (count : m 0 = 108) :
    ∃ m' : Store, m' 0 = 108 ∧ m' 32 = invariantD a x y z ∧
    head e m s false costD a x y z 0 cap =
      head e m' s true costV (e.d.load 0) (e.d.load 128) (invariantD a x y z)
        (e.d.load 96) 0 (e.d.load 64) := by
  obtain ⟨b,m',_,h⟩ := iterations e m s false (costV+21) a x y z 0 cap 107 fit
    (by decide) le_rfl (by decide) count (by simp [ok])
  have eq : lower (ok false a x y z) (107+1) 0 cap = invariantD a x y z := by
    exact congrArg (fun f => lower f 108 0 cap)
      (show ok false a x y z = (fun u => decide (u^4 ≤ product a x y z u)) from rfl)
  have mem (d : Nat) : put (put m' 32 d) 0 108 32 = d := by rfl
  rw [bridge,eq] at h
  exact ⟨put (put m' 32 (invariantD a x y z)) 0 108,rfl,mem _,h⟩

theorem badABI (e : Frame) (s : Store) (bad : ¬ valid e.d) : invoke e s = .revert := by
  unfold invoke
  rw [prelude,(classify _ _).2 bad]

def params (d : Dispatch.Input) :=
  Domain (d.load 0) (d.load 32) (d.load 64) (d.load 96) (d.load 128)
def candidate (d : Dispatch.Input) :=
  answer (d.load 0) (d.load 32) (d.load 64) (d.load 96) (d.load 128)

theorem fromPC0 (e : Frame) (s : Store) (size : e.d.size = 160) (value : e.d.value = 0)
    (u : params e.d) :
    let r := candidate e.d
    invoke e s = .ok s [r.d,r.v] [] ∧ Guard.valid r ∧ r.v+1 ≤ e.d.load 64 := by
  unfold params at u
  have f : Fits (e.d.load 0) (e.d.load 32) (e.d.load 64) (e.d.load 96) :=
    ⟨u.small,u.input.trans_lt u.size,by have := u.right; omega,by have := u.third; omega⟩
  have abi : valid e.d := ⟨size,value,u.small,f.xlt,f.tlt,f.zlt,u.size⟩
  have h := complete u
  have b := h.1
  simp only [Guard.valid,Bool.and_eq_true] at b
  obtain ⟨_,hd,_,_,_,_,_,pos⟩ := of_decide_eq_true b.1.1
  refine ⟨?_,h⟩
  obtain ⟨m,cnt,stored,firstLoop⟩ := first e (put (fun _ => 0) 0 108) s _ _ _ _ f rfl
  unfold invoke
  rw [prelude,(classify _ _).1 abi,firstLoop]
  exact second e m s _ _ _ _ _ ⟨u.small,u.size,hd,f.zlt⟩ u.out f.tlt pos cnt stored

theorem bounds : costD+54 = 22657 := by decide +kernel
end Proof.Search.VM
