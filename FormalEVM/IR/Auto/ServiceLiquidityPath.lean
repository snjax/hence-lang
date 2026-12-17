import FormalEVM.World.GatedStorage
import FormalEVM.World.GateWrites
import FormalEVM.Proof.Inventory.BootLiteral
import FormalEVM.IR.Region
import FormalEVM.World.ReadPath.Ops

/-! Storage reads through the acquisition of a lock, parameterized by
    code, snapshot and storage. Guard selection belongs to the client. -/
namespace FormalEVM.IR.Auto.ServiceLiquidityEntry
open EVM World.Execution

structure Cut where
  cpu : EVM.Frame
  ledger : Storage.State

/-- A single exact cost for every budget. A load can warm a slot even when
    the guard ultimately rejects. This records the full pre-revert journal. -/
def WarmPath (code : Bytes) (d : Snapshot) (a : EVM.Frame) (s : Storage.State) (z : Cut) (cap : Nat) : Prop :=
  ∃ cost ≤ cap, ∀ p : Process, image p = code → snapshot p = d → p.cpu = a →
    project p.journal p.env.owner = s → Gate.Linear p cost (applyStorage p cost z.cpu z.ledger)

namespace WarmPath
variable {c : Bytes} {d : Snapshot} {a b : EVM.Frame} {s : Storage.State}
  {g pc key cap : Nat} {z : Cut} {xs : List Nat}

theorem done : WarmPath c d a s ⟨a,s⟩ cap := by
  refine ⟨0,Nat.zero_le _,?_⟩
  intro p img snap cpu st
  rw [←st,applyStorage,patch_project]
  exact ReadPath.refl a p img snap cpu

theorem step (h : ReadPath c d a g b) (paid : g ≤ cap)
    (tail : WarmPath c d b s z (cap-g)) : WarmPath c d a s z cap := by
  obtain ⟨k,bound,tail⟩ := tail
  refine ⟨g+k,by omega,?_⟩
  intro p img snap cpu st
  have path := (h p img snap cpu).trans (tail (next p g b p.journal) img snap rfl st)
  simpa only [applyStorage,next,Nat.sub_sub] using path

theorem slot (op : (c[pc]?.getD 0).toNat = 0x54) (room : xs.length < 1024)
    (paid : 2100 ≤ cap)
    (tail : WarmPath c d ⟨pc+1,s.current key::xs,[]⟩ (s.touch key) z (cap-2100)) :
    WarmPath c d ⟨pc,key::xs,[]⟩ s z cap := by
  obtain ⟨k,bound,tail⟩ := tail
  let g := Storage.sloadCost (s.warm key)
  let b : EVM.Frame := ⟨pc+1,s.current key::xs,[]⟩
  have cold : g ≤ 2100 := by unfold g Storage.sloadCost; split <;> decide
  refine ⟨g+k,by omega,?_⟩
  intro p img snap cpu st
  have h : Gate.Linear p g (applyStorage p g b (s.touch key)) := by
    apply Gate.Linear.storage
    rw [img,cpu,st]
    exact Region.load op room
  have path := h.trans (tail (applyStorage p g b (s.touch key)) img snap rfl (project_patch _ _ _))
  rwa [applyStorage_join] at path

theorem fork {test : Prop} [Decidable test] {y n : Cut} {f j v : Nat}
    (eq : v = 0 ↔ test)
    (yes : WarmPath c d ⟨f,xs,[]⟩ s y cap) (no : WarmPath c d ⟨j,xs,[]⟩ s n cap) :
    WarmPath c d ⟨if v = 0 then f else j,xs,[]⟩ s (if test then y else n) cap := by
  by_cases p : test
  · rw [ite_eq_left p, ite_eq_left (eq.mpr p)]
    exact yes
  · rw [ite_eq_right p, ite_eq_right (mt eq.mp p)]
    exact no

theorem shl {x y : Nat} (op : (c[pc]?.getD 0).toNat = 0x1b) (room : xs.length < 1024) :
    ReadPath c d ⟨pc,x::y::xs,[]⟩ 3 ⟨pc+1,(if x < 256 then (y <<< x) % modulus else 0)::xs,[]⟩ :=
  ReadPath.one (by simp only [EVM.step,op]) ⟨by decide,room⟩

open Proof.Inventory.Boot in
theorem immediate (w n : Nat) (op : (c[pc]?.getD 0).toNat = 95+w)
    (arg : read w (c.drop (pc+1)) = n) (width : size n = w) (hi : w ≤ 32)
    (room : xs.length < 1024) :
    ReadPath c d ⟨pc,xs,[]⟩ (pushFee n) ⟨pc+1+w,n::xs,[]⟩ := by
  subst w
  apply ReadPath.pure
  apply push _ room
  simp only [literal,Region.sees,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hi,⟨op,arg⟩,trivial⟩
end WarmPath

def lock (c : Bytes) (pc : Nat) := Region.sees c pc [.lit 1 1,.op 0x5f,.op 0x5d]

theorem acquire {c pc} (ok : lock c pc = true) : Gate.Acquire c pc := by
  simp only [lock,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨p,v⟩,k,t,_⟩ := ok
  exact ⟨p,v,k,t⟩

end FormalEVM.IR.Auto.ServiceLiquidityEntry
