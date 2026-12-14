import FormalEVM.V1.Quote

namespace FormalEVM.V1.Quote
open World World.Execution DSL.Examples.V1

set_option maxRecDepth 12000

def result (p : Process) (d : Direction) (mode x y : Nat) : Nat × EVM.Frame :=
  plan p.env.owner.val p.env.sender.val x y d.inAsset mode
    (EVM.read 32 (p.env.data.drop 4)) (EVM.read 32 (p.env.data.drop 36))

def priceCost (p : Process) (d : Direction) (mode x y : Nat) :=
  loadCost (project p.journal p.env.owner) d + 2 + (result p d mode x y).1

def afterPrice (p : Process) (d : Direction) (mode x y : Nat) :=
  applyStorage p (priceCost p d mode x y) (result p d mode x y).2
    ((project p.journal p.env.owner).touch 0)

variable {p : Process} {d : Direction} {mode x y : Nat}

/-- All price branches up to the transient lock on success or the common
    revert destination on rejection. Includes the storage access and gas
    exhaustion at every intermediate opcode. -/
theorem route (installed : image p = code)
    (cpu : p.cpu = ⟨456,[d.inAsset,mode],[]⟩)
    (slot : p.journal.ledger.state.current p.env.owner 0 = reserves d x y)
    (bx : x ≤ 10^24) (by' : y ≤ 10^24) :
    (priceCost p d mode x y ≤ p.env.gas → Path p (afterPrice p d mode x y)) ∧
    (p.env.gas < priceCost p d mode x y →
      ∀ entry, eval entry p = some ⟨entry,.exception,0,p.observations⟩) := by
  let s := project p.journal p.env.owner
  let g := loadCost s d
  let b := beforeAddress p.env.sender.val x y d.inAsset mode
  let c := afterAddress p.env.owner.val p.env.sender.val x y d.inAsset mode
  let r := result p d mode x y
  let q := applyStorage p g b (s.touch 0)
  let t := next q 2 c q.journal
  have fee : priceCost p d mode x y = g + 2 + r.1 := rfl
  have pre : EVM.Storage.Plain (image p) (Pure.input p.env)
      (context p.journal p.env) p.cpu (project p.journal p.env.owner)
      g b (s.touch 0) := by
    rw [cpu,installed]
    exact load _ _ _ d mode slot bx by'
  by_cases low : p.env.gas < g
  · exact ⟨fun _ => by omega,fun _ entry => storage_short pre low entry⟩
  have pq : Path p q := Path.storage pre (Nat.le_of_not_gt low)
  have addr := step_address (p := q) (by rw [opcode,show image q = code from installed]; rfl)
  by_cases shortAddr : p.env.gas - g < 2
  · exact ⟨fun _ => by omega,fun _ entry => pq entry _ (short addr shortAddr entry)⟩
  have qt : Path q t := Path.advance addr (by decide) (Nat.le_of_not_gt shortAddr)
    (Nat.zero_le _) (show 7 ≤ 1024 by decide)
  have tail : EVM.Storage.Plain (image t) (Pure.input t.env)
      (context t.journal t.env) t.cpu (project t.journal t.env.owner)
      r.1 r.2 (s.touch 0) := by
    rw [show image t = code from installed,
      show project t.journal t.env.owner = s.touch 0 from project_patch _ _ _]
    exact checked _ _ _ _ _ _ bx by'
  constructor
  · intro enough
    have done := Path.storage tail (by change r.1 ≤ p.env.gas - g - 2; omega)
    apply (pq.trans qt).trans
    simpa only [t,q,next,applyStorage,patch_patch,Nat.sub_sub,afterPrice,fee] using done
  · intro low' entry
    exact pq.trans qt entry _ (storage_short tail (by change p.env.gas - g - 2 < r.1; omega) entry)

end FormalEVM.V1.Quote
