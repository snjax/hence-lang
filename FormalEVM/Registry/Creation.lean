import FormalEVM.Registry.Code
import FormalEVM.Proof.Deployment

namespace FormalEVM.Registry
open EVM Proof
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

theorem creation (d : Config) (i : Input) (gas : Nat) :
    run d.creation i gas = (boot d.runtime 67 i).settle gas := by
  apply verified (n := 10)
  rw [advance (fr := ⟨1,[i.value],[]⟩) (g := 2) (by rfl) (by simp)]
  rw [advance (fr := ⟨3,[13,i.value],[]⟩) (g := 3) (by rfl) (by simp)]
  have edge : step d.creation i ⟨3,[13,i.value],[]⟩ =
      if i.value = 0 then .next 10 ⟨4,[],[]⟩ else .next 10 ⟨13,[],[]⟩ := by rfl
  unfold boot
  split
  next h =>
    rw [ite_eq_left h] at edge
    rw [advance edge (by simp)]
    rw [advance (fr := ⟨6,[167],[]⟩) (g := 3) (by rfl) (by simp)]
    rw [advance (fr := ⟨7,[167,167],[]⟩) (g := 3) (by rfl) (by simp)]
    rw [advance (fr := ⟨9,[17,167,167],[]⟩) (g := 3) (by rfl) (by simp)]
    rw [advance (fr := ⟨10,[0,17,167,167],[]⟩) (g := 2) (by rfl) (by simp)]
    rw [advance (fr := ⟨11,[167],d.runtime⟩) (g := 39) (by
      change Action.next (3 + 3 * words 167 + expand [] 0 167)
        ⟨11,[167],put [] 0 (slice d.creation 17 167)⟩ = _
      have copy : slice d.creation 17 167 = d.runtime := by
        rw [slice,show d.creation.drop 17 = d.runtime from rfl,←d.size]
        simp
      have charge : 3 + 3 * words 167 + expand [] 0 167 = 39 := rfl
      rw [copy,charge]
      simp [put,slice]) (by simp)]
    rw [advance (fr := ⟨12,[0,167],d.runtime⟩) (g := 2) (by rfl) (by simp)]
    rw [halt (g := 0) (r := false) (data := d.runtime) (by
      change Action.halt (expand d.runtime 0 167) false (slice d.runtime 0 167) = _
      rw [show expand d.runtime 0 167 = 0 by simp [expand,d.size],←d.size]
      simp [EVM.slice])]
  next h =>
    rw [ite_eq_right h] at edge
    rw [advance edge (by simp)]
    rw [advance (fr := ⟨14,[],[]⟩) (g := 1) (by rfl) (by simp)]
    rw [advance (fr := ⟨15,[0],[]⟩) (g := 2) (by rfl) (by simp)]
    rw [advance (fr := ⟨16,[0,0],[]⟩) (g := 2) (by rfl) (by simp)]
    rw [halt (g := 0) (r := true) (data := []) (by rfl)]

def Config.total (d : Config) := EVM.Deployment.base d.creation + 67 + EVM.Deployment.deposit d.runtime

theorem deployment (d : Config) :
    Proof.Deployment.Price d.program.base.contract d.creation d.runtime
      (EVM.Deployment.base d.creation) d.total :=
  Proof.Deployment.ofBoot (Proof.initSpec rfl rfl rfl rfl) (creation d)
    ⟨show 184 ≤ 49152 by decide,rfl,rfl,rfl⟩

end FormalEVM.Registry
