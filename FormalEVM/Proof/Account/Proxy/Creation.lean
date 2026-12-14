import FormalEVM.Proof.Account.Proxy.Code

namespace FormalEVM.Proof.Account.Proxy
open EVM Proof
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

theorem creation (d : Config) (i : Input) (gas : Nat) :
    run d.creation i gas = (boot d.runtime 55 i).settle gas := by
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
    rw [advance (fr := ⟨6,[119],[]⟩) (g := 3) (by rfl) (by simp)]
    rw [advance (fr := ⟨7,[119,119],[]⟩) (g := 3) (by rfl) (by simp)]
    rw [advance (fr := ⟨9,[17,119,119],[]⟩) (g := 3) (by rfl) (by simp)]
    rw [advance (fr := ⟨10,[0,17,119,119],[]⟩) (g := 2) (by rfl) (by simp)]
    rw [advance (fr := ⟨11,[119],d.runtime⟩) (g := 27) (by rfl) (by simp)]
    rw [advance (fr := ⟨12,[0,119],d.runtime⟩) (g := 2) (by rfl) (by simp)]
    rw [halt (g := 0) (r := false) (data := d.runtime) (by
      change Action.halt (expand d.runtime 0 119) false (slice d.runtime 0 119) = _
      rw [show expand d.runtime 0 119 = 0 by simp [expand,d.size],←d.size]
      simp [EVM.slice])]
  next h =>
    rw [ite_eq_right h] at edge
    rw [advance edge (by simp)]
    rw [advance (fr := ⟨14,[],[]⟩) (g := 1) (by rfl) (by simp)]
    rw [advance (fr := ⟨15,[0],[]⟩) (g := 2) (by rfl) (by simp)]
    rw [advance (fr := ⟨16,[0,0],[]⟩) (g := 2) (by rfl) (by simp)]
    rw [halt (g := 0) (r := true) (data := []) (by rfl)]

end FormalEVM.Proof.Account.Proxy
