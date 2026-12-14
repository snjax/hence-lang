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
      if i.value = 0 then .next 10 ⟨4,[],[]⟩ else .next 10 ⟨13,[],[]⟩ := by
    rcases d with ⟨_,_,_,w⟩
    cases w <;> rfl
  unfold boot
  split
  next h =>
    rw [ite_eq_left h] at edge
    rw [advance edge (by simp)]
    rw [advance (fr := ⟨6,[d.sizeBytes],[]⟩) (g := 3) (by rcases d with ⟨_,_,_,w⟩; cases w <;> rfl) (by simp)]
    rw [advance (fr := ⟨7,[d.sizeBytes,d.sizeBytes],[]⟩) (g := 3) (by rfl) (by simp)]
    rw [advance (fr := ⟨9,[17,d.sizeBytes,d.sizeBytes],[]⟩) (g := 3) (by rfl) (by simp)]
    rw [advance (fr := ⟨10,[0,17,d.sizeBytes,d.sizeBytes],[]⟩) (g := 2) (by rfl) (by simp)]
    rw [advance (fr := ⟨11,[d.sizeBytes],d.runtime⟩) (g := 27) (by
      change Action.next (3 + 3 * words d.sizeBytes + expand [] 0 d.sizeBytes)
        ⟨11,[d.sizeBytes],put [] 0 (slice d.creation 17 d.sizeBytes)⟩ = _
      have copy : slice d.creation 17 d.sizeBytes = d.runtime := by
        rw [slice,show d.creation.drop 17 = d.runtime from rfl,←d.size]
        simp
      have charge : 3 + 3 * words d.sizeBytes + expand [] 0 d.sizeBytes = 27 := by
        unfold Config.sizeBytes
        split <;> rfl
      rw [copy,charge]
      simp [put,slice]) (by simp)]
    rw [advance (fr := ⟨12,[0,d.sizeBytes],d.runtime⟩) (g := 2) (by rfl) (by simp)]
    rw [halt (g := 0) (r := false) (data := d.runtime) (by
      change Action.halt (expand d.runtime 0 d.sizeBytes) false (slice d.runtime 0 d.sizeBytes) = _
      rw [show expand d.runtime 0 d.sizeBytes = 0 by simp [expand,d.size],←d.size]
      simp [EVM.slice])]
  next h =>
    rw [ite_eq_right h] at edge
    rw [advance edge (by simp)]
    rw [advance (fr := ⟨14,[],[]⟩) (g := 1) (by rfl) (by simp)]
    rw [advance (fr := ⟨15,[0],[]⟩) (g := 2) (by rfl) (by simp)]
    rw [advance (fr := ⟨16,[0,0],[]⟩) (g := 2) (by rfl) (by simp)]
    rw [halt (g := 0) (r := true) (data := []) (by rfl)]

end FormalEVM.Proof.Account.Proxy
