import FormalEVM.Proof.Cell.Tight.Code
import FormalEVM.Proof.Cell.Run

namespace FormalEVM.Proof.Cell.Tight
open EVM
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {plain : Bool} {r w : Nat} {b : Bytes}

theorem full {i : Input} (nz : r % 256 ≠ 0) (hit : sig i = r) : 4 ≤ i.data.length := by
  apply Nat.le_of_not_gt
  intro h
  have short : i.data.drop 3 = [] := List.drop_eq_nil_of_le (by omega)
  change read (3+1) i.data = r at hit
  rw [read_split,short,show read 1 [] = 0 from rfl] at hit
  apply nz
  rw [← hit]
  simp

private theorem encoded {s : Nat} (h : s < 2^32) : read 4 (write 4 s) = s :=
  (read_write 4 s).trans (Nat.mod_eq_of_lt h)

def tag (r : Nat) (i : Input) := r ^^^ sig i

theorem route (i : Input) (fits : r < 2^32) (dest : 30 ∈ jumpdests (runtime plain r w b)) :
    Path (runtime plain r w b) i {} 33 ⟨if sig i = r then 15 else 30,[tag r i],[]⟩ := by
  refine Path.first (g := 2) (b := ⟨1,[0],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨2,[read 32 i.data],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨4,[224,read 32 i.data],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨5,[sig i],[]⟩) (by unfold sig; rw [← selector]; rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨10,[r,sig i],[]⟩) ?_ (by simp) ?_
  · conv => rhs; rw [← encoded fits]
    rfl
  refine Path.first (g := 3) (b := ⟨11,[tag r i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨12,[tag r i,tag r i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨14,[30,tag r i,tag r i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 10) (b := ⟨if sig i = r then 15 else 30,[tag r i],[]⟩) ?_ (by simp) (.refl _)
  change (if tag r i = 0 then Action.next 10 ⟨15,[tag r i],[]⟩
    else if 30 ∈ jumpdests (runtime plain r w b) then .next 10 ⟨30,[tag r i],[]⟩ else .exception) = _
  have eq : tag r i = 0 ↔ sig i = r := (xor_zero _ _).trans eq_comm
  by_cases h : sig i = r
  · rw [ite_eq_left (eq.mpr h),ite_eq_left h]
  · rw [ite_eq_right (mt eq.mp h),ite_eq_left dest,ite_eq_right h]

theorem readGate (i : Input) (dest : 26 ∈ jumpdests (runtime plain r w b)) :
    Path (runtime plain r w b) i ⟨15,[0],[]⟩ 15 ⟨if i.value = 0 then 19 else 26,[0],[]⟩ := by
  refine Path.first (g := 2) (b := ⟨16,[i.value,0],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨18,[26,i.value,0],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 10) (b := ⟨if i.value = 0 then 19 else 26,[0],[]⟩) ?_ (by simp) (.refl _)
  change (if i.value = 0 then Action.next 10 ⟨19,[0],[]⟩
    else if 26 ∈ jumpdests (runtime plain r w b) then .next 10 ⟨26,[0],[]⟩ else .exception) = _
  rw [ite_eq_left dest]
  split <;> rfl

def fault (w : Nat) (i : Input) := i.value ||| (flag (i.data.length < 36) ||| (w ^^^ sig i))

theorem writeGate (i : Input) (fits : (r ^^^ w) < 2^32)
    (dest : 26 ∈ jumpdests (runtime plain r w b)) :
    Path (runtime plain r w b) i ⟨30,[tag r i],[]⟩ 36 ⟨if fault w i = 0 then 47 else 26,[],[]⟩ := by
  refine Path.first (g := 1) (b := ⟨31,[tag r i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨36,[r ^^^ w,tag r i],[]⟩) ?_ (by simp) ?_
  · conv => rhs; rw [← encoded fits]
    rfl
  refine Path.first (g := 3) (b := ⟨37,[w ^^^ sig i],[]⟩) ?_ (by simp) ?_
  · have cancel : (r ^^^ w) ^^^ tag r i = w ^^^ sig i := by
      rw [tag,Nat.xor_comm r w,Nat.xor_assoc,← Nat.xor_assoc r r]
      simp
    rw [← cancel]; rfl
  refine Path.first (g := 3) (b := ⟨39,[36,w ^^^ sig i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 2) (b := ⟨40,[i.data.length,36,w ^^^ sig i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨41,[flag (i.data.length < 36),w ^^^ sig i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨42,[flag (i.data.length < 36) ||| (w ^^^ sig i)],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 2) (b := ⟨43,[i.value,flag (i.data.length < 36) ||| (w ^^^ sig i)],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨44,[fault w i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨46,[26,fault w i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 10) (b := ⟨if fault w i = 0 then 47 else 26,[],[]⟩) ?_ (by simp) (.refl _)
  change (if fault w i = 0 then Action.next 10 ⟨47,[],[]⟩
    else if 26 ∈ jumpdests (runtime plain r w b) then .next 10 ⟨26,[],[]⟩ else .exception) = _
  rw [ite_eq_left dest]
  split <;> rfl

end FormalEVM.Proof.Cell.Tight
