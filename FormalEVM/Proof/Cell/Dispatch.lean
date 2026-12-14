import FormalEVM.Proof.Cell.Code
import FormalEVM.Proof.Library
import FormalEVM.EVM.Storage

namespace FormalEVM.Proof.Cell
open EVM
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {r w : Nat} {b : Bytes}

def sig (i : Input) := read 4 i.data

private theorem readSelector {s : Nat} (h : s < 2^32) : read 4 (write 4 s) = s :=
  (read_write 4 s).trans (Nat.mod_eq_of_lt h)

/-- The first comparison can only select the update path or the second check. -/
theorem route (i : Input) (fits : w < 2^32) (dest : 43 ∈ jumpdests (runtime r w b)) :
    Path (runtime r w b) i {} 33 ⟨if sig i = w then 43 else 15,[sig i],[]⟩ := by
  refine Path.first (g := 2) (b := ⟨1,[0],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨2,[read 32 i.data],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨4,[224,read 32 i.data],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨5,[sig i],[]⟩) (by unfold sig; rw [← selector]; rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨6,[sig i,sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨11,[w,sig i,sig i],[]⟩) (by
    conv => rhs; rw [← readSelector fits]
    rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨12,[flag (w = sig i),sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨14,[43,flag (w = sig i),sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 10) (b := ⟨if sig i = w then 43 else 15,[sig i],[]⟩) ?_ (by simp) (.refl _)
  change (if flag (w = sig i) = 0 then Action.next 10 ⟨15,[sig i],[]⟩
    else if 43 ∈ jumpdests (runtime r w b) then .next 10 ⟨43,[sig i],[]⟩ else .exception) = _
  by_cases h : sig i = w <;> simp [dest,flag,h,eq_comm] <;> exact Ne.symm h

def readFault (r : Nat) (i : Input) := i.value ||| (flag (i.data.length < 4) ||| (r ^^^ sig i))

def writeFault (i : Input) := i.value ||| flag (i.data.length < 36)

theorem readGate (i : Input) (fits : r < 2^32) (dest : 39 ∈ jumpdests (runtime r w b)) :
    Path (runtime r w b) i ⟨15,[sig i],[]⟩ 35 ⟨if readFault r i = 0 then 31 else 39,[],[]⟩ := by
  refine Path.first (g := 3) (b := ⟨20,[r,sig i],[]⟩) (by
    conv => rhs; rw [← readSelector fits]
    rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨21,[r ^^^ sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨23,[4,r ^^^ sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 2) (b := ⟨24,[i.data.length,4,r ^^^ sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨25,[flag (i.data.length < 4),r ^^^ sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨26,[flag (i.data.length < 4) ||| (r ^^^ sig i)],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 2) (b := ⟨27,[i.value,flag (i.data.length < 4) ||| (r ^^^ sig i)],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨28,[readFault r i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨30,[39,readFault r i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 10) (b := ⟨if readFault r i = 0 then 31 else 39,[],[]⟩) ?_ (by simp) (.refl _)
  change (if readFault r i = 0 then Action.next 10 ⟨31,[],[]⟩
    else if 39 ∈ jumpdests (runtime r w b) then .next 10 ⟨39,[],[]⟩ else .exception) = _
  rw [ite_eq_left dest]
  split <;> rfl

theorem writeGate (i : Input) (dest : 39 ∈ jumpdests (runtime r w b)) :
    Path (runtime r w b) i ⟨43,[sig i],[]⟩ 27 ⟨if writeFault i = 0 then 53 else 39,[sig i],[]⟩ := by
  refine Path.first (g := 1) (b := ⟨44,[sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨46,[36,sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 2) (b := ⟨47,[i.data.length,36,sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨48,[flag (i.data.length < 36),sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 2) (b := ⟨49,[i.value,flag (i.data.length < 36),sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨50,[writeFault i,sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨52,[39,writeFault i,sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 10) (b := ⟨if writeFault i = 0 then 53 else 39,[sig i],[]⟩) ?_ (by simp) (.refl _)
  change (if writeFault i = 0 then Action.next 10 ⟨53,[sig i],[]⟩
    else if 39 ∈ jumpdests (runtime r w b) then .next 10 ⟨39,[sig i],[]⟩ else .exception) = _
  rw [ite_eq_left dest]
  split <;> rfl

theorem rejected (r w : Nat) (b : Bytes) (i : Input) (stack : List Nat)
    (small : stack.length ≤ 2) :
    Path (runtime r w b) i ⟨39,stack,[]⟩ 5 ⟨42,0::0::stack,[]⟩ ∧
    step (runtime r w b) i ⟨42,0::0::stack,[]⟩ = .halt 0 true [] := by
  refine ⟨?_,rfl⟩
  refine Path.first (g := 1) (b := ⟨40,stack,[]⟩) rfl (by simp; omega) ?_
  refine Path.first (g := 2) (b := ⟨41,0::stack,[]⟩) rfl (by simp; omega) ?_
  exact Path.first (g := 2) (b := ⟨42,0::0::stack,[]⟩) rfl (by simp; omega) (.refl _)

end FormalEVM.Proof.Cell
