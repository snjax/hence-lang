import token.Complete
import Jaune.Hash

namespace Fixed
set_option maxHeartbeats 2000000

-- A concrete specialization of the parametric hash, using the same Jaune
-- implementation as the independent finite replays.
def keccak (x y : Nat) : Nat :=
  (Jaune.Bytes.keccak ((word x ++ word y).map UInt8.ofNat)).toNat

def references (c : Nat) : Request → List Nat
  | .balanceOf i => [i]
  | .allowance o s => [o,s]
  | .approve s _ | .transfer s _ => [c,s]
  | .transferFrom s d _ => [s,d,c]
  | _ => []

def addresses (f : Frame) :=
  references f.caller (decode (Dispatch.calldata f.data f.value))

def distinct : List Nat → List Nat
  | [] => []
  | x::xs =>
    let tail := distinct xs
    if x ∈ tail then tail else x::tail

theorem mem_distinct (x : Nat) (xs : List Nat) : x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons y ys ih =>
    rw [distinct]
    split <;> simp [ih]; grind

theorem distinct_nd (xs : List Nat) : (distinct xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [distinct]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

def scope (sender : Nat) (fs : List Frame) := distinct (sender :: fs.flatMap addresses)

theorem scope_covers {f : Frame} {fs : List Frame} (sender : Nat) (hf : f ∈ fs) :
    f.covered (scope sender fs) := by
  have sub (x : Nat) (hx : x ∈ addresses f) : x ∈ scope sender fs :=
    (mem_distinct ..).mpr (List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨f,hf,hx⟩)))
  unfold Frame.covered
  unfold addresses at sub
  generalize decode (Dispatch.calldata f.data f.value) = q at sub ⊢
  cases q <;> simp [Covers,references] at sub ⊢ <;> grind

def slots (u : List Nat) := u.map Slot.balance ++ u.flatMap (fun i => u.map (Slot.allowance i))

theorem enum {u : List Nat} {i : Slot} (hi : used u i) : i ∈ slots u := by
  cases i <;> simp [slots,used] at * <;> grind

-- Finite, executable precondition, outside the deployed contract.
def layoutOK (h : Hash) (u : List Nat) :=
  let rows := (slots u).map (fun i => (i, key h i))
  rows.all fun (i,x) => rows.all fun (j,y) => decide (x = y → i = j)

theorem separated {h : Hash} {u : List Nat} (ok : layoutOK h u = true) : Separated h u := by
  intro i j hi hj
  unfold layoutOK at ok
  simp only [List.all_eq_true, List.mem_map, decide_eq_true_eq] at ok
  exact ok (i,key h i) ⟨i,enum hi,rfl⟩ (j,key h j) ⟨j,enum hj,rfl⟩

theorem keccak_complete (self sender value : Nat) (fs : List Frame) (nz : sender ≠ 0)
    (ok : layoutOK keccak (scope sender fs) = true) :
    Artifact ∧ deploy keccak self sender value =
      .ok runtime (event self transferTopic 0 sender ERC20.supply) (initial keccak sender) ∧
    Trace keccak self (scope sender fs) (initial keccak sender) (minted sender) fs :=
  ⟨artifact, complete (distinct_nd _) (separated ok) ((mem_distinct ..).mpr (by simp)) nz self value fs
    (fun _ hf => scope_covers sender hf)⟩

#print axioms keccak_complete
end Fixed
