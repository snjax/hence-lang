import token.Keccak

namespace Fixed.Strict
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000

def image := ((blocksFrom "token/creation.hex" "all" : Dispatch.Image).head!).2
def program : Program := ⟨image, [1090, 1065, 1041, 1033, 1003, 959, 945, 938, 929, 911, 902, 880, 863, 846, 829, 825, 820, 781, 765, 759, 748, 740, 723, 650, 645, 640, 594, 527, 488, 482, 421, 405, 389, 345, 310, 284, 258, 232, 206, 180, 154, 128, 124, 104, 91], by decide +kernel⟩

def create (h : Hash) (self sender value : Nat) :=
  exec program ⟨h,self,sender,Dispatch.calldata [] value,false⟩ 64 image [] {} (fun _ => 0) []

theorem copied : (image.drop 108).take 999 = runtime := by decide +kernel

theorem raw (h : Hash) (self sender value : Nat) :
    create h self sender value =
      if value = 0 then
        if Dispatch.flag (sender = 0) = 0 then
          .ok ((image.drop 108).take 999) (event self transferTopic 0 sender ERC20.supply)
            (initial h sender)
        else .revert (bad invalidReceiver)
      else .revert [] := by rfl

-- Creation, including both failure modes, needs no hash assumption.
theorem constructor (h : Hash) (self sender value : Nat) :
    create h self sender value =
      if value ≠ 0 then .revert []
      else if sender = 0 then .revert (bad invalidReceiver)
      else .ok runtime (event self transferTopic 0 sender ERC20.supply) (initial h sender) := by
  rw [raw,copied]
  by_cases hv : value = 0 <;> by_cases hs : sender = 0 <;> simp [hv,hs,Dispatch.flag]

-- All finite histories after any successful deployment of the exact image.
theorem complete (self sender value : Nat) (fs : List Frame) :
    image.length = 1107 ∧ runtime.length = 999 ∧
    (if value ≠ 0 then create keccak self sender value = .revert []
     else if sender = 0 then create keccak self sender value = .revert (bad invalidReceiver)
     else create keccak self sender value =
          .ok runtime (event self transferTopic 0 sender ERC20.supply) (initial keccak sender) ∧
       (layoutOK keccak (scope sender fs) = true →
        Trace keccak self (scope sender fs) (initial keccak sender) (minted sender) fs)) := by
  refine ⟨by decide +kernel, artifact.size.1, ?_⟩
  rw [constructor]
  split
  · rfl
  · split
    · rfl
    · exact ⟨rfl,fun ok => (keccak_complete self sender value fs (by assumption) ok).2.2⟩

#print axioms copied
#print axioms constructor
#print axioms complete
end Fixed.Strict
