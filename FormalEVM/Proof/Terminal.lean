import FormalEVM.EVM.Path

namespace FormalEVM.EVM.Path

theorem terminal {code : Bytes} {i : Input} {a b : Frame} {cost c : Nat}
    {r : Bool} {data : Bytes} (p : Path code i a cost b)
    (h : step code i b = .halt c r data) (fuel gas : Nat) (hf : gas < fuel) :
    drive code i fuel gas a = (Bill.mk (cost+c) r data).settle gas := by
  have last : ∀ n g, g < n →
      drive code i n g b = (Bill.mk c r data).settle g := by
    rintro (_|n) g hg
    · omega
    simp [drive,h,Bill.settle]
  rw [p.drive_to hf _ last]
  simp only [Bill.settle]
  split
  · rw [ite_eq_left (by omega)]
  · split
    · rw [ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), Nat.sub_sub]

theorem caller {code : Bytes} {i : Input} {b : Frame} {cost c : Nat}
    {r : Bool} {data : Bytes} (p : Path code i {} cost b)
    (h : step code i b = .halt c r data) (gas : Nat) :
    run code i gas = (Bill.mk (cost+c) r data).settle gas :=
  p.terminal h _ gas (Nat.lt_succ_self _)

end FormalEVM.EVM.Path
