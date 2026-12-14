import FormalEVM.Token.Table
import FormalEVM.Proof.Segments

namespace FormalEVM.Token
open EVM
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

private theorem writes (m : Bytes) (id : Nat) (size : m.length ≤ 64) :
    let m' := put m 0 (write 32 id)
    put m' 32 (write 32 0) = write 32 id ++ write 32 0 ∧
      expand m 0 32 + expand m' 32 32 + memCost m.length = 6 := by
  have p : put m 0 (write 32 id) = write 32 id ++ m.drop 32 := by rfl
  dsimp only
  rw [p]
  constructor
  · have eq : (write 32 id ++ m.drop 32).drop 64 = [] := by
      apply List.drop_eq_nil_of_le
      rw [List.length_append,write_length,List.length_drop]
      omega
    change write 32 id ++ write 32 0 ++ (write 32 id ++ m.drop 32).drop 64 = _
    rw [eq,List.append_nil]
  · simp [expand, memCost, words]
    have hi : (m.length+31)/32 ≤ 2 := by omega
    have hi' : (32 + (m.length - 32) + 31)/32 ≤ 2 := by omega
    have lo' : 1 ≤ (32 + (m.length - 32) + 31)/32 := by omega
    by_cases z : m.length = 0
    · simp [z]
    by_cases small : m.length ≤ 32
    · rw [show (m.length+31)/32 = 1 by omega, show (32+(m.length-32)+31)/32 = 1 by omega]
    · rw [show (m.length+31)/32 = 2 by omega, show (32+(m.length-32)+31)/32 = 2 by omega]

private theorem invalidAddressPath (i : Input) (e : Storage.Env) (s : Storage.State)
    (stack : List Nat) (m : Bytes) (small : stack.length ≤ 1022) (size : m.length ≤ 64)
    (id : Nat) :
    ∃ last, Storage.Plain code i e ⟨85,id::stack,m⟩ s (26 - memCost m.length) last s ∧
      Storage.step code i e last s = .halt 0 true (write 4 id ++ write 32 0) := by
  let m' := put m 0 (write 32 id)
  let m'' := write 32 id ++ write 32 0
  obtain ⟨mem,cost⟩ := writes m id size
  change expand m 0 32 + expand m' 32 32 + memCost m.length = 6 at cost
  refine ⟨⟨96,28::36::stack,m''⟩, Storage.Path.ofPure ?_, Storage.step_halt ?_⟩
  · refine Path.first (g := 1) (b := ⟨86,id::stack,m⟩) rfl (by simp; omega) ?_
    refine Path.first (g := 2) (b := ⟨87,0::id::stack,m⟩) rfl (by simp; omega) ?_
    refine Path.first (g := 3+expand m 0 32) (b := ⟨88,stack,m'⟩) rfl (by simp; omega) ?_
    refine Path.first (g := 2) (b := ⟨89,0::stack,m'⟩) rfl (by simp; omega) ?_
    refine Path.first (g := 3) (b := ⟨91,32::0::stack,m'⟩) rfl (by simp; omega) ?_
    refine Path.first (g := 3+expand m' 32 32) (b := ⟨92,stack,m''⟩) ?_ (by simp; omega) ?_
    · change Action.next (3+expand m' 32 32) ⟨92,stack,put m' 32 (write 32 0)⟩ = _
      rw [show put m' 32 (write 32 0) = m'' from mem]
    refine Path.first (g := 3) (b := ⟨94,36::stack,m''⟩) rfl (by simp; omega) ?_
    refine Path.first (g := 3) (b := ⟨96,28::36::stack,m''⟩) rfl (by simp; omega) ?_
    rw [show 26 - memCost m.length - 1 - 2 - (3 + expand m 0 32) - 2 - 3 -
        (3 + expand m' 32 32) - 3 - 3 = 0 by omega]
    exact .refl _
  · change Action.halt (expand m'' 28 36) true (write 4 id ++ write 32 0) = _
    rw [expand,show m''.length = 64 from rfl]
    rfl

private theorem errorJump (i : Input) (stack : List Nat) (m : Bytes)
    (small : stack.length ≤ 1022) (id : Nat) (pc : Nat)
    (op : (code[pc]?.getD 0).toNat = 0x56) :
    Path code i ⟨pc,85::id::stack,m⟩ 8 ⟨85,id::stack,m⟩ := by
  refine Path.first (g := 8) (b := ⟨85,id::stack,m⟩) ?_ (by simp; omega) (.refl _)
  have yes : 85 ∈ jumpdests code := by rw [destinations]; decide
  simp only [step,op,ite_eq_left yes]

private theorem errorPath (i : Input) (e : Storage.Env) (s : Storage.State)
    (stack : List Nat) (m : Bytes) (small : stack.length ≤ 1022) (size : m.length ≤ 64)
    (id pc fee : Nat) (p : Path code i ⟨pc,stack,m⟩ fee ⟨85,id::stack,m⟩) :
    ∃ last, Storage.Plain code i e ⟨pc,stack,m⟩ s (fee + 26 - memCost m.length) last s ∧
      Storage.step code i e last s = .halt 0 true (write 4 id ++ write 32 0) := by
  obtain ⟨last,path,halt⟩ := invalidAddressPath i e s stack m small size id
  have cost := (writes m id size).2
  rw [show fee + 26 - memCost m.length = fee + (26 - memCost m.length) by omega]
  exact ⟨last,Storage.join (Storage.Path.ofPure p) path,halt⟩

theorem invalidApproverPath (i : Input) (e : Storage.Env) (s : Storage.State)
    (stack : List Nat) (m : Bytes) (small : stack.length ≤ 1022) (size : m.length ≤ 64) :
    ∃ last, Storage.Plain code i e ⟨52,stack,m⟩ s (41 - memCost m.length) last s ∧
      Storage.step code i e last s = .halt 0 true
        (write 4 (methodID "ERC20InvalidApprover(address)") ++ write 32 0) := by
  rw [show methodID "ERC20InvalidApprover(address)" = (read 4 (code.drop 54)) by decide +kernel]
  refine errorPath i e s stack m small size (read 4 (code.drop 54)) 52 15 ?_
  refine Path.first (g := 1) (b := ⟨53,stack,m⟩) rfl (by simp; omega) ?_
  refine Path.first (g := 3) (b := ⟨58,(read 4 (code.drop 54))::stack,m⟩) rfl (by simp; omega) ?_
  refine Path.first (g := 3) (b := ⟨60,85::(read 4 (code.drop 54))::stack,m⟩) rfl (by simp; omega) ?_
  exact errorJump i stack m small _ _ rfl

theorem invalidSpenderPath (i : Input) (e : Storage.Env) (s : Storage.State)
    (stack : List Nat) (m : Bytes) (small : stack.length ≤ 1022) (size : m.length ≤ 64) :
    ∃ last, Storage.Plain code i e ⟨61,stack,m⟩ s (41 - memCost m.length) last s ∧
      Storage.step code i e last s = .halt 0 true
        (write 4 (methodID "ERC20InvalidSpender(address)") ++ write 32 0) := by
  rw [show methodID "ERC20InvalidSpender(address)" = (read 4 (code.drop 63)) by decide +kernel]
  refine errorPath i e s stack m small size (read 4 (code.drop 63)) 61 15 ?_
  refine Path.first (g := 1) (b := ⟨62,stack,m⟩) rfl (by simp; omega) ?_
  refine Path.first (g := 3) (b := ⟨67,(read 4 (code.drop 63))::stack,m⟩) rfl (by simp; omega) ?_
  refine Path.first (g := 3) (b := ⟨69,85::(read 4 (code.drop 63))::stack,m⟩) rfl (by simp; omega) ?_
  exact errorJump i stack m small _ _ rfl

theorem invalidSenderPath (i : Input) (e : Storage.Env) (s : Storage.State)
    (stack : List Nat) (m : Bytes) (small : stack.length ≤ 1022) (size : m.length ≤ 64) :
    ∃ last, Storage.Plain code i e ⟨70,stack,m⟩ s (41 - memCost m.length) last s ∧
      Storage.step code i e last s = .halt 0 true
        (write 4 (methodID "ERC20InvalidSender(address)") ++ write 32 0) := by
  rw [show methodID "ERC20InvalidSender(address)" = (read 4 (code.drop 72)) by decide +kernel]
  refine errorPath i e s stack m small size (read 4 (code.drop 72)) 70 15 ?_
  refine Path.first (g := 1) (b := ⟨71,stack,m⟩) rfl (by simp; omega) ?_
  refine Path.first (g := 3) (b := ⟨76,(read 4 (code.drop 72))::stack,m⟩) rfl (by simp; omega) ?_
  refine Path.first (g := 3) (b := ⟨78,85::(read 4 (code.drop 72))::stack,m⟩) rfl (by simp; omega) ?_
  exact errorJump i stack m small _ _ rfl

theorem invalidReceiverPath (i : Input) (e : Storage.Env) (s : Storage.State)
    (stack : List Nat) (m : Bytes) (small : stack.length ≤ 1022) (size : m.length ≤ 64) :
    ∃ last, Storage.Plain code i e ⟨79,stack,m⟩ s (30 - memCost m.length) last s ∧
      Storage.step code i e last s = .halt 0 true
        (write 4 (methodID "ERC20InvalidReceiver(address)") ++ write 32 0) := by
  rw [show methodID "ERC20InvalidReceiver(address)" = (read 4 (code.drop 81)) by decide +kernel]
  refine errorPath i e s stack m small size (read 4 (code.drop 81)) 79 4 ?_
  refine Path.first (g := 1) (b := ⟨80,stack,m⟩) rfl (by simp; omega) ?_
  refine Path.first (g := 3) (b := ⟨85,(read 4 (code.drop 81))::stack,m⟩) rfl (by simp; omega) ?_
  exact .refl _

end FormalEVM.Token
