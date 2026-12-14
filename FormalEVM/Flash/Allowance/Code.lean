import FormalEVM.Flash.Allowance.Token

namespace FormalEVM.Flash.Allowance
open EVM
set_option maxRecDepth 16000
set_option maxHeartbeats 750000

/-- A constructor with one ABI uint256 parameter. CODECOPY at offset 23
    extracts the argument from the end of the initcode, following the exact
    122-byte borrower runtime. The original Grant constructor is unchanged. -/
def loader : Bytes := [
  52,96,50,87,99,9,94,167,179,95,82,97,1,0,96,32,82,96,32,96,176,96,64,57,
  95,95,96,68,96,28,95,96,30,97,117,48,241,21,96,50,87,96,122,128,96,54,95,57,95,243,
  91,95,95,253] ++ Client.code

variable (n : Nat)

def init := loader ++ write 32 n

theorem length : (init n).length = 208 := by
  rw [init,List.length_append,write_length]
  decide +kernel

def atCall : EVM.Frame := ⟨36,[30000,30,0,28,68,0,0],memory n⟩
def resumed : EVM.Frame := ⟨37,[1],memory n⟩
def ready : EVM.Frame := ⟨49,[0,122],Client.code⟩

private theorem readPush (pos width : Nat) (fits : pos + width ≤ loader.length) :
    EVM.read width ((init n).drop pos) = EVM.read width (loader.drop pos) := by
  rw [init,List.drop_append_of_le_length (by omega)]
  have readFront (xs : Bytes) (ok : width ≤ xs.length) :
      EVM.read width (xs ++ write 32 n) = EVM.read width xs := by
    clear fits
    induction width generalizing xs with
    | zero => rfl
    | succ k ih =>
      cases xs with
      | nil => simp at ok
      | cons _ ys =>
        simp at ok
        simp only [List.cons_append,EVM.read,List.headD_cons,List.tail_cons,ih _ ok]
  exact readFront _ (by rw [List.length_drop];omega)

theorem argument : slice (init n) 176 32 = write 32 n := by
  have len : loader.length = 176 := by decide +kernel
  have drop : (init n).drop 176 = write 32 n := by rw [init,← len,List.drop_left]
  simp [slice,drop,List.take_of_length_le]

private theorem runtime : slice (init n) 54 122 = Client.code := by
  have drop : (init n).drop 54 = Client.code ++ write 32 n := by
    rw [init,List.drop_append_of_le_length (by decide +kernel)]
    rfl
  have len : Client.code.length = 122 := by decide +kernel
  simp [slice,drop,List.take_append_of_le_length (show 122 ≤ Client.code.length by omega),
    List.take_of_length_le (show Client.code.length ≤ 122 by omega),len]

theorem prefixPath : Path (init n) ⟨[],0⟩ {} 74 (atCall n) := by
  refine Path.first (g := 2) (b := ⟨1,[0],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨3,[50,0],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 10) (b := ⟨4,[],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨9,[0x095ea7b3],[]⟩) (by
    change Action.next 3 ⟨9,[EVM.read 4 ((init n).drop 5)],[]⟩ = _
    rw [readPush n 5 4 (by decide +kernel)]
    rfl) (by simp) ?_
  refine Path.first (g := 2) (b := ⟨10,[0,0x095ea7b3],[]⟩) rfl (by simp) ?_
  let a := scratch [0x095ea7b3]
  refine Path.first (g := 6) (b := ⟨11,[],a⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨14,[256],a⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨16,[32,256],a⟩) rfl (by simp) ?_
  let b := scratch [0x095ea7b3,256]
  refine Path.first (g := 6) (b := ⟨17,[],b⟩) (by
    change Action.next (3 + expand a 32 32) ⟨17,[],put a 32 (write 32 256)⟩ = _
    rw [show put a 32 (write 32 256) = b from scratch_write _ 1 _]
    rw [expand]
    simp only [a,Stable.scratch_size,List.length_cons,List.length_nil]
    rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨19,[32],b⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨21,[176,32],b⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨23,[64,176,32],b⟩) rfl (by simp) ?_
  refine Path.first (g := 9) (b := ⟨24,[],memory n⟩) (by
    change Action.next (3+3*words 32+expand b 64 32) ⟨24,[],put b 64 (slice (init n) 176 32)⟩ = _
    rw [argument]
    rw [show put b 64 (write 32 n) = memory n from scratch_write _ 2 _]
    rw [expand]
    simp only [b,Stable.scratch_size,List.length_cons,List.length_nil]
    rfl) (by simp) ?_
  refine Path.first (g := 2) (b := ⟨25,[0],memory n⟩) rfl (by simp) ?_
  refine Path.first (g := 2) (b := ⟨26,[0,0],memory n⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨28,[68,0,0],memory n⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨30,[28,68,0,0],memory n⟩) rfl (by simp) ?_
  refine Path.first (g := 2) (b := ⟨31,[0,28,68,0,0],memory n⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨33,[30,0,28,68,0,0],memory n⟩) rfl (by simp) ?_
  exact Path.first (g := 3) (b := atCall n) rfl (by simp [atCall]) (.refl _)

theorem suffixPath : Path (init n) ⟨[],0⟩ (resumed n) 47 ready := by
  refine Path.first (g := 3) (b := ⟨38,[0],memory n⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨40,[50,0],memory n⟩) rfl (by simp) ?_
  refine Path.first (g := 10) (b := ⟨41,[],memory n⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨43,[122],memory n⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨44,[122,122],memory n⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨46,[54,122,122],memory n⟩) rfl (by simp) ?_
  refine Path.first (g := 2) (b := ⟨47,[0,54,122,122],memory n⟩) rfl (by simp) ?_
  refine Path.first (g := 18) (b := ⟨48,[122],Client.code⟩) (by
    change Action.next (3+3*words 122+expand (memory n) 0 122)
      ⟨48,[122],put (memory n) 0 (slice (init n) 54 122)⟩ = _
    have len : (memory n).length = 96 := by simp [memory]
    rw [runtime,expand,put,show Client.code.isEmpty = false by decide +kernel,
      ite_eq_right (by decide),show Client.code.length = 122 by decide +kernel,
      List.drop_eq_nil_of_le (by omega)]
    simp only [len,show slice (memory n) 0 0 = [] by simp [slice],List.nil_append,List.append_nil]
    rfl) (by simp) ?_
  exact Path.first (g := 2) (b := ready) rfl (by simp [ready]) (.refl _)

theorem finish : step (init n) ⟨[],0⟩ ready = .halt 0 false Client.code := rfl

end FormalEVM.Flash.Allowance
