import FormalEVM.IR.WordReturn
import FormalEVM.Proof.MemOps
import FormalEVM.World.LocalCreateStorage

/-! Checked continuation for storing a word and returning it from an already
    allocated buffer. A shared return block has one extra JUMPDEST. -/
namespace FormalEVM.IR.Auto.WriteWord
open EVM

private abbrev marked (code : Bytes) (pc : Nat) := (code[pc+3]?.getD 0).toNat = 0x5b

/-- PC points at DUP1. Both branches fall through to the return block. -/
def checked (code : Bytes) (pc : Nat) : Bool :=
  Region.sees code pc [.op 0x80, .op 0x91, .op 0x55] &&
    (if marked code pc then wordReturn code (pc+4) else wordReturn code (pc+3))

def fee (code : Bytes) (pc : Nat) (e : Storage.Env) (s : Storage.State) (key addr : Nat) :=
  6 + Region.price s e key addr + (if marked code pc then 11 else 10)

/-- The stipend guard is checked after DUP1 and SWAP2. It applies even to
    a warm no-op store or a slot already modified during the transaction. -/
def need (code : Bytes) (pc : Nat) (e : Storage.Env) (s : Storage.State) (key addr : Nat) :=
  max 2307 (fee code pc e s key addr)

variable {code m : Bytes} {pc key addr : Nat} {e : Storage.Env} {s : Storage.State}

private theorem prepare (ok : checked code pc = true) (i : Input) (m : Bytes) (addr key : Nat) :
    Path code i ⟨pc,[addr,key],m⟩ 6 ⟨pc+2,[key,addr,addr],m⟩ ∧
    (code[pc+2]?.getD 0).toNat = 0x55 := by
  simp only [checked,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨dup,swap,store,_⟩,_⟩ := ok
  refine ⟨?_,store⟩
  refine Path.first (g := 3) (b := ⟨pc+1,[addr,addr,key],m⟩) ?_ (by simp) ?_
  · simp only [step,dup]
    rfl
  refine Path.first (g := 3) ?_ (by simp) (.refl _)
  simp only [step,swap]
  rfl

private def Returns (code : Bytes) (i : Input) (pc addr : Nat) (m : Bytes) (gas : Nat) :=
  ∃ a, Path code i ⟨pc,[addr],m⟩ gas a ∧ step code i a = .halt 0 false (write 32 addr)

/-- MSTORE overwrites exactly the first word. Memory after that word is
    arbitrary and does not contribute to the reply. -/
private theorem send (ok : wordReturn code pc = true) (fits : 32 ≤ m.length) (i : Input) (addr : Nat) :
    Returns code i pc addr m 10 := by
  simp only [wordReturn,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨off,store,⟨size,n⟩,zero,ret,_⟩ := ok
  let buf := write 32 addr ++ m.drop 32
  have shape : put m 0 (write 32 addr) = buf := by
    simpa only [List.drop_zero,List.nil_append,Nat.zero_add] using
      putPrefix (x := addr) (left := []) (m := m) (off := 0) rfl (by omega)
  refine ⟨⟨pc+5,[0,32],buf⟩,?_,?_⟩
  · refine Path.first (g := 2) (b := ⟨pc+1,[0,addr],m⟩) ?_ (by simp) ?_
    · simp only [step,off]
    refine Path.first (storePaid store (by omega) shape) (by simp) ?_
    refine Path.first (Proof.Steps.push1 size n) (by simp) ?_
    refine Path.first (g := 2) ?_ (by simp) (.refl _)
    simp only [step,zero]
  · have len : 0+32 ≤ buf.length := by simp [buf]
    have first := List.take_left (l₁ := write 32 addr) (l₂ := m.drop 32)
    rw [write_length] at first
    simp only [step,ret,paidMemory len,sliceTaken len,List.drop_zero]
    exact congrArg (Action.halt 0 false) first

private theorem reply (ok : checked code pc = true) (fits : 32 ≤ m.length) (i : Input) (addr : Nat) :
    Returns code i (pc+3) addr m (if marked code pc then 11 else 10) := by
  replace ok := (Bool.and_eq_true_iff.mp ok).2
  split at ok <;> rename_i mark
  · rw [ite_eq_left mark]
    obtain ⟨a,tail,stop⟩ := send ok fits i addr
    refine ⟨a,Path.cons (g := 1) ?_ (by simp) tail,stop⟩
    unfold marked at mark
    simp only [step,mark]
  · rw [ite_eq_right mark]
    exact send ok fits i addr

theorem path (ok : checked code pc = true) (fits : 32 ≤ m.length) (rw : e.static = false)
    (i : Input) (s : Storage.State) (key addr : Nat) :
    ∃ a, Storage.Path code i e ⟨pc,[addr,key],m⟩ s (fee code pc e s key addr)
      (need code pc e s key addr) a (s.store e key addr) ∧
      step code i a = .halt 0 false (write 32 addr) := by
  obtain ⟨pre,op⟩ := prepare ok i m addr key
  obtain ⟨a,tail,stop⟩ := reply ok fits i addr
  have route := ((Storage.Path.ofPure (e := e) (s := s) pre).trans
    (Region.store op rw (by simp))).trans (Storage.Path.ofPure tail)
  refine ⟨a,?_,stop⟩
  unfold need fee
  have total (price rest : Nat) : max (max 6 (6 + max 2301 price)) (6 + price + rest) =
      max 2307 (6 + price + rest) := by omega
  rwa [total] at route

open World.Execution

def result (code : Bytes) (pc : Nat) (entry : State) (p : Process) (key addr : Nat) : Outcome :=
  let e := context p.journal p.env
  let s := project p.journal p.env.owner
  if p.env.readOnly ∨ p.env.gas < need code pc e s key addr then
    ⟨entry,.exception,0,p.observations⟩
  else
    ⟨patch p.journal p.env.owner (s.store e key addr),.returned (write 32 addr),
      p.env.gas - fee code pc e s key addr,p.observations⟩

/-- Failure restores the opening checkpoint, including when SSTORE has
    already succeeded and the last few bytes run out of gas. -/
theorem drive {entry : State} {p : Process} {fuel : Nat} (ok : checked code pc = true)
    (img : image p = code) (cpu : p.cpu = ⟨pc,[addr,key],m⟩)
    (fits : 32 ≤ m.length) (room : p.env.gas < fuel) :
    LocalCreate.drive entry fuel p = some (result code pc entry p key addr) := by
  cases ro : p.env.readOnly
  · obtain ⟨_,route,stop⟩ := path ok fits
      (show (context p.journal p.env).static = false from ro)
      (World.Pure.input p.env) (project p.journal p.env.owner) key addr
    simpa only [result,ro,Bool.false_eq_true,false_or,Nat.add_zero,
      Nat.max_eq_left route.cost_le_need,↓reduceIte] using LocalCreate.drive_terminal
      route (Storage.step_halt stop) entry p img rfl rfl cpu rfl room
  · obtain ⟨pre,op⟩ := prepare ok (World.Pure.input p.env) m addr key
    simp only [result,ro,true_or,↓reduceIte]
    exact LocalCreate.drive_exception (Storage.Path.ofPure pre)
      (Region.violation op (show (context p.journal p.env).static = true from ro))
      entry p img rfl rfl cpu rfl room

end FormalEVM.IR.Auto.WriteWord
