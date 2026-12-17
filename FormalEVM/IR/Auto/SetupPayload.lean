import FormalEVM.Proof.Inventory.BootLiteral
import FormalEVM.Proof.MemOps
import FormalEVM.DSL.AtomicFactory

/-! A zero-value CALL with one argument, using either a literal selector
    or four bytes already in the constructor image. The chosen offset comes
    from the bytecode and the selector is checked against actual memory. -/
namespace FormalEVM.IR.Auto.SetupPayload
open EVM Proof.Inventory

private def reused (code : Bytes) (pc : Nat) := (code[pc]?.getD 0).toNat == 0x81

def offset (code : Bytes) (pc : Nat) :=
  if reused code pc then read (width (code[pc+1]?.getD 0).toNat) (code.drop (pc+2)) - 4
  else 28

private def start (code : Bytes) (pc sig : Nat) :=
  if reused code pc then pc else Boot.advance pc sig + 2

private def seed (code : Bytes) (pc : Nat) (boot : Bytes) (sig : Nat) :=
  if reused code pc then boot else put boot 0 (write 32 sig)

private def headFee (code : Bytes) (pc : Nat) (boot : Bytes) (sig : Nat) :=
  if reused code pc then 0 else Boot.pushFee sig + (2 + (3 + expand boot 0 32))

private def headOK (code : Bytes) (pc sig : Nat) :=
  reused code pc || (Boot.literal code pc sig &&
    Region.sees code (Boot.advance pc sig) [.op 0x5f, .op 0x52])

private def postStore (q off : Nat) := Boot.advance (q+1) (off+4) + 1

private def storeFee (m : Bytes) (off : Nat) :=
  3 + (Boot.pushFee (off+4) + (3 + expand m (off+4) 32))

private def storeOK (code : Bytes) (q off : Nat) :=
  decide ((code[q]?.getD 0).toNat = 0x81) && Boot.literal code (q+1) (off+4) &&
  decide ((code[Boot.advance (q+1) (off+4)]?.getD 0).toNat = 0x52)

private def gasPC (q off : Nat) := Boot.advance (q+4) off + 2

private def argsFee (off : Nat) := 2 + (2 + (3 + (Boot.pushFee off + 5)))

private def argsOK (code : Bytes) (q off : Nat) :=
  Region.sees code q [.op 0x5f, .op 0x5f, .lit 1 36] &&
  Boot.literal code (q+4) off &&
  Region.sees code (Boot.advance (q+4) off) [.op 0x5f, .op 0x85]

/-- PC of GAS. The following instruction must be CALL. -/
def after (code : Bytes) (pc sig : Nat) :=
  let off := offset code pc
  gasPC (postStore (start code pc sig) off) off

def memory (code : Bytes) (pc : Nat) (boot : Bytes) (sig key : Nat) :=
  put (seed code pc boot sig) (offset code pc + 4) (write 32 key)

def frame (code : Bytes) (pc : Nat) (boot : Bytes) (sig addr key : Nat) : Frame :=
  ⟨after code pc sig, [addr,0,offset code pc,36,0,0,addr,key], memory code pc boot sig key⟩

def fee (code : Bytes) (pc : Nat) (boot : Bytes) (sig : Nat) :=
  headFee code pc boot sig + storeFee (seed code pc boot sig) (offset code pc) +
    argsFee (offset code pc)

def checked (code : Bytes) (pc : Nat) (boot : Bytes) (sig : Nat) :=
  let off := offset code pc
  let q := start code pc sig
  let m := seed code pc boot sig
  headOK code pc sig && storeOK code q off && argsOK code (postStore q off) off &&
  Region.sees code (after code pc sig) [.op 0x5a, .op 0xf1] &&
  decide (sig < 2^32) && decide (off + 4 ≤ m.length) &&
  decide ((m.drop off).take 4 = write 4 sig)

variable {code boot : Bytes} {pc sig q off : Nat}

private theorem headPath (ok : headOK code pc sig = true) (i : Input) (addr key : Nat) :
    Path code i ⟨pc,[addr,key],boot⟩ (headFee code pc boot sig)
      ⟨start code pc sig,[addr,key],seed code pc boot sig⟩ := by
  by_cases r : reused code pc = true
  · simp only [headFee,start,seed,r,↓reduceIte]
    exact .refl _
  simp only [headFee,start,seed,r]
  simp only [headOK,Bool.or_eq_true] at ok
  replace ok := ok.resolve_left r
  simp only [Bool.and_eq_true,Region.sees,decide_eq_true_eq] at ok
  obtain ⟨op,zero,store,_⟩ := ok
  refine (Boot.pushMemory op (by simp)).trans ?_
  refine Path.cons (g := 2) (b := ⟨Boot.advance pc sig+1,[0,sig,addr,key],boot⟩) ?_ (by simp) ?_
  · simp only [step,zero]
  refine Path.cons (g := 3+expand boot 0 32) ?_ ⟨by omega,by simp⟩ (.refl _)
  simp only [step,store]
  rfl

private theorem storePath (ok : storeOK code q off = true) (i : Input) (addr key : Nat) (m : Bytes) :
    Path code i ⟨q,[addr,key],m⟩ (storeFee m off)
      ⟨postStore q off,[addr,key],put m (off+4) (write 32 key)⟩ := by
  simp only [storeOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨dup,op⟩,store⟩ := ok
  refine Path.cons (g := 3) (b := ⟨q+1,[key,addr,key],m⟩) ?_ (by simp) ?_
  · simp only [step,dup]
    rfl
  refine (Boot.pushMemory op (by simp)).trans ?_
  refine Path.cons (g := 3+expand m (off+4) 32) ?_ ⟨by omega,by simp⟩ (.refl _)
  simp only [step,store]
  rfl

private theorem argsPath (ok : argsOK code q off = true) (i : Input) (addr key : Nat) (m : Bytes) :
    Path code i ⟨q,[addr,key],m⟩ (argsFee off)
      ⟨gasPC q off,[addr,0,off,36,0,0,addr,key],m⟩ := by
  simp only [argsOK,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨dest,len,⟨op,arg⟩,_⟩,lit⟩,zero,dup,_⟩ := ok
  refine Path.cons (g := 2) (b := ⟨q+1,[0,addr,key],m⟩) ?_ (by simp) ?_
  · simp only [step,dest]
  refine Path.cons (g := 2) (b := ⟨q+2,[0,0,addr,key],m⟩) ?_ (by simp) ?_
  · simp only [step,len]
  refine Path.cons (Proof.Steps.push1 op arg) (by simp) ?_
  refine (Boot.pushMemory lit (by simp)).trans ?_
  refine Path.first (g := 2) (b := ⟨Boot.advance (q+4) off+1,[0,off,36,0,0,addr,key],m⟩) ?_ (by simp) ?_
  · simp only [step,zero]
  refine Path.cons (g := 3) ?_ (by simp) (.refl _)
  simp only [step,dup]
  rfl

theorem path (ok : checked code pc boot sig = true) (i : Input) (addr key : Nat) :
    Path code i ⟨pc,[addr,key],Storage.extend boot 0 boot.length⟩
      (fee code pc boot sig) (frame code pc boot sig addr key) := by
  simp only [checked,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨head,store⟩,args⟩,_⟩,_⟩,_⟩,_⟩ := ok
  simp [Storage.extend]
  exact ((headPath head i addr key).trans (storePath store i addr key _)).trans
    (argsPath args i addr key _)

theorem gasCall (ok : checked code pc boot sig = true) :
    (code[after code pc sig]?.getD 0).toNat = 0x5a ∧
    (code[after code pc sig + 1]?.getD 0).toNat = 0xf1 := by
  simp only [checked,Bool.and_eq_true,Region.sees,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_,gas,call,_⟩,_⟩,_⟩,_⟩ := ok
  exact ⟨gas,call⟩

private theorem payload {m : Bytes} (enough : off+4 ≤ m.length)
    (found : (m.drop off).take 4 = write 4 sig) (key : Nat) :
    off+36 ≤ (put m (off+4) (write 32 key)).length ∧
    slice (put m (off+4) (write 32 key)) off 36 = write 4 sig ++ write 32 key := by
  rw [put,show (write 32 key).isEmpty = false from rfl,ite_eq_right (by decide),
    sliceTaken (by omega),List.drop_zero]
  have left : (m.take (off+4)).length = off+4 := by simp [Nat.min_eq_left enough]
  constructor
  · simp only [List.length_append,left,write_length]
    omega
  · rw [sliceTaken (by simp only [List.length_append,left,write_length]; omega),
      List.append_assoc,List.drop_append_of_le_length (by omega : off ≤ (m.take (off+4)).length),
      List.drop_take,Nat.add_sub_cancel_left,found,← List.append_assoc,
      List.take_append_of_le_length (by simp),List.take_of_length_le (by simp)]

private theorem verified (ok : checked code pc boot sig = true) (key : Nat) :
    offset code pc + 36 ≤ (memory code pc boot sig key).length ∧
    slice (memory code pc boot sig key) (offset code pc) 36 = write 4 sig ++ write 32 key := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact payload ok.1.2 ok.2 key

theorem fits (ok : checked code pc boot sig = true) (key : Nat) :
    offset code pc + 36 ≤ (memory code pc boot sig key).length := (verified ok key).1

theorem input (ok : checked code pc boot sig = true) (key : Nat) :
    slice (memory code pc boot sig key) (offset code pc) 36 = write 4 sig ++ write 32 key :=
  (verified ok key).2

theorem setupData {cfg : DSL.AtomicFactory.Config}
    (ok : checked code pc boot (DSL.AtomicFactory.selector cfg.setupABI) = true) (key : Nat) :
    slice (memory code pc boot (DSL.AtomicFactory.selector cfg.setupABI) key) (offset code pc) 36 =
      DSL.AtomicFactory.setupData cfg key := input ok key

end FormalEVM.IR.Auto.SetupPayload
