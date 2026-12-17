import FormalEVM.IR.Auto.CreateBoot
import FormalEVM.IR.Encoding
import FormalEVM.World.LocalCreateStorage

/-! From a saved key to the CREATE instruction. The two immediate widths
    are independent. Every byte of the proposed constructor must be present
    in the installed code, including any trailing zeroes. -/
namespace FormalEVM.IR.Auto.CopyInit
open EVM Proof.Inventory

private def encoding (code : Bytes) (pc : Nat) : Region.Encoding :=
  ⟨false, (code[pc]?.getD 0).toNat == 0x60⟩

private def second (code : Bytes) (pc : Nat) :=
  pc + 1 + (encoding code pc).jump + 1

def source (code : Bytes) (pc : Nat) :=
  let q := second code pc
  read (encoding code q).jump (code.drop (q+1))

/-- PC of CREATE, before its fee and EIP-150 deduction. -/
def after (code : Bytes) (pc : Nat) :=
  let q := second code pc
  q + 1 + (encoding code q).jump + 4

def checked (code : Bytes) (pc : Nat) (boot : Bytes) : Bool :=
  Region.sees code pc [.lit (encoding code pc).jump boot.length, .op 0x80,
    .lit (encoding code (second code pc)).jump (source code pc),
    .op 0x5f, .op 0x39, .op 0x5f, .op 0x5f] &&
    decide ((code[after code pc]?.getD 0) = 0xf0) && !boot.isEmpty &&
    decide ((code.drop (source code pc)).take boot.length = boot)

def fee (boot : Bytes) := 15 + Boot.copyFee boot.length

def frame (code : Bytes) (pc : Nat) (boot : Bytes) (key : Nat) : Frame :=
  ⟨after code pc, [0,0,boot.length,key], boot⟩

variable {code boot rt : Bytes} {pc key : Nat}

private theorem copied {src : Nat} (bytes : (code.drop src).take boot.length = boot) :
    put [] 0 (slice code src boot.length) = boot := by
  simp [slice,bytes,put]

private theorem tail {q src : Nat} {i : Input}
    (bytes : (code.drop src).take boot.length = boot)
    (zero : (code[q]?.getD 0).toNat = 0x5f)
    (copy : (code[q+1]?.getD 0).toNat = 0x39)
    (off : (code[q+2]?.getD 0).toNat = 0x5f)
    (value : (code[q+3]?.getD 0).toNat = 0x5f) :
    Path code i ⟨q,[src,boot.length,boot.length,key],[]⟩ (2 + (Boot.copyFee boot.length + 4))
      ⟨q+4,[0,0,boot.length,key],boot⟩ := by
  refine Path.cons (g := 2) (b := ⟨q+1,[0,src,boot.length,boot.length,key],[]⟩)
    ?_ (by simp) ?_
  · simp only [step,zero]
  refine Path.cons (g := Boot.copyFee boot.length) (b := ⟨q+2,[boot.length,key],boot⟩)
    ?_ ⟨by unfold Boot.copyFee; omega,by simp⟩ ?_
  · simp only [step,copy,copied bytes]
    rfl
  refine Path.first (g := 2) (b := ⟨q+3,[0,boot.length,key],boot⟩) ?_ (by simp) ?_
  · simp only [step,off]
  refine Path.first (g := 2) ?_ (by simp) (.refl _)
  simp only [step,value]

theorem path (ok : checked code pc boot = true) (i : Input) (key : Nat) :
    Path code i ⟨pc,[key],[]⟩ (fee boot) (frame code pc boot key) := by
  simp only [checked,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨op,len⟩,dup,⟨src,arg⟩,zero,copy,off,value,_⟩,_⟩,_⟩,bytes⟩ := ok
  rw [fee,show 15 + Boot.copyFee boot.length =
      3 + (3 + (3 + (2 + (Boot.copyFee boot.length + 4)))) by omega]
  refine Path.cons ((encoding code pc).pushJump op len) (by simp) ?_
  refine Path.cons (g := 3) (b := ⟨second code pc,[boot.length,boot.length,key],[]⟩) ?_
    (by simp) ?_
  · simp only [step,dup]
    rfl
  refine Path.cons ((encoding code (second code pc)).pushJump src arg) (by simp) ?_
  exact tail bytes zero copy off value

open World.Execution

theorem step {p : Process} (ok : checked code pc boot = true)
    (h : Boot.checked CreateBoot.emptyPlan CreateBoot.noSlot boot rt = true)
    (img : image p = code) (cpu : p.cpu = frame code pc boot key) (ready : CreateBoot.Ready p) :
    LocalCreate.step p = CreateBoot.result p 0 [key] boot rt := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at ok
  apply CreateBoot.step h ready
  · rw [img,cpu]
    exact ok.1.1.2
  · rw [cpu]; rfl
  · rw [cpu]; simp [frame,slice]

/-- A storage prefix such as a successful vacancy guard can be composed
    without assuming enough gas for either prefix or copy. -/
theorem run {j : State} {f : World.Frame} {paid : Nat} {t : Storage.State}
    (ok : checked code pc boot = true)
    (pre : Storage.Plain code (World.Pure.input f) (context j f) {} (project j f.owner)
      paid ⟨pc,[key],[]⟩ t)
    (img : j.ledger.code f.codeAt = code) (native : World.Calls.precompile f.codeAt = false)
    {result : Option Outcome}
    (tail : paid + fee boot ≤ f.gas → ∀ n, f.gas - (paid + fee boot) < n →
      LocalCreate.drive j n (applyStorage (start j f) (paid + fee boot)
        (frame code pc boot key) t) = result) :
    LocalCreate.run j f = if f.gas < paid + fee boot then some ⟨j,.exception,0,[]⟩ else result :=
  LocalCreate.run_storage (Storage.join pre (Storage.Path.ofPure (path ok _ key))) img native tail

end FormalEVM.IR.Auto.CopyInit
