import FormalEVM.IR.Ledger.Adapter
import FormalEVM.Token.Address

namespace FormalEVM.IR.Ledger.Operands
open EVM Region
open Token (arg)
set_option maxHeartbeats 500000
set_option maxRecDepth 8000

def size (pair : Bool) := if pair then 14 else 10
def cost (pair : Bool) := if pair then 36 else 27

/-- This tag selects just the ABI dirty-bit checks. No approval is accessed. -/
def tag (pair : Bool) : Token.Method := if pair then .allowance else .balanceOf

def head (c : Bytes) (pc : Nat) (pair : Bool) :=
  if pair then sees c pc [.op 0x50,.lit 1 4,.op 0x35,.lit 1 36,.op 0x35,.op 0x17]
  else sees c pc [.op 0x50,.lit 1 4,.op 0x35]

def check (c : Bytes) (pc : Nat) (pair : Bool) :=
  head c pc pair && sees c (pc+(size pair-6)) [.lit 1 160,.op 0x1c,.lit 1 9,.op 0x57]

variable {c : Bytes} {i : Input} {pc : Nat} {pair : Bool}

def raw (pair : Bool) (i : Input) :=
  if pair then arg i 36 ||| arg i 4 else arg i 4

private theorem readArg {x : Nat} {xs : List Nat} (h : (c[pc]?.getD 0).toNat = 0x35) :
    step c i ⟨pc,x::xs,[]⟩ = .next 3 ⟨pc+1,arg i x::xs,[]⟩ := by
  simp only [step,h,arg]

private theorem merge {x y : Nat} (h : (c[pc]?.getD 0).toNat = 0x17) :
    step c i ⟨pc,[x,y],[]⟩ = .next 3 ⟨pc+1,[x ||| y],[]⟩ := by
  simp only [step,h]

private theorem dirt {x : Nat} (h : (c[pc]?.getD 0).toNat = 0x1c) :
    step c i ⟨pc,[160,x],[]⟩ = .next 3 ⟨pc+1,[x >>> 160],[]⟩ := by
  simp only [step,h]

private theorem shift (pair : Bool) (i : Input) :
    raw pair i >>> 160 = Token.dirty (tag pair) i := by
  cases pair <;> simp [tag,raw,Token.dirty]

private theorem keys (h : head c pc pair = true) {x : Nat} :
    Path c i ⟨pc,[x],[]⟩ (cost pair-19) ⟨pc+(size pair-6),[raw pair i],[]⟩ := by
  cases pair <;> simp only [head,sees,Bool.and_eq_true,decide_eq_true_eq,Bool.false_eq_true,
    ite_true,ite_false] at h
  · obtain ⟨a,⟨b,v⟩,d,_⟩ := h
    simp [raw]
    have pre : sees c pc [.op 0x50] = true := by simp [sees,a]
    apply (discard pre).trans (extra := 6)
    refine Path.first (Proof.Steps.push1 b v) (by simp) ?_
    exact Path.first (readArg d) (by simp) (.refl _)
  · obtain ⟨a,⟨b,v⟩,d,⟨f,w⟩,k,j,_⟩ := h
    simp [raw]
    have pre : sees c pc [.op 0x50] = true := by simp [sees,a]
    apply (discard pre).trans (extra := 15)
    refine Path.first (Proof.Steps.push1 b v) (by simp) ?_
    refine Path.first (readArg d) (by simp) ?_
    refine Path.first (Proof.Steps.push1 f w) (by simp) ?_
    refine Path.first (readArg k) (by simp) ?_
    refine Path.first (merge (x := arg i 36) (y := arg i 4) j) (by simp) (.refl _)

theorem prepare (h : check c pc pair = true) (reject : 9 ∈ jumpdests c) {x : Nat} :
    Path c i ⟨pc,[x],[]⟩ (cost pair)
      ⟨if Token.dirty (tag pair) i = 0 then pc+size pair else 9,[],[]⟩ := by
  obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp h
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at last
  obtain ⟨⟨a,v⟩,b,⟨d,w⟩,j,_⟩ := last
  have head := keys (x := x) (i := i) first
  have tail : Path c i ⟨pc+(size pair-6),[raw pair i],[]⟩ 19
      ⟨if Token.dirty (tag pair) i = 0 then pc+size pair else 9,[],[]⟩ := by
    refine Path.first (Proof.Steps.push1 a v) (by simp) ?_
    have step2 := dirt (x := raw pair i) (i := i) b
    rw [shift] at step2
    refine Path.first step2 (by simp) ?_
    refine Path.first (Proof.Steps.push1 d w) (by simp) ?_
    refine Path.first (Proof.Steps.conditional j reject) (by simp) ?_
    rw [show pc+(size pair-6)+1+1+1+1+1+1 = pc+size pair by cases pair <;> rfl]
    exact .refl _
  rw [← show cost pair-19+19 = cost pair by cases pair <;> rfl]
  exact head.trans tail

end FormalEVM.IR.Ledger.Operands
