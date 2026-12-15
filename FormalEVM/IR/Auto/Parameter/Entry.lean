import FormalEVM.IR.Region.Suffix
import FormalEVM.IR.Auto.Genesis.Install
import FormalEVM.Proof.Inventory.BootReturn
import FormalEVM.Proof.Arithmetic

namespace FormalEVM.IR.Auto.Parameter
open EVM Region

/-- Narrow arguments use a SHR check before the first store. -/
def guardBytes (bits : Nat) := if bits = 256 then 0 else 7
def denial (bits : Nat) := 27 + guardBytes bits
def offset (bits : Nat) := denial bits + 4

def head (n bad : Nat) : List Insn :=
  [.lit 2 n,.op 0x38,.op 0x18,.op 0x34,.op 0x17,.lit 1 bad,.op 0x57]

def loader (n off : Nat) : List Insn :=
  [.lit 2 (n+32),.lit 1 off,.op 0x5f,.op 0x39,.lit 2 n,.op 0x80,.op 0x51]

def guard (bits : Nat) : List Insn :=
  if bits = 256 then [] else [.op 0x80,.lit 1 bits,.op 0x1c,.lit 1 (denial bits),.op 0x57]

def install (key : Nat) : List Insn := [.lit 1 key,.op 0x55,.op 0x5f,.op 0xf3]

/-- Every instruction is checked on the fixed deployment image. The
    constructor argument can be any byte sequence, including malformed data. -/
def checked (c rt : Bytes) (key bits : Nat) : Bool :=
  decide (bits = 160 ∨ bits = 256) && Deployment.validCode rt &&
  decide (2301 ≤ Deployment.deposit rt) &&
  decide (c.length = offset bits + rt.length) && decide (c.drop (offset bits) = rt) &&
  sees c 0 (head (c.length + 32) (denial bits)) &&
  sees c 10 (loader rt.length (offset bits)) &&
  sees c 22 (guard bits) &&
  sees c (22 + guardBytes bits) (install key) &&
  reject c (denial bits)

variable {c rt : Bytes} {i : Input} {m : Bytes} {stack : List Nat} {pc x key bits : Nat}

structure Located (c rt data : Bytes) (key bits : Nat) : Prop where
  width : bits = 160 ∨ bits = 256
  valid : Deployment.validCode rt = true
  deposit : 2301 ≤ Deployment.deposit rt
  bytes : (c ++ data).drop (offset bits) = rt ++ data
  branch : sees (c ++ data) 0 (head (c.length + 32) (denial bits)) = true
  load : sees (c ++ data) 10 (loader rt.length (offset bits)) = true
  check : sees (c ++ data) 22 (guard bits) = true
  store : sees (c ++ data) (22 + guardBytes bits) (install key) = true
  deny : reject (c ++ data) (denial bits) = true

theorem locate (ok : checked c rt key bits = true) (data : Bytes) : Located c rt data key bits := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨w,v⟩,dep⟩,size⟩,drop⟩,h⟩,l⟩,g⟩,s⟩,r⟩ := ok
  refine ⟨w,v,dep,?_,seesAppend data ?_ h,seesAppend data ?_ l,seesAppend data ?_ g,
    seesAppend data ?_ s,rejectAppend data ?_ r⟩
  · rw [List.drop_append_of_le_length (by omega),drop]
  all_goals
    rcases w with rfl|rfl <;>
      simp [span,head,loader,guard,install,offset,denial,guardBytes] at size ⊢ <;> omega

theorem push2 (op : (c[pc]?.getD 0).toNat = 0x61) (arg : EVM.read 2 (c.drop (pc+1)) = x) :
    step c i ⟨pc,stack,m⟩ = .next 3 ⟨pc+3,x::stack,m⟩ := by
  simp only [step,op]
  rw [← arg]
  rfl

theorem entry {n bad : Nat} (ok : sees c 0 (head n bad) = true)
    (target : bad ∈ jumpdests c) (v : Nat) :
    Path c ⟨[],v⟩ {} 26 ⟨if v = 0 ∧ c.length = n then 10 else bad,[],[]⟩ := by
  simp only [head,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,b⟩,sz,diff,pay,combo,⟨d,j⟩,cond,_⟩ := ok
  refine Path.first (g := 3) (b := ⟨3,[n],[]⟩) (push2 a b) (by simp) ?_
  refine Path.first (g := 2) (b := ⟨4,[c.length,n],[]⟩) ?_ (by simp) ?_
  · simp only [step,sz]
  refine Path.first (g := 3) (b := ⟨5,[c.length ^^^ n],[]⟩) ?_ (by simp) ?_
  · simp only [step,diff]
  refine Path.first (g := 2) (b := ⟨6,[v,c.length ^^^ n],[]⟩) ?_ (by simp) ?_
  · simp only [step,pay]
  refine Path.first (g := 3) (b := ⟨7,[v ||| (c.length ^^^ n)],[]⟩) ?_ (by simp) ?_
  · simp only [step,combo]
  refine Path.first (g := 3) (b := ⟨9,[bad,v ||| (c.length ^^^ n)],[]⟩)
    (Proof.Steps.push1 d j) (by simp) ?_
  refine Path.first (g := 10) ?_ (by simp) (.refl _)
  simpa only [Nat.or_eq_zero_iff,Proof.xor_zero] using
    (Proof.Steps.conditional (i := ⟨[],v⟩) (s := []) (mem := [])
      (x := v ||| (c.length ^^^ n)) cond target)

end FormalEVM.IR.Auto.Parameter
