import FormalEVM.Proof.Inventory.Complement.Core
import FormalEVM.Proof.Inventory.BootLiteral

/- The physical balance is the first stack word. Projecting it can be a
   zero-length path, or a PUSHn followed by SUB with mathematical bounds. -/
namespace FormalEVM.Proof.Inventory.Complement
open EVM IR.Region
open DSL.Inventory (Scheme Entry)

def projectEnd (pc total : Nat) (other : Bool) :=
  if other then Boot.advance pc total + 1 else pc

def projectFee (total : Nat) (other : Bool) :=
  if other then Boot.pushFee total + 3 else 0

def projectCode (c : Bytes) (pc total : Nat) (other : Bool) :=
  if other then Boot.literal c pc total && sees c (Boot.advance pc total) [.op 3] else true

def readCode (c : Bytes) (pc total : Nat) (other : Bool) :=
  sees c pc [.op 0x5f,.op 0x54] && projectCode c (pc+2) total other &&
  sees c (projectEnd (pc+2) total other) [.op 0x5f,.op 0x52,.lit 1 32,.op 0x5f,.op 0xf3]

def moveCode (c : Bytes) (pc dest total : Nat) (other : Bool) :=
  let q := projectEnd (pc+7) total other
  sees c pc [.lit 1 4,.op 0x35,.op 0x5f,.op 0x54,.op 0x81,.op 0x81] &&
  projectCode c (pc+7) total other &&
  sees c q [.op 0x10,.lit 1 dest,.op 0x57] &&
  sees c (q+4) [.op (if other then 1 else 3),.op 0x5f,.op 0x55,.op 0]

def body (d : Scheme) (kept : String) (c : Bytes) (pc fail : Nat) (m : Entry) :=
  match m.op with
  | .read x => readCode c pc d.total (decide (x ≠ kept))
  | .move x _ => moveCode c pc fail d.total (decide (x ≠ kept))

variable {c : Bytes} {i : Input} {pc total v : Nat} {other : Bool} {xs : List Nat}

theorem difference {a b : Nat} (le : b ≤ a) (fits : a < modulus) :
    (a + modulus - b) % modulus = a - b := by
  rw [show a + modulus - b = a - b + modulus by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le a b) fits)]

theorem projectPath (ok : projectCode c pc total other = true)
    (le : v ≤ total) (fits : total < modulus) (lim : xs.length ≤ 1022) :
    Path c i ⟨pc,v::xs,[]⟩ (projectFee total other)
      ⟨projectEnd pc total other, project total other v::xs,[]⟩ := by
  cases other
  · exact .refl _
  simp only [projectCode,ite_true,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨lit,sub,_⟩ := ok
  have pre := Boot.push (i := i) (xs := v::xs) lit (by simp; omega)
  refine pre.trans (extra := 3) ?_
  refine Path.first (g := 3) ?_ (by simp; omega) (.refl _)
  simp only [step,sub,difference le fits]
  rfl

end FormalEVM.Proof.Inventory.Complement
