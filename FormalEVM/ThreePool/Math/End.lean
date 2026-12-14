import FormalEVM.ThreePool.Math.Return

namespace FormalEVM.ThreePool.Math
open EVM IR.Region

def finish (c : Bytes) (reject pc depth : Nat) (ops : List Op) : Bool :=
  Ops.check c reject pc depth ops && sees c (Ops.stop reject pc ops) [.op 0x90,.op 0x56]

def finishGas (reject : Nat) (ops : List Op) (xs : List Nat) (out : Option Nat) : Nat :=
  Ops.gas reject ops xs + if out.isSome then 11 else 0

def fork (c : Bytes) (pc yes : Nat) : Bool :=
  decide (yes ∈ jumpdests c) && sees c pc [.lit (size yes) yes,.op 0x57]

def skip (pc yes : Nat) := pc+1+size yes+1

def label (c : Bytes) (pc : Nat) : Bool := decide (pc ∈ jumpdests c) && sees c pc [.op 0x5b]

variable {c : Bytes} {i : Input} {m : Bytes} {tail xs : List Nat}
  {reject ret pc yes : Nat} {ops : List Op} {result : Option Nat}

theorem ended (ok : finish c reject pc xs.length ops = true)
    (valid : reject ∈ jumpdests c) (target : ret ∈ jumpdests c)
    (room : tail.length + 25 ≤ 1024) (w : Words xs)
    (eq : Ops.run ops xs = (do let v ← result;return [v])) :
    Returned c i m tail reject ret pc xs (finishGas reject ops xs result) result := by
  simp only [finish,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨body,a,b,_⟩ := ok
  have run := Ops.path (i:=i) (m:=m) (tail:=ret::tail) valid (by simp; omega) w body
  rw [eq] at run
  cases result with
  | none => exact run
  | some v =>
    obtain ⟨word,path⟩ := run
    refine ⟨(words_cons.mp word).1,path.trans ?_⟩
    change Path _ _ _ 11 _
    refine Path.first (g:=3) ?_ (by simp; omega) (jump (by simp; omega) b target)
    simp only [step,a];rfl

theorem forked {cond : Nat} (ok : fork c pc yes = true) (room : xs.length + 2 ≤ 1024) :
    Path c i ⟨pc,cond::xs,m⟩ (pushFee yes+10)
      ⟨if cond = 0 then skip pc yes else yes,xs,m⟩ := by
  simp only [fork,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact test room ok.2.1.1 ok.2.1.2 ok.2.2.1 ok.1

theorem label.valid (ok : label c pc = true) : pc ∈ jumpdests c := by
  exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).1

theorem label.path (ok : label c pc = true) (room : xs.length ≤ 1024) :
    Path c i ⟨pc,xs,m⟩ 1 ⟨pc+1,xs,m⟩ := by
  simp only [label,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact destination ok.2.1 room

end FormalEVM.ThreePool.Math
