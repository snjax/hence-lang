import FormalEVM.ThreePool.Math.End

namespace FormalEVM.ThreePool.Math
open EVM IR.Region

/-- Checked setup followed by a call to a shared block. The return address
    is an ordinary word in the setup's output. -/
def site (c : Bytes) (pc reject depth dest : Nat) (ops : List Op) : Bool :=
  label c pc && Ops.check c reject (pc+1) depth ops &&
  sees c (Ops.stop reject (pc+1) ops) [.lit (size dest) dest,.op 0x56] &&
  decide (dest ∈ jumpdests c)

def siteGas {α : Type} (reject dest : Nat) (ops : List Op) (xs : List Nat)
    (out : Option α) (k : α → Nat) :=
  1 + (Ops.gas reject ops xs + (out.map fun a => (pushFee dest+8) + k a).getD 0)

def resumeGas (paid : Nat) (result : Option Nat) (k : Nat → Nat) :=
  paid + (result.map k).getD 0

variable {c : Bytes} {i : Input} {m : Bytes} {tail xs ctx args : List Nat}
  {reject ret pc dest paid back : Nat} {ops : List Op} {result : Option Nat}

theorem site.run {α : Type} {out : Option α} {stack : α → List Nat}
    {cost : α → Nat} {next : α → Option Nat}
    (ok : site c pc reject xs.length dest ops = true) (valid : reject ∈ jumpdests c)
    (room : tail.length + 25 ≤ 1024) (words : Words xs) (width : xs.length ≤ 18)
    (eq : Ops.run ops xs = (do let a ← out; return stack a))
    (k : ∀ a, out = some a → Words (stack a) → (stack a).length ≤ 18 ∧
       Returned c i m tail reject ret dest (stack a) (cost a) (next a)) :
    Returned c i m tail reject ret pc xs (siteGas reject dest ops xs out cost) (out >>= next) := by
  simp only [site,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨start,body⟩,branch⟩,target⟩ := ok
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at branch
  obtain ⟨⟨a,b⟩,jmp,_⟩ := branch
  have run := Ops.path (i:=i) (m:=m) (tail:=ret::tail) valid (by simp;omega) words body
  rw [eq] at run
  rw [siteGas]
  refine Returned.before (dest:=pc+1) (ys:=xs) (paid:=1) ?_ (label.path start (by simp;omega))
  refine Runs.after (stack:=stack) run ?_
  intro v present w
  obtain ⟨len,h⟩ := k v present w
  refine h.before ?_
  exact Path.cons (push a b) (by simp [pushFee];split <;> omega) (jump (by simp;omega) jmp target)

theorem Returned.resume {cost : Nat → Nat} {next : Nat → Option Nat}
    (h : Returned c i m (ctx++ret::tail) reject back pc args paid result)
    (k : ∀ v, result = some v → v < modulus →
        Returned c i m tail reject ret back (v::ctx) (cost v) (next v)) :
    Returned c i m tail reject ret pc (args++back::ctx)
      (resumeGas paid result cost) (result >>= next) := by
  cases result with
  | none =>
    obtain ⟨ys,len,path⟩ := h
    refine ⟨ys,len,?_⟩
    simpa only [List.append_assoc,List.cons_append,resumeGas,Option.map_none,Option.getD_none,
      Nat.add_zero] using path
  | some v =>
    refine (k v rfl h.1).before ?_
    simp only [List.append_assoc,List.cons_append]
    exact h.2
end FormalEVM.ThreePool.Math
