import FormalEVM.Proof.Binary
import FormalEVM.EVM.Path
import FormalEVM.World.CallProof

namespace FormalEVM.Proof
open EVM

/-- The caller supplies two words on top of its own stack. A nonzero
    flag means the result must be discarded. No scratch slots escape. -/
structure Inline (m : DSL.Method) (fragment : Bytes) (gas peak : Nat) : Prop where
  fits : 2 ≤ peak ∧ peak ≤ 1024
  execute : ∀ (a b : Nat), a < modulus → b < modulus →
    ∀ (prefixCode suffix mem : Bytes) (i : Input) (stack : List Nat), stack.length + peak ≤ 1024 →
      ∃ bad result, Correct m.result a b bad result ∧
        Path (prefixCode ++ (fragment ++ suffix)) i
          ⟨prefixCode.length,a::b::stack,mem⟩ gas
          ⟨prefixCode.length + fragment.length,bad::result::stack,mem⟩

namespace Inline

def args (a b : Nat) : Input := ⟨[0,0,0,0] ++ write 32 a ++ write 32 b,0⟩

private theorem read_prefix (n x : Nat) (rest : Bytes) :
    read n (write n x ++ rest) = read n (write n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [write,List.cons_append,EVM.read,List.headD_cons,List.tail_cons,ih]

theorem first {a b : Nat} (wa : a < modulus) : x (args a b) = a := by
  change read 32 (write 32 a ++ write 32 b) = a
  rw [read_prefix,read_write,Nat.mod_eq_of_lt (show a < 256^32 from wa)]

theorem second {a b : Nat} (wb : b < modulus) : y (args a b) = b := by
  unfold y args
  simp only [List.append_assoc]
  change read 32 ((write 32 a ++ write 32 b).drop 32) = b
  have eq := List.drop_append_length (l₁ := write 32 a) (l₂ := write 32 b)
  rw [write_length] at eq
  rw [eq, read_write, Nat.mod_eq_of_lt (show b < 256^32 from wb)]

theorem start (p q : Bytes) : (p ++ q)[p.length]? = q[0]? := by
  simp [List.getElem?_append_right]

theorem fetch (p q : Bytes) (k : Nat) : (p ++ q)[p.length+k]? = q[k]? := by
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem shift (p q : Bytes) (k : Nat) :
    (p ++ q).drop (p.length+k+1) = q.drop (k+1) := by
  rw [Nat.add_assoc, List.drop_length_add_append]

end Inline

open World World.Calls in
theorem Binary.linked {c name sig init rt boot good bad method}
    (cert : Binary c name sig init rt boot good bad method)
    {S O} {p : Running S O} {t : Ticket S O}
    (start : beginCall p = .entered t) (ordinary : precompile t.child.codeAt = false)
    (installed : t.entry.ledger.code t.child.codeAt = rt) :
    execute pureBody p = some (.next (finishCall t
      (Pure.expected (quote sig method good bad (Pure.input t.child)) t.entry t.child.gas))) :=
  run_certified start ordinary installed cert.call

end FormalEVM.Proof
