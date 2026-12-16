import FormalEVM.IR.Auto.Batch.Load

namespace FormalEVM.IR.Auto.Batch
open EVM Region Proof.Inventory.Boot

inductive Source where
  | arg (index : Nat)
  | caller
  | lit (value : Nat)

def Source.value (sender : Nat) (args : List Nat) : Source → Nat
  | .arg ix => args[ix]?.getD 0
  | .caller => sender
  | .lit v => v

def Source.endPC (pc : Nat) : Source → Nat
  | .arg _ => pc + 4
  | .caller => pc + 1
  | .lit v => advance pc v

def Source.fee : Source → Nat
  | .arg _ => 6
  | .caller => 2
  | .lit v => pushFee v

def checkedLiteral (c : Bytes) (pc x : Nat) : Bool :=
  decide (size x ≤ 32) && site c pc [.lit (size x) x]

theorem checkedLiteral.append {c pc x} (h : checkedLiteral c pc x = true) (suffix : Bytes) :
    literal (c ++ suffix) pc x = true := by
  obtain ⟨len,ok⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨len,site.append ok suffix⟩

def Source.checked (c : Bytes) (pc offset arity : Nat) : Source → Bool
  | .arg ix => decide (ix < arity) && site c pc (fetch (offset + 32*ix))
  | .caller => site c pc [.op 0x33]
  | .lit v => checkedLiteral c pc v

variable {c rt data : Bytes} {pc n sender addr : Nat} {s : Storage.State} {i : Input}

theorem Source.pushOn (stack : List Nat) (depth : stack.length < 1024)
    {src : Source} (ok : src.checked c pc rt.length n = true)
    (full : data.length = 32*n) (suffix : Bytes := data) :
    Storage.Plain (c ++ suffix) i {caller := sender, self := addr}
      ⟨pc,stack,rt ++ data⟩ s src.fee
      ⟨src.endPC pc,src.value sender (decode n data)::stack,rt ++ data⟩ s := by
  cases src with
  | arg ix =>
    simp only [Source.checked, Bool.and_eq_true,decide_eq_true_eq] at ok
    have fit : rt.length + 32*ix + 32 ≤ (rt ++ data).length := by
      rw [List.length_append,full]; omega
    have arg := fetchOn (i := i) stack depth (site.append ok.2 suffix) fit
    rw [← List.drop_drop,List.drop_left,←decodeAt data ok.1] at arg
    exact Storage.Path.ofPure arg
  | caller =>
    have op := site.append ok suffix
    simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at op
    apply Storage.one
    · simp only [Storage.step, EVM.step,op.1]
      rfl
    · change 0 < 2 ∧ stack.length+1 ≤ 1024; omega
  | lit v =>
    exact Storage.Path.ofPure (pushMemory (checkedLiteral.append ok suffix) depth)

theorem Source.push {src : Source} (ok : src.checked c pc rt.length n = true)
    (full : data.length = 32*n) (suffix : Bytes := data) :
    Storage.Plain (c ++ suffix) i {caller := sender, self := addr}
      ⟨pc,[],rt ++ data⟩ s src.fee
      ⟨src.endPC pc,[src.value sender (decode n data)],rt ++ data⟩ s :=
  Source.pushOn [] (by decide) ok full suffix

end FormalEVM.IR.Auto.Batch
