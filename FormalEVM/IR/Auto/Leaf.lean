import FormalEVM.IR.Auto.Transactions
import FormalEVM.IR.Scan

/- A decoded call with no statements cannot change the DSL state. Check
   one short region of the supplied image and reuse the general proof,
   independently of the selector, input arity and contract invariant. -/
namespace FormalEVM.IR.Auto.Leaf
open EVM DSL Proof.Inventory.Boot

variable {c : Bytes} {m : DSL.Method} {i : Input} {s t : Storage.State}
  {e : Storage.Env} {d : DSL.Contract} {l : Layout} {cap pc n : Nat} {xs : List Nat}

theorem readOnly (good : Good d l s) (accepted : StaticABI.Decodes m i)
    (settled : Settles c i e s m (.success n) t d.errors)
    (noChanges : m.body = [])
    (out : m.outputValue (context l s e m i) = some n)
    (same : state l s = state l t)
    (current : t.current = s.current) :
    ∃ t' r, Refines d l c m i e s t' r := by
  have output : m.outputValue {(context l s e m i) with responses := []} = some n := out
  have ok : m.toSignature.accepts (context l s e m i).args = true := accepted.2.2
  have result : m.execute (context l s e m i) [] = some {result := .success n} := by
    simp [Method.execute,ok,noChanges,bind,Option.bind,pure, DSL.Frame.close,underfunded, output]
  refine ⟨t,_,complete good settled (fun _ _ => by rw [current]) ?_ ?_⟩
  · simpa only [Storage.State.Valid,current] using good.1
  · unfold Meets
    rw [result, ← same]
    exact ⟨rfl,⟨rfl,by simp⟩, (fun _ => ⟨Nat.zero_le _,rfl⟩), good.2⟩

theorem direct (k : Nat) (field : String) (valid : s.Valid) (bound : k < modulus)
    (result : m.result = .scalar field) (ty : m.output = .uint)
    (slot : l.lookup field = some (.direct k)) :
    m.outputValue (context l s e m i) = some (s.current k) := by
  have fits : s.current k < 2^256 := valid k bound
  simp [Method.outputValue, result, ty, Expr.output, Expr.eval, context, state,
    slot, Ty.fits, fits, bind, Option.bind]

/-- Check relative offsets so each reduction traverses the image prefix only once. -/
def gate (c : Bytes) (m : Bucket.Method) (n bad : Nat) :=
  gateOK (c.drop m.pc) ⟨m.tag,0⟩ n bad

theorem checkGate {m : Bucket.Method} {bad : Nat} (h : gate c m n bad = true) :
    gateOK c m n bad = true := by
  simpa only [gate, gateOK, Region.gate, Bucket.gate, ← Region.scan_drop, List.drop_drop,
    List.getElem?_drop, Nat.add_zero, Nat.zero_add] using h

def constant (c : Bytes) (pc n : Nat) :=
  let tail := c.drop pc
  literal tail 0 n && sizedReturn tail (advance 0 n)

theorem value (n : Nat) (start : Reached c i e s cap ⟨pc,xs,[]⟩ s)
    (h : constant c pc n = true) (lim : xs.length ≤ 1022) :
    Finished c i e s (cap+pushFee n+12) false (write 32 n) s := by
  have checked : (literal c pc n && sizedReturn c (advance pc n)) = true := by
    simpa only [constant, literal, sizedReturn, advance, ← Region.scan_drop, List.drop_drop,
      Nat.add_zero, Nat.zero_add, Nat.add_assoc] using h
  obtain ⟨op,ret⟩ := Bool.and_eq_true_iff.mp checked
  exact answerSized (start.fixed (Storage.Path.ofPure (push op (by omega)))) ret lim

def load (c : Bytes) (pc k : Nat) :=
  let tail := c.drop pc
  literal tail 0 k && decide ((tail[advance 0 k]?.getD 0).toNat = 0x54) && sizedReturn tail (advance 0 k+1)

theorem slot (k : Nat) (start : Reached c i e s cap ⟨pc,xs,[]⟩ s)
    (h : load c pc k = true) (lim : xs.length ≤ 1022) :
    Finished c i e s (cap+pushFee k+2100+12) false (write 32 (s.current k)) (s.touch k) := by
  have checked : (literal c pc k && decide ((c[advance pc k]?.getD 0).toNat = 0x54) &&
      sizedReturn c (advance pc k+1)) = true := by
    simpa only [load, literal, sizedReturn, advance, ← Region.scan_drop, List.drop_drop,
      List.getElem?_drop, Nat.add_zero, Nat.zero_add, Nat.add_assoc] using h
  obtain ⟨pre,ret⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨op,ld⟩ := Bool.and_eq_true_iff.mp pre
  exact answerSized ((start.fixed (Storage.Path.ofPure (push op (by omega)))).load
    (of_decide_eq_true ld) (by omega)) ret lim

end FormalEVM.IR.Auto.Leaf
