import FormalEVM.Proof.Cell.Load
import FormalEVM.Proof.Cell.Store

namespace FormalEVM.Proof.Cell
open EVM
set_option maxHeartbeats 1000000

structure Prices where
  viewCost : Nat
  updateCost : Nat
  miss : Nat → Input → Nat
  short : Nat

def standard : Prices := ⟨83,86,fun _ _ => 73,65⟩

/-- Exact charges in the frame. Loading slot zero warms it before SSTORE.
    An undefined value or a value outside the ABI range rejects before SSTORE. -/
def updateResult (price : Nat) (s : Storage.State) (e : Storage.Env) (fee gas : Nat)
    (value : Option Nat) : Storage.Outcome :=
  let cost := price + load s + fee
  match value with
  | none => refused s cost gas
  | some n => writeResult s e cost n gas

def evaluate (expr : DSL.Expr) (s : Storage.State) (i : Input) :=
  expr.output .uint {args := [s.current 0,read 32 (i.data.drop 4)]}

/-- Total over calldata and gas. No machine layout occurs in the classifier. -/
def receipt (prices : Prices) (r w : Nat) (expr : DSL.Expr) (fee : Nat) (i : Input) (e : Storage.Env)
    (gas : Nat) (s : Storage.State) : Storage.Outcome :=
  if read 4 i.data = w then
    if i.value = 0 ∧ 36 ≤ i.data.length then updateResult prices.updateCost s e fee gas (evaluate expr s i)
    else refused s prices.short gas
  else if i.value = 0 ∧ 4 ≤ i.data.length ∧ read 4 i.data = r then viewed prices.viewCost s gas
  else refused s (prices.miss r i) gas

variable {r w fee peak : Nat} {b : Bytes} {i : Input} {m : DSL.Method}

theorem updated (p : Path (runtime r w b) i {} 60 ⟨53,[sig i],[]⟩)
    (dest : 39 ∈ jumpdests (runtime r w b)) (inline : Inline m b fee peak) (room : peak < 1024)
    (s : Storage.State) (word : s.current 0 < modulus) (e : Storage.Env) (gas : Nat) :
    Storage.run (runtime r w b) i e gas s = updateResult 86 s e fee gas (evaluate m.result s i) := by
  have head := Storage.join (Storage.Path.ofPure (p.trans (beforeWrite r w b i))) (loadUpdate r w b i e s)
  obtain ⟨bad,n,h,path⟩ := inline.execute (s.current 0) (x i) word (xWord i)
    (front r w) finish [] i [sig i] (by simp; omega)
  let pre := front r w ++ b
  have image : runtime r w b = pre ++ finish := (List.append_assoc _ _ _).symm
  have body : Storage.Plain (runtime r w b) i e {} s (68 + load s + fee)
      ⟨pre.length,[bad,n,sig i],[]⟩ (s.touch 0) := by
    rw [show pre.length = (front r w).length + b.length from List.length_append]
    exact Storage.join head (Storage.Path.ofPure path)
  have value : evaluate m.result s i = if bad = 0 then some n else none := h
  rw [value]
  split
  next ok =>
    subst bad
    rw [image] at body ⊢
    have endPath := Storage.join body (Storage.Path.ofPure (writePath pre i n (sig i)))
    rw [show 68 + load s + fee + 18 = 86 + load s + fee by omega] at endPath
    exact stored endPath gas
  next no =>
    have branch := badPath pre i bad n (sig i) no (image ▸ dest)
    rw [← image] at branch
    have denied := abort (Storage.join body (Storage.Path.ofPure branch)) (by simp) gas
    rw [show 68 + load s + fee + 13 + 5 = 86 + load s + fee by omega] at denied
    exact denied

theorem run (fr : r < 2^32) (fw : w < 2^32)
    (reject : 39 ∈ jumpdests (runtime r w b)) (setter : 43 ∈ jumpdests (runtime r w b))
    (inline : Inline m b fee peak) (room : peak < 1024)
    (i : Input) (e : Storage.Env) (gas : Nat) (s : Storage.State)
    (word : read 4 i.data = w → i.value = 0 ∧ 36 ≤ i.data.length → s.current 0 < modulus) :
    Storage.run (runtime r w b) i e gas s = receipt standard r w m.result fee i e gas s := by
  have first := route i fw setter
  unfold receipt
  by_cases write : sig i = w
  · rw [ite_eq_left write] at first
    rw [ite_eq_left (show read 4 i.data = w from write)]
    have path := first.trans (writeGate i reject)
    have gate : writeFault i = 0 ↔ i.value = 0 ∧ 36 ≤ i.data.length := by
      simp [writeFault,Nat.or_eq_zero_iff,flag_zero]
    split
    next ok =>
      rw [ite_eq_left (gate.mpr ok)] at path
      exact updated path reject inline room s (word write ok) e gas
    next no =>
      rw [ite_eq_right (mt gate.mp no)] at path
      exact abort (Storage.Path.ofPure path) (by simp) gas
  · rw [ite_eq_right write] at first
    rw [ite_eq_right (show ¬ read 4 i.data = w from write)]
    have path := first.trans (readGate i fr reject)
    have gate : readFault r i = 0 ↔ i.value = 0 ∧ 4 ≤ i.data.length ∧ read 4 i.data = r := by
      simp only [readFault,Nat.or_eq_zero_iff,flag_zero,xor_zero,sig,Nat.not_lt]
      exact and_congr_right fun _ => and_congr_right fun _ => eq_comm
    split
    next ok =>
      rw [ite_eq_left (gate.mpr ok)] at path
      exact readResult path s e gas
    next no =>
      rw [ite_eq_right (mt gate.mp no)] at path
      exact abort (Storage.Path.ofPure path) (by simp) gas

end FormalEVM.Proof.Cell
