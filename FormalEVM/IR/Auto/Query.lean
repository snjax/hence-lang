import FormalEVM.IR.Auto.QueryPath
import FormalEVM.IR.Auto.Arithmetic

/-! World view replay with certified pure subroutines. The trace deliberately
has no STORE or LOG instruction and cannot invoke an external contract. -/
namespace FormalEVM.IR.Auto.FrameProof.Query
open EVM World.Execution
set_option maxHeartbeats 1600000

inductive Trace where
  | next (op : WP.Op) (tail : Trace)
  | go (dest : Nat) (tail : Trace)
  | branch (dest : Nat) (no yes : Trace)
  | dup (depth : Nat) (tail : Trace)
  | swap (depth : Nat) (tail : Trace)
  | shr (tail : Trace)
  | clock (tail : Trace)
  | calc (op : Checked.Bin) (reject : Nat) (tail : Trace)
  | invoke (kernel : Kernel) (ret : Nat) (tail : Trace)
  | word | revert
  deriving Repr

def Trace.check (c : Bytes) (labels : List Nat) : Trace → Nat → Bool
  | .next op tail, pc => Region.sees c pc [op.insn] && tail.check c labels (pc+op.bytes)
  | .go d tail, pc => Region.sees c pc [.op 86] && decide (d ∈ labels) && tail.check c labels d
  | .branch d no yes, pc => Region.sees c pc [.op 87] && decide (d ∈ labels) &&
      no.check c labels (pc+1) && yes.check c labels d
  | .dup n tail, pc => Region.sees c pc [.op (n-1+128)] && decide (1 ≤ n ∧ n ≤ 16) &&
      tail.check c labels (pc+1)
  | .swap n tail, pc => Region.sees c pc [.op (n+143)] && decide (1 ≤ n ∧ n ≤ 16) &&
      tail.check c labels (pc+1)
  | .shr tail, pc => Region.sees c pc [.op 28] && tail.check c labels (pc+1)
  | .clock tail, pc => Region.sees c pc [.op 66] && tail.check c labels (pc+1)
  | .calc op reject tail, pc => Arithmetic.check c labels pc reject op &&
      tail.check c labels (Arithmetic.nextPC pc reject op)
  | .invoke kernel ret tail, pc => kernel.check c labels pc ret && tail.check c labels ret
  | .word, pc => wordReturn c pc || WP.shortReply c pc
  | .revert, pc => Region.sees c pc [.op 91,.op 95,.op 95,.op 253]

def Trace.eval (data : Nat → Nat) (i : Input) (e : Storage.Env) (time : Nat)
    (s : Storage.State) (Q : WP.Post) : Trace → List Nat → Storage.State → Prop
  | .next op tail, xs, t =>
    match op.exec data i e xs t with
    | some (ys,u) => if ys.length ≤ 1024 then tail.eval data i e time s Q ys u else False
    | none => False
  | .go d tail, k::xs, t =>
    if k = d ∧ xs.length ≤ 1024 then tail.eval data i e time s Q xs t else False
  | .branch d no yes, k::x::xs, t =>
    if k = d ∧ xs.length ≤ 1024 then
      (x = 0 → no.eval data i e time s Q xs t) ∧ (x ≠ 0 → yes.eval data i e time s Q xs t)
    else False
  | .dup n tail, xs, t =>
    if n-1 < xs.length ∧ xs.length < 1024 then
      tail.eval data i e time s Q (xs[n-1]?.getD 0::xs) t else False
  | .swap n tail, x::xs, t =>
    if n < (x::xs).length ∧ (x::xs).length ≤ 1024 then
      tail.eval data i e time s Q (((x::xs)[n]?.getD 0::xs).set n x) t else False
  | .shr tail, k::x::xs, t =>
    if xs.length < 1024 then tail.eval data i e time s Q ((x >>> k)::xs) t else False
  | .clock tail, xs, t =>
    if xs.length < 1024 then tail.eval data i e time s Q (time::xs) t else False
  | .calc op _ tail, x::y::xs, t =>
    Arithmetic.eval op x y xs (Q true [] s) (fun ys => tail.eval data i e time s Q ys t)
  | .invoke kernel ret tail, xs, t =>
    kernel.eval ret xs (Q true [] s) (fun ys => tail.eval data i e time s Q ys t)
  | .word, [x], t => Q false (write 32 x) t
  | .revert, xs, _ => if xs.length ≤ 1022 then Q true [] s else False
  | _, _, _ => False

/-- Each branch must be bounded. An unpriced subroutine leaves the
    semantic checker usable, but prevents issuing a numerical bound. -/
def alternatives (a b : Option Nat) : Option Nat := do
  return max (← a) (← b)

theorem leftBound {a b : Option Nat} {x : Nat} (h : KernelBudget a x) :
    KernelBudget (alternatives a b) x := by
  cases a <;> cases b <;> try exact .unknown
  exact .known (Nat.le_trans (h _ rfl) (Nat.le_max_left _ _))

theorem rightBound {a b : Option Nat} {x : Nat} (h : KernelBudget b x) :
    KernelBudget (alternatives a b) x := by
  cases a <;> cases b <;> try exact .unknown
  exact .known (Nat.le_trans (h _ rfl) (Nat.le_max_right _ _))

def Trace.limit : Trace → Option Nat
  | .next op t => KernelBudget.plus (some op.maxGas) t.limit
  | .go _ t => KernelBudget.plus (some 8) t.limit
  | .branch _ a b => KernelBudget.plus (some 10) (alternatives a.limit b.limit)
  | .dup _ t | .swap _ t | .shr t => KernelBudget.plus (some 3) t.limit
  | .clock t => KernelBudget.plus (some 2) t.limit
  | .calc op reject t => KernelBudget.plus (some ((Checked.Op.bin op).fee reject))
      (alternatives (some 5) t.limit)
  | .invoke kernel _ t => KernelBudget.plus kernel.limit (alternatives (some 5) t.limit)
  | .word => some 13
  | .revert => some 5

variable {j : State} {f : World.Frame} {pc : Nat} {xs labels : List Nat}
    {t : Storage.State} {Q : WP.Post} {c : Bytes} {tr : Trace}

theorem Trace.sound (img : j.ledger.code f.codeAt = c) (scan : jumpdests c = labels)
    (ok : tr.check c labels pc = true)
    (proof : tr.eval (WP.words (World.Pure.input f)) (World.Pure.input f) (context j f)
      j.ledger.state.timestamp.val (project j f.owner) Q xs t) : From j f ⟨pc,xs,[]⟩ t Q tr.limit := by
  subst c labels
  induction tr generalizing pc xs t with
  | next op tail ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next ys u eq =>
      split at proof <;> try contradiction
      next lim =>
        obtain ⟨g,pos,cap,step⟩ := WP.Op.simulateCap [] first eq
        exact (ih (ok := last) proof).localOp cap step pos lim
  | go d tail ih =>
    cases xs with
    | nil => contradiction
    | cons k xs =>
      simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
      rw [eval] at proof
      split at proof <;> try contradiction
      next h =>
        obtain ⟨rfl,room⟩ := h
        exact (ih (ok := ok.2) proof).pure (Checked.jump room ok.1.1 ok.1.2)
  | branch d no yes ih jh =>
    rcases xs with _|⟨k,_|⟨x,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      obtain ⟨rfl,room⟩ := h
      have path := Proof.Steps.conditional (i := World.Pure.input f)
        (s := xs) (x := x) (mem := []) ok.1.1.1 ok.1.1.2
      by_cases eq : x = 0
      · rw [ite_eq_left eq] at path
        exact ((ih (ok := ok.1.2) (proof.1 eq)).widen leftBound).pure (.cons path (by simp [room]) (.refl _))
      rw [ite_eq_right eq] at path
      exact ((jh (ok := ok.2) (proof.2 eq)).widen rightBound).pure (.cons path (by simp [room]) (.refl _))
  | dup n tail ih =>
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      have step := Checked.duplicate (i := World.Pure.input f) (m := []) (xs := xs)
        (tail := []) ok.1.1 ok.1.2.2 h.1
      simp only [List.append_nil] at step
      exact (ih (ok := ok.2) proof).pure (.cons step ⟨by decide, by simp; omega⟩ (.refl _))
  | swap n tail ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
      rw [eval] at proof
      split at proof <;> try contradiction
      next h =>
        have step := Checked.permute (i := World.Pure.input f) (m := []) (x := x)
          (xs := xs) (tail := []) ok.1.1 ok.1.2 h.1
        simp only [List.append_nil] at step
        exact (ih (ok := ok.2) proof).pure
          (.cons step ⟨by decide, by rw [List.length_set]; exact h.2⟩ (.refl _))
  | shr tail ih =>
    rcases xs with _|⟨k,_|⟨x,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    exact (ih (ok := ok.2) proof).pure (g := 3)
      (.cons (by simp only [EVM.step,ok.1])
        ⟨by decide, Nat.succ_le_iff.mpr (by assumption)⟩ (.refl _))
  | clock tail ih =>
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    exact From.clock ok.1 (by assumption) (ih (ok := ok.2) proof)
  | «calc» op reject tail ih =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    apply Arithmetic.pricedPaths (World.Pure.input f) [] first proof
    · intro ys path fail lim bad
      exact ((deny fail lim bad).widen leftBound).pure path
    · intro ys path model
      exact ((ih (ok := last) model).widen rightBound).pure path
  | invoke kernel ret tail ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    apply Kernel.resumePriced (World.Pure.input f) [] first proof
    · intro paid ys bound path fail lim bad
      exact ((deny fail lim bad).widen leftBound).prepend bound (fun _ => Gate.Linear.pure path)
    · intro paid ys bound path model
      exact ((ih (ok := last) model).widen rightBound).prepend bound (fun _ => Gate.Linear.pure path)
  | word =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    rcases Bool.or_eq_true_iff.mp ok with fixed | sized
    · exact answer fixed proof
    · exact Query.answerSized sized proof
  | revert =>
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    exact deny ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩ (by assumption) proof

end FormalEVM.IR.Auto.FrameProof.Query
