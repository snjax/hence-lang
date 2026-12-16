import FormalEVM.IR.Auto.Kernel
import FormalEVM.IR.Checked.Call
import FormalEVM.IR.Checked.Cursor
import FormalEVM.IR.Checked.Limit

/-! A checked subroutine can itself call other checked subroutines. A plan
contains only code locations, opcodes, and stack heights. Verification binds
every step to the original bytes. No label or return address is trusted. -/
namespace FormalEVM.IR.Auto.FrameProof
open EVM Checked
set_option maxHeartbeats 2200000

inductive Chain where
  | go (width dest : Nat) (ops : List Checked.Op) (tail : Chain)
  | call (k : Kernel) (back : Nat) (tail : Chain)
  | exit (width : Nat) (ops : List Checked.Op)
  deriving Repr

/-- Keep the price unknown when either component is unpriced. -/
def KernelBudget.plus (a b : Option Nat) : Option Nat := do
  return (← a) + (← b)

theorem KernelBudget.add {a b : Option Nat} {x y : Nat}
    (h : KernelBudget a x) (k : KernelBudget b y) : KernelBudget (plus a b) (x+y) := by
  cases a with
  | none => exact unknown
  | some n =>
    cases b with
    | none => exact unknown
    | some m => exact known (Nat.add_le_add (h n rfl) (k m rfl))

/-- An early exit pays no gas for its skipped continuation. -/
theorem KernelBudget.stop {a : Option Nat} {x : Nat} (h : KernelBudget a x) (b : Option Nat) :
    KernelBudget (plus a b) x :=
  h.add (show KernelBudget b 0 from fun _ _ => Nat.zero_le _)

/-- Charge each label, checked operation, jump and nested call once.
The caller accounts for the shared revert site after the chain stops. -/
def Chain.limit (reject : Nat) : Chain → Option Nat
  | .go _ _ ops tail => KernelBudget.plus (some 1)
      (KernelBudget.plus (some (Ops.limit reject ops))
        (KernelBudget.plus (some 8) (tail.limit reject)))
  | .call k _ tail => KernelBudget.plus k.limit (tail.limit reject)
  | .exit _ ops => some (1 + finishLimit reject ops)

def Chain.check (c : Bytes) (reject : Nat) : Chain → Nat → Bool
  | .go n dest ops tail, pc => label c pc && Ops.check c reject (pc+1) n ops &&
      Region.sees c (Ops.stop reject (pc+1) ops) [.op 0x56] &&
      decide (dest ∈ jumpdests c) && tail.check c reject dest
  | .call k back tail, pc => k.check c (jumpdests c) pc back &&
      decide (k.reject = reject) && tail.check c reject back
  | .exit n ops, pc => label c pc && finish c reject (pc+1) n ops

/-- Monad evaluation is independent of the code representation. Only a
successful execution needs the continuation. A fault must match the DSL. -/
def Chain.eval (result : Option Nat) : Chain → List Nat → Nat → Prop
  | .go n dest ops tail, xs, budget =>
    xs.length = n ∧ n ≤ 21 ∧ 25 ≤ budget ∧
    (Ops.run ops xs = none → result = none) ∧
    ∀ ys, Ops.run ops xs = some ys → Words ys →
      ∃ zs, ys = dest::zs ∧ zs.length ≤ 21 ∧ tail.eval result zs budget
  | .call k back tail, xs, budget =>
    let args := xs.take k.arity
    let ctx := xs.drop (k.arity+1)
    xs = args ++ back::ctx ∧ args.length = k.arity ∧
    ctx.length + 1 + k.reserve ≤ budget ∧ k.accepts args ∧
    (k.apply args = none → result = none) ∧
    ∀ v, k.apply args = some v → v < modulus → tail.eval result (v::ctx) budget
  | .exit n ops, xs, budget =>
    xs.length = n ∧ n ≤ 21 ∧ 25 ≤ budget ∧ Ops.run ops xs = (do let y ← result; return [y])

variable {c : Bytes} {i : Input} {m : Bytes} {s xs : List Nat}
    {pc dest reject budget ret : Nat} {result : Option Nat} {tr : Chain}

def Completes (c : Bytes) (i : Input) (m : Bytes) (s : List Nat) (reject ret pc : Nat)
    (xs : List Nat) (result : Option Nat) :=
  ∃ gas, Returned c i m s reject ret pc xs gas result

theorem Completes.before {ys : List Nat} {gas : Nat}
    (h : Completes c i m s reject ret dest ys result)
    (p : Path c i ⟨pc,xs++ret::s,m⟩ gas ⟨dest,ys++ret::s,m⟩) :
    Completes c i m s reject ret pc xs result := by
  obtain ⟨_,r⟩ := h
  exact ⟨_,r.before p⟩

def CompletesPriced (c : Bytes) (i : Input) (m : Bytes) (s : List Nat) (reject ret pc : Nat)
    (xs : List Nat) (result : Option Nat) (cap : Option Nat) :=
  ∃ gas, KernelBudget cap gas ∧ Returned c i m s reject ret pc xs gas result

theorem CompletesPriced.before {ys : List Nat} {gas : Nat} {a b : Option Nat}
    (h : CompletesPriced c i m s reject ret dest ys result b)
    (p : Path c i ⟨pc,xs++ret::s,m⟩ gas ⟨dest,ys++ret::s,m⟩)
    (cost : KernelBudget a gas) :
    CompletesPriced c i m s reject ret pc xs result (KernelBudget.plus a b) := by
  obtain ⟨_,fit,r⟩ := h
  exact ⟨_,cost.add fit,r.before p⟩

theorem Chain.soundPriced (ok : tr.check c reject pc = true)
    (valid : reject ∈ jumpdests c) (target : ret ∈ jumpdests c)
    (space : s.length + budget ≤ 1024) (words : Words xs) (model : tr.eval result xs budget) :
    CompletesPriced c i m s reject ret pc xs result (tr.limit reject) := by
  induction tr generalizing pc xs with
  | exit n ops =>
    obtain ⟨rfl,short,wide,eq⟩ := model
    obtain ⟨start,endOK⟩ := Bool.and_eq_true_iff.mp ok
    exact CompletesPriced.before (ys := xs) (b := some (finishLimit reject ops))
      ⟨_,KernelBudget.known (finishGas_le ..),ended endOK valid target (by omega) words eq⟩
      (label.path start (by simp; omega)) (KernelBudget.known (Nat.le_refl 1))
  | go n dest ops rest ih =>
    obtain ⟨rfl,short,wide,fail,pass⟩ := model
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    obtain ⟨⟨⟨⟨start,body⟩,jmp⟩,dst⟩,last⟩ := ok
    rw [Chain.limit]
    refine CompletesPriced.before (ys := xs) ?_ (label.path start (by simp; omega))
      (KernelBudget.known (Nat.le_refl 1))
    have cost := KernelBudget.known (Ops.gas_le reject ops xs)
    have p := Ops.path (i := i) (m := m) (tail := ret::s) valid (by simp; omega) words body
    cases h : Ops.run ops xs with
    | none =>
      rw [h] at p
      rw [fail h]
      exact ⟨_,cost.stop _,p⟩
    | some ys =>
      rw [h] at p
      obtain ⟨w,path⟩ := p
      obtain ⟨zs,rfl,bound,next⟩ := pass ys h w
      refine CompletesPriced.before ?_ path cost
      exact (ih last (words_cons.mp w).2 next).before (jump (by simp; omega) jmp dst)
        (KernelBudget.known (Nat.le_refl 8))
  | call k back rest ih =>
    simp only [check,Kernel.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨rfl,backOK⟩,_⟩,same⟩,eq⟩,last⟩ := ok
    obtain ⟨stack,arity,room,allowed,fail,pass⟩ := model
    generalize xs.take k.arity = args at *
    generalize xs.drop (k.arity+1) = ctx at *
    rw [stack] at words ⊢
    have w : Words args := fun x hx => words x (by simp [hx])
    obtain ⟨gas,cost,path⟩ := k.certified (i := i) (m := m) (args := args)
      (tail := ctx++ret::s) (ret := back) (by rw [← same]; exact backOK) (by simp; omega) arity w allowed
    rw [← same,eq] at path
    cases h : k.apply args with
    | none =>
      rw [h] at path
      rw [fail h]
      refine ⟨gas,cost.stop (rest.limit reject),?_⟩
      simpa only [Returned,List.append_assoc,List.cons_append] using path
    | some v =>
      rw [h] at path
      have wctx : Words ctx := fun x hx => words x (by simp [hx])
      refine (ih last (words_cons.mpr ⟨path.1,wctx⟩) (pass v h path.1)).before (gas := gas) ?_ cost
      simpa only [List.append_assoc,List.cons_append] using path.2

theorem Chain.sound (ok : tr.check c reject pc = true)
    (valid : reject ∈ jumpdests c) (target : ret ∈ jumpdests c)
    (space : s.length + budget ≤ 1024) (words : Words xs) (model : tr.eval result xs budget) :
    Completes c i m s reject ret pc xs result := by
  obtain ⟨gas,_,path⟩ := tr.soundPriced ok valid target space words model
  exact ⟨gas,path⟩

/-- Package a whole lifted chain as a callable subroutine. The precondition
is propagated to the caller in every invocation. -/
def Chain.kernel (c : Bytes) (tr : Chain) (pc reject arity reserve : Nat)
    (model : List Nat → Option Nat) (domain : List Nat → Prop)
    (jumpOK : reject ∈ jumpdests c)
    (ok : tr.check c reject pc = true)
    (matchesModel : ∀ xs, xs.length = arity → Words xs → domain xs →
      tr.eval (model xs) xs reserve) : Kernel where
  code := c
  pc := pc
  reject := reject
  arity := arity
  reserve := reserve
  apply := model
  accepts := domain
  limit := tr.limit reject
  certified := by
    intro i m tail ret xs valid space size words accepts
    exact tr.soundPriced ok jumpOK valid space words (matchesModel xs size words accepts)

end FormalEVM.IR.Auto.FrameProof
