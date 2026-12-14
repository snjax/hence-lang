import FormalEVM.ThreePool.Math.Checked
import FormalEVM.ThreePool.Math.Plain
import FormalEVM.ThreePool.Math.Choose

/-! A straight line of checked natural operations. Static validation checks
    the actual bytes at a relocatable entry PC and tracks stack depth through
    all operations. The arithmetic guards are internal to this interpreter. -/
namespace FormalEVM.ThreePool.Math
open EVM IR.Region

def Words (xs : List Nat) : Prop := ∀ x ∈ xs, x < modulus

@[simp] theorem words_cons {x : Nat} {xs : List Nat} :
    Words (x::xs) ↔ x < modulus ∧ Words xs := by simp [Words]
@[simp] theorem words_nil : Words [] := by simp [Words]

theorem Words.set {xs : List Nat} {x : Nat} (h : Words xs) (w : x < modulus) (n : Nat) :
    Words (xs.set n x) := by
  induction xs generalizing n with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨wa,ws⟩ := words_cons.mp h
    cases n
    · exact words_cons.mpr ⟨w,ws⟩
    · exact words_cons.mpr ⟨wa,ih ws _⟩

inductive Op where
  | push (n : Nat) | dup (k : Nat) | swap (k : Nat) | pop | bin (op : Bin)
  | select | raw (op : Plain) | literal (width x : Nat)
  deriving Repr

def Op.depth (n : Nat) : Op → Nat
  | .push _ | .dup _ | .literal .. => n+1
  | .swap _ => n
  | .select => n-2
  | .pop | .bin _ | .raw _ => n-1

def Op.check (c : Bytes) (reject pc n : Nat) : Op → Bool
  | .select => decide (3 ≤ n) && sees c pc choose
  | .raw op => decide (2 ≤ n) && sees c pc [.op op.code]
  | .literal k x => decide (1 ≤ k ∧ k ≤ 32 ∧ x < modulus) && sees c pc [.lit k x]
  | .push x => decide (x < modulus) && sees c pc [.lit (size x) x]
  | .dup k => decide (k ≤ 16 ∧ k-1 < n) && sees c pc [.op (k-1+128)]
  | .swap k => decide ((1 ≤ k ∧ k ≤ 16) ∧ k < n) && sees c pc [.op (k+143)]
  | .pop => decide (0 < n) && sees c pc [.op 0x50]
  | .bin op => decide (2 ≤ n) && sees c pc op.ops &&
      sees c (pc+op.ops.length) [.lit (size reject) reject,.op 0x57]

def Op.next (reject pc : Nat) : Op → Nat
  | .select => pc+6
  | .literal k _ => pc+1+k
  | .push x => pc+1+size x
  | .bin op => pc+op.ops.length+1+size reject+1
  | _ => pc+1

def Op.fee (reject : Nat) : Op → Nat
  | .select => 20
  | .raw op => op.fee
  | .push x => pushFee x
  | .pop => 2
  | .bin op => op.gas + (pushFee reject+10)
  | _ => 3

def Op.run {α : Type} : Op → List Nat → (List Nat → Option α) → Option α
  | .select, n::x::y::xs, k => k ((if n = 0 then x else y)::xs)
  | .raw op, x::y::xs, k => k (op.word x y::xs)
  | .literal _ x, xs, k | .push x, xs, k => k (x::xs)
  | .dup n, xs, k => k (xs[n-1]?.getD 0::xs)
  | .swap n, x::xs, k => k (((x::xs)[n]?.getD 0::xs).set n x)
  | .pop, _::xs, k => k xs
  | .bin op, x::y::xs, k => do let z ← op.eval x y; k (z::xs)
  | _, _, _ => none

def Op.exec (op : Op) (xs : List Nat) := op.run xs some

theorem Op.run_eq (op : Op) (xs : List Nat) (k : List Nat → Option (List Nat)) :
    op.run xs k = op.exec xs >>= k := by
  cases op <;> cases xs with
  | nil => rfl
  | cons x xs => cases xs <;> first | rfl | (rename_i y ys;cases ys <;> rfl) | simp [exec,run,Option.bind_assoc]

theorem Op.length {op : Op} {xs ys : List Nat} (ok : op.exec xs = some ys) :
    ys.length = op.depth xs.length := by
  cases op <;> cases xs with
  | nil => simp [exec,run] at ok <;> subst ys <;> rfl
  | cons x xs =>
    obtain _|⟨y,_|⟨z,zs⟩⟩ := xs
    all_goals simp [exec,run,Option.bind_eq_some_iff] at ok <;> first
      | subst ys; simp [depth]
      | obtain ⟨_,_,rfl⟩ := ok; simp [depth]

def Runs (c : Bytes) (i : Input) (m : Bytes) (tail : List Nat) (reject pc : Nat)
    (xs : List Nat) (stop paid : Nat) : Option (List Nat) → Prop
  | some ys => Words ys ∧ Path c i ⟨pc,xs++tail,m⟩ paid ⟨stop,ys++tail,m⟩
  | none => ∃ ys : List Nat, ys.length ≤ 1022 ∧ Path c i ⟨pc,xs++tail,m⟩ paid ⟨reject,ys,m⟩

variable {c : Bytes} {i : Input} {m : Bytes} {tail xs : List Nat} {pc reject : Nat}

theorem Runs.thenRun {out : Option (List Nat)} {stop paid endPC : Nat}
    {gas : List Nat → Nat} {k : List Nat → Option (List Nat)}
    (p : Runs c i m tail reject pc xs stop paid out)
    (q : ∀ ys, out = some ys → Words ys → Runs c i m tail reject stop ys endPC (gas ys) (k ys)) :
    Runs c i m tail reject pc xs endPC (paid+(out.map gas).getD 0) (out >>= k) := by
  cases out with
  | none => exact p
  | some ys =>
    obtain ⟨w,h⟩ := p
    specialize q ys rfl w
    change Runs _ _ _ _ _ _ _ _ (paid + gas ys) (k ys)
    cases e : k ys <;> rw [e] at q
    · obtain ⟨zs,l,p'⟩ := q
      exact ⟨zs,l,h.trans p'⟩
    · exact ⟨q.1,h.trans q.2⟩


set_option maxHeartbeats 700000 in
theorem Op.path (op : Op) (valid : reject ∈ jumpdests c)
    (wide : tail.length + 24 ≤ 1024) (room : xs.length ≤ 18) (w : Words xs)
    (check : op.check c reject pc xs.length = true) :
    Runs c i m tail reject pc xs (op.next reject pc) (op.fee reject) (op.exec xs) := by
  cases op with
  | select =>
    simp only [Op.check,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨len,body⟩ := check
    obtain _|⟨n,_|⟨x,_|⟨y,zs⟩⟩⟩ := xs <;> try simp at len
    simp only [words_cons] at w
    simp only [List.length_cons] at room
    refine ⟨words_cons.mpr ⟨?_,w.2.2.2⟩,choosePath body (by simp; omega) w.2.1 w.2.2.1⟩
    split <;> first | exact w.2.1 | exact w.2.2.1
  | literal k x =>
    simp only [Op.check,sees,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨⟨wk,mk,wx⟩,⟨a,b⟩,_⟩ := check
    refine ⟨words_cons.mpr ⟨wx,w⟩,Path.cons (pushWide ⟨wk,mk⟩ a b) ?_ (.refl _)⟩
    simp; omega
  | raw op =>
    simp only [Op.check,sees,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨len,a,_⟩ := check
    obtain _|⟨x,_|⟨y,zs⟩⟩ := xs <;> try simp at len
    simp only [words_cons] at w
    refine ⟨words_cons.mpr ⟨op.fit w.1 y,w.2.2⟩,Path.cons (op.step x y a) ?_ (.refl _)⟩
    simp at room ⊢
    constructor
    · cases op <;> decide
    · omega
  | push x =>
    simp only [Op.check,sees,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨wx,⟨a,b⟩,_⟩ := check
    refine ⟨words_cons.mpr ⟨wx,w⟩,Path.cons (Math.push a b) ?_ (.refl _)⟩
    simp [pushFee]; split <;> omega
  | dup k =>
    simp only [Op.check,sees,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨⟨limit,lt⟩,a,_⟩ := check
    refine ⟨words_cons.mpr ⟨?_,w⟩,Path.cons (duplicate a limit lt) ?_ (.refl _)⟩
    · rw [List.getElem?_eq_getElem lt]
      exact w _ (List.getElem_mem lt)
    · simp; omega
  | swap k =>
    simp only [Op.check,sees,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨⟨limit,lt⟩,a,_⟩ := check
    cases xs with
    | nil => simp at lt
    | cons x xs =>
      refine ⟨Words.set (words_cons.mpr ⟨?_,(words_cons.mp w).2⟩) (words_cons.mp w).1 _,
        Path.cons (permute a limit lt) ?_ (.refl _)⟩
      · rw [List.getElem?_eq_getElem lt]
        exact w _ (List.getElem_mem lt)
      · simp at room ⊢; omega
  | pop =>
    simp only [Op.check,sees,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨pos,a,_⟩ := check
    cases xs with
    | nil => simp at pos
    | cons x xs =>
      refine ⟨(words_cons.mp w).2,Path.first (g:=2) ?_ ?_ (.refl _)⟩
      · simp only [step,a]; rfl
      · simp [fee] at room ⊢; omega
  | bin b =>
    simp only [Op.check,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨⟨len,start⟩,branch⟩ := check
    simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at branch
    obtain ⟨⟨a,v⟩,j,_⟩ := branch
    obtain _|⟨x,_|⟨y,zs⟩⟩ := xs <;> try simp at len
    simp only [List.length_cons] at room
    obtain ⟨hx,hy,ws⟩ := by simpa only [words_cons] using w
    have p := (b.path (i:=i) (m:=m) (tail:=zs++tail) (by simp; omega) x y start).trans
      (test (by simp; omega) a v j valid)
    simp only [exec,run,b.correct hx hy]
    by_cases ok : b.bad x y = 0
    · rw [ite_eq_left ok] at p ⊢
      exact ⟨words_cons.mpr ⟨b.fit hx y,ws⟩,p⟩
    · rw [ite_eq_right ok] at p ⊢
      exact ⟨_,by simp; omega,p⟩

namespace Ops

def check (c : Bytes) (reject : Nat) : Nat → Nat → List Op → Bool
  | _, _, [] => true
  | pc,n,op::ops => decide (n ≤ 18) && op.check c reject pc n &&
      check c reject (op.next reject pc) (op.depth n) ops

def stop (reject : Nat) : Nat → List Op → Nat
  | pc, [] => pc
  | pc, op::ops => stop reject (op.next reject pc) ops

def run : List Op → List Nat → Option (List Nat)
  | [] => some
  | op::ops => fun xs => op.run xs (run ops)

def gas (reject : Nat) : List Op → List Nat → Nat
  | [], _ => 0
  | op::ops, xs => op.fee reject + ((op.exec xs).map (gas reject ops)).getD 0

theorem path {ops : List Op} (valid : reject ∈ jumpdests c) (wide : tail.length + 24 ≤ 1024)
    (w : Words xs) (checked : check c reject pc xs.length ops = true) :
    Runs c i m tail reject pc xs (stop reject pc ops) (gas reject ops xs) (run ops xs) := by
  induction ops generalizing pc xs with
  | nil => exact ⟨w,.refl _⟩
  | cons op ops ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨n,entry⟩,rest⟩ := checked
    simp only [run,Op.run_eq]
    refine Runs.thenRun (gas:=gas reject ops) (op.path valid wide n w entry) ?_
    intro ys ok ws
    rw [←Op.length ok] at rest
    exact ih ws rest

end Ops
end FormalEVM.ThreePool.Math
