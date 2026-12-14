import FormalEVM.IR.Ledger.Portions
import FormalEVM.LP.Meaning

namespace FormalEVM.IR.Ledger.Debit
open EVM Region
open Token (arg)
set_option maxHeartbeats 380000

set_option maxRecDepth 8000

def check (c : Bytes) (pc : Nat) :=
  Portions.gross c pc &&
    sees c (pc+3) [.op 0x33,.lit 1 2,.op 1,.op 0x80,.op 0x54] &&
    sees c (pc+9) [.op 0x82,.op 0x81,.op 0x10,.lit 1 9,.op 0x57] &&
    sees c (pc+15) [.op 0x82,.op 0x90,.op 3,.op 0x90,.op 0x55]

variable {c : Bytes} {i : Input} {e : Storage.Env} {st : Storage.State} {pc : Nat}

def result (c : Bytes) (i : Input) (e : Storage.Env) (st : Storage.State) (pc n : Nat) :=
  if n > st.current (LP.units e.caller) then Finished c i e st 80000 true [] st
  else if e.static then ∀ gas, Storage.drive c i e st (gas+1) gas {} st = (.exception,st)
  else Reached c i e st 24800 ⟨pc+20,[n],[]⟩ (LP.debited st e e.caller n)

private theorem aux {n : Nat} (h : check c pc = true) (rej : reject c 9 = true) (addr : e.caller < 2^160)
    (word : st.current (LP.units e.caller) < modulus)
    (p : Reached c i e st 518 ⟨pc+3,[n],[]⟩ st) : result c i e st pc n := by
  simp only [check,Bool.and_eq_true] at h
  have preCheck := h.1.1.2
  have middle := h.1.2
  have endCheck := h.2
  clear h
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at preCheck middle endCheck
  obtain ⟨who,⟨a,v⟩,d,f,l,_⟩ := preCheck
  obtain ⟨g,h,j,⟨m,t⟩,o,_⟩ := middle
  obtain ⟨r,w,y,z,last,_⟩ := endCheck
  let k := LP.units e.caller
  let x := st.current k
  have sender : Storage.Plain c i e ⟨pc+3,[n],[]⟩ st 2 ⟨pc+4,[e.caller,n],[]⟩ st := by
    refine Storage.one ?_ (by simp)
    simp only [Storage.step,step,who]
    rfl
  have pre : Path c i ⟨pc+4,[e.caller,n],[]⟩ 9 ⟨pc+8,[k,k,n],[]⟩ := by
    refine Path.first (Proof.Steps.push1 a v) (by simp) ?_
    refine Path.first (g := 3) (b := ⟨pc+7,[k,n],[]⟩) ?_ (by simp) ?_
    · simp only [step,d,LP.unitKey addr,k]
    refine Path.first (g := 3) ?_ (by simp) (.refl _)
    simp only [step,f];rfl
  have checkPath : Path c i ⟨pc+9,[x,k,n],[]⟩ 22
      ⟨if flag (x < n) = 0 then pc+15 else 9,[x,k,n],[]⟩ := by
    refine Path.first (g := 3) (b := ⟨pc+10,[n,x,k,n],[]⟩) ?_ (by simp) ?_
    · simp only [step,g];rfl
    refine Path.first (g := 3) (b := ⟨pc+11,[x,n,x,k,n],[]⟩) ?_ (by simp) ?_
    · simp only [step,h];rfl
    refine Path.first (g := 3) (b := ⟨pc+12,[flag (x < n),x,k,n],[]⟩) ?_ (by simp) ?_
    · simp only [step,j]
    refine Path.first (Proof.Steps.push1 m t) (by simp) ?_
    exact Path.first (Proof.Steps.conditional o
      (of_decide_eq_true (Bool.and_eq_true_iff.mp rej).2)) (by simp) (.refl _)
  have u := p.fixed sender
  have q := ((u.fixed (Storage.Path.ofPure pre)).load l (by simp)).fixed (Storage.Path.ofPure checkPath)
  unfold result; dsimp only [GT.gt]
  by_cases bad : x < n
  · rw [ite_eq_left bad]
    simp only [flag,bad,ite_true,Nat.one_ne_zero,ite_false] at q
    exact q.abort rej (by simp) (by decide)
  rw [ite_eq_right bad]
  simp only [flag,bad,ite_false,ite_true] at q
  have post : Path c i ⟨pc+15,[x,k,n],[]⟩ 12 ⟨pc+19,[k,x-n,n],[]⟩ := by
    refine Path.first (g := 3) (b := ⟨pc+16,[n,x,k,n],[]⟩) ?_ (by simp) ?_
    · simp only [step,r];rfl
    refine Path.first (g := 3) (b := ⟨pc+17,[x,n,k,n],[]⟩) ?_ (by simp) ?_
    · simp only [step,w];rfl
    refine Path.first (g := 3) (b := ⟨pc+18,[x-n,k,n],[]⟩) ?_ (by simp) ?_
    · simp only [step,y,LP.subWord (v := x) word (Nat.le_of_not_lt bad)]
    refine Path.first (g := 3) ?_ (by simp) (.refl _)
    simp only [step,z];rfl
  have done := q.fixed (Storage.Path.ofPure post)
  cases ro : e.static with
  | true => exact done.staticWrite last ro
  | false => exact (done.store last ro (by simp)).relax (by decide)

theorem path {n : Nat} (h : check c pc = true) (rej : reject c 9 = true) (addr : e.caller < 2^160)
    (word : st.current (LP.units e.caller) < modulus)
    (p : Reached c i e st 512 ⟨pc,[],[]⟩ st) (eq : arg i 68 = n) : result c i e st pc n := by
  have init : Portions.gross c pc = true := by
    simp only [check,Bool.and_eq_true] at h
    exact h.1.1.1
  have q := p.fixed (Storage.Path.ofPure (Portions.grossPath init (by simp)))
  rw [eq] at q
  exact aux h rej addr word q

end FormalEVM.IR.Ledger.Debit
