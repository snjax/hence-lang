import FormalEVM.IR.Checked.Validate
import FormalEVM.IR.Encoding
import FormalEVM.Proof.Terminal
import FormalEVM.Proof.Binary

/-! Nonpayable ABI with 1..16 statically sized uint256 inputs. The frame
    reads only the required prefix of calldata and returns one ABI word. -/
namespace FormalEVM.IR.Checked.Entry
open EVM IR.Region
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

def valid (tag n : Nat) (i : Input) : Prop :=
  sig i = tag ∧ i.value = 0 ∧ 4 + 32*n ≤ i.data.length

instance (tag n : Nat) (i : Input) : Decidable (valid tag n i) := by
  unfold valid; infer_instance

def gate (c : Bytes) (tag n : Nat) :=
  header c && sees c 5 [.lit 4 tag,.op 0x18,.op 0x34,.op 0x17,.lit 2 (4+32*n),
    .op 0x36,.op 0x10,.op 0x17,.op 0x15,.lit 1 34,.op 0x57] &&
    decide (34 ∈ jumpdests c)

variable {c : Bytes} {tag pc n paid : Nat} {i : Input}

theorem branch (ok : gate c tag n = true) :
    Path c i {} 49 ⟨if valid tag n i then 34 else 23,[],[]⟩ := by
  simp only [gate,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨head,⟨a,b⟩,d,e,f,⟨g,h⟩,k,l,o,r,⟨s,t⟩,u,_⟩,dest⟩ := ok
  let x := tag ^^^ sig i
  let y := i.value ||| x
  let z := flag (i.data.length < 4+32*n) ||| y
  refine (extract head).trans (extra := 38) ?_
  refine Path.first (Proof.Steps.push4 a b) (by simp) ?_
  refine Path.first (g:=3) (b:=⟨11,[x],[]⟩) ?_ (by simp) ?_
  · simp only [step,d]; rfl
  refine Path.first (g:=2) (b:=⟨12,[i.value,x],[]⟩) ?_ (by simp) ?_
  · simp only [step,e]
  refine Path.first (g:=3) (b:=⟨13,[y],[]⟩) ?_ (by simp) ?_
  · simp only [step,f]; rfl
  refine Path.first (push2 g h) (by simp) ?_
  refine Path.first (g:=2) (b:=⟨17,[i.data.length,4+32*n,y],[]⟩) ?_ (by simp) ?_
  · simp only [step,k]
  refine Path.first (g:=3) (b:=⟨18,[flag (i.data.length < 4+32*n),y],[]⟩) ?_ (by simp) ?_
  · simp only [step,l]
  refine Path.first (g:=3) (b:=⟨19,[z],[]⟩) ?_ (by simp) ?_
  · simp only [step,o]; rfl
  refine Path.first (g:=3) (b:=⟨20,[flag (z = 0)],[]⟩) ?_ (by simp) ?_
  · simp only [step,r]
  refine Path.first (Proof.Steps.push1 s t) (by simp) ?_
  refine Path.first (Proof.Steps.conditional u dest) (by simp) ?_
  have pass : z = 0 ↔ valid tag n i := by
    simp only [x,y,z,valid,Nat.or_eq_zero_iff,Proof.flag_zero,Proof.xor_zero,Nat.not_lt]
    grind
  by_cases ok : valid tag n i
  · simp only [Proof.flag_zero,pass,ok,not_true_eq_false,↓reduceIte]
    exact .refl _
  · simp only [Proof.flag_zero,pass,ok,not_false_eq_true,↓reduceIte]
    exact .refl _

def args (n : Nat) (i : Input) := (List.range n).map fun j => read 32 (i.data.drop (4+32*j))

theorem words (n : Nat) (i : Input) : Words (args n i) := by
  intro x h
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
  exact read_lt 32 _

def loads (c : Bytes) : Nat → Nat → Bool
  | _, 0 => true
  | pc, n+1 => sees c pc [.lit 2 (4+32*n),.op 0x35] && loads c (pc+4) n

theorem readArgs {xs : List Nat} (ok : loads c pc n = true) (room : xs.length+n ≤ 1024) :
    Path c i ⟨pc,xs,[]⟩ (6*n) ⟨pc+4*n,args n i++xs,[]⟩ := by
  induction n generalizing pc xs with
  | zero => simp [args]; exact .refl _
  | succ n ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at one
    obtain ⟨⟨a,b⟩,d,_⟩ := one
    have first : Path c i ⟨pc,xs,[]⟩ 6 ⟨pc+4,read 32 (i.data.drop (4+32*n))::xs,[]⟩ := by
      refine Path.first (push2 a b) (by simp;omega) ?_
      refine Path.first (g:=3) ?_ (by simp;omega) (.refl _)
      simp only [step,d]
    have q := first.trans (ih rest (by simp;omega))
    simp only [args,List.range_succ,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.cons_append,List.nil_append]
    rw [show pc+4*(n+1) = pc+4+4*n by omega,show 6*(n+1) = 6+6*n by omega]
    exact q

def prologue (c : Bytes) (n : Nat) :=
  sees c 34 [.op 0x5b,.lit 1 27] && loads c 37 n

theorem enter (ok : prologue c n = true) (room : n ≤ 18) :
    Path c i ⟨34,[],[]⟩ (4+6*n) ⟨37+4*n,args n i++[27],[]⟩ := by
  simp only [prologue,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,⟨b,d⟩,_⟩,rest⟩ := ok
  have start : Path c i ⟨34,[],[]⟩ 4 ⟨37,[27],[]⟩ :=
    (destination a (by simp)).trans (.cons (Proof.Steps.push1 b d) (by simp) (.refl _))
  exact start.trans (readArgs rest (by simp;omega))

def reply (c : Bytes) := label c 27 &&
  sees c 28 [.op 0x5f,.op 0x52,.lit 1 32,.op 0x5f,.op 0xf3]

theorem success {x : Nat} (ok : reply c = true) (p : Path c i {} paid ⟨27,[x],[]⟩) (fuel : Nat) :
    run c i fuel = (Bill.mk (paid+14) false (write 32 x)).settle fuel := by
  obtain ⟨start,last⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨path,stop⟩ := sendWithTail (tail:=[]) (i:=i) (v:=x) (by simp) last
  exact (p.trans ((label.path start (by simp)).trans path)).caller stop fuel

theorem failure {xs : List Nat} (ok : reject c 23 = true) (room : xs.length ≤ 1022)
    (p : Path c i {} paid ⟨23,xs,[]⟩) (fuel : Nat) :
    run c i fuel = (Bill.mk (paid+5) true []).settle fuel := by
  simp only [reject,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,b,d,f,_⟩,_⟩ := ok
  have path : Path c i ⟨23,xs,[]⟩ 5 ⟨26,0::0::xs,[]⟩ := by
    refine Path.first (g:=1) (b:=⟨24,xs,[]⟩) ?_ (by simp;omega) ?_
    · simp only [step,a]
    refine Path.first (g:=2) (b:=⟨25,0::xs,[]⟩) ?_ (by simp;omega) ?_
    · simp only [step,b]
    refine Path.first (g:=2) ?_ (by simp;omega) (.refl _)
    simp only [step,d]
  apply (p.trans path).caller (c:=0)
  simp only [step,f]; rfl

end FormalEVM.IR.Checked.Entry
