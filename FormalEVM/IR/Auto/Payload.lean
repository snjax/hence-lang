import FormalEVM.IR.Auto.Steps

/-! ABI words are assembled only on the taken failure edge. Repeating MSIZE
    and MSTORE appends the next word without constants or a scratch pointer.
    The first word contains the selector in its low four bytes. -/
namespace FormalEVM.IR.Auto
open EVM Region
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

variable {c : Bytes} {i : Input} {e : Storage.Env} {s t : Storage.State}
  {pc cap : Nat} {xs : List Nat} {mem : Bytes}

theorem caller (p : Reached c i e s cap ⟨pc,xs,[]⟩ t)
    (op : (c[pc]?.getD 0).toNat = 0x33) (room : xs.length < 1024) :
    Reached c i e s (cap+2) ⟨pc+1,e.caller::xs,[]⟩ t := by
  apply p.fixed
  refine Storage.one ?_ (by simp;omega)
  simp only [Storage.step,step,op]
  rfl

def wordStores : Nat → List Insn
  | 0 => []
  | n+1 => .op 0x59 :: .op 0x52 :: wordStores n

/-- Repeated MSIZE/MSTORE pairs charge five gas per word, plus the
    increase in the EVM memory tariff from the original byte offset. -/
def packCost (off n : Nat) := 5 * n + (memCost (off + 32*n) - memCost off)

private theorem memCostMono {a b : Nat} (h : a ≤ b) : memCost a ≤ memCost b := by
  have w : words a ≤ words b := Nat.div_le_div_right (Nat.add_le_add_right h _)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ w)
    (Nat.div_le_div_right (Nat.pow_le_pow_left w _))

private theorem packNext (off n : Nat) :
    packCost off (n+1) =
      2 + (3 + (memCost (off+32) - memCost off)) + packCost (off+32) n := by
  unfold packCost
  rw [show off + 32*(n+1) = off + 32 + 32*n by omega]
  have := memCostMono (Nat.le_add_right off 32)
  have := memCostMono (Nat.le_add_right (off+32) (32*n))
  omega

/-- The instruction sequence is independent of the number and kind of
    expressions leaving their values on the stack. -/
theorem packCosted (args : List Nat)
    (p : Reached c i e s cap ⟨pc,args ++ xs,mem⟩ t)
    (ok : sees c pc (wordStores args.length) = true)
    (aligned : mem.length % 32 = 0) (room : args.length + xs.length < 1024) :
    Reached c i e s (cap + packCost mem.length args.length)
      ⟨pc+2*args.length,xs,mem ++ args.flatMap (write 32)⟩ t := by
  induction args generalizing pc cap mem with
  | nil => simpa [packCost] using p
  | cons x args ih =>
    simp only [List.length_cons,wordStores,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨a,b,more⟩ := ok
    have ms : 32*words mem.length = mem.length := by unfold words; omega
    have h : Path c i ⟨pc,x :: (args ++ xs),mem⟩ 2
        ⟨pc+1,mem.length :: x :: (args ++ xs),mem⟩ := by
      refine .cons (g := 2) ?_ (by simp at *;omega) (.refl _)
      simp only [step,a,ms]
    have putWord : put mem mem.length (write 32 x) = mem ++ write 32 x := by
      simp [put,slice,List.drop_eq_nil_of_le (show mem.length ≤ mem.length+32 by omega),
        show (write 32 x).isEmpty = false by rfl]
    have w : Path c i ⟨pc+1,mem.length :: x :: (args ++ xs),mem⟩
        (3+expand mem mem.length 32) ⟨pc+2,args ++ xs,mem ++ write 32 x⟩ := by
      refine .cons (g := 3+expand mem mem.length 32) ?_ (by simp at *;omega) (.refl _)
      simp only [step,b,putWord]
    have q := (p.fixed (Storage.Path.ofPure h)).fixed (Storage.Path.ofPure w)
    have r := ih q more (by simp;omega) (by simp at room;omega)
    rw [List.length_cons,show pc+2*(args.length+1) = pc+2+2*args.length by omega,
      List.flatMap_cons,← List.append_assoc]
    simp only [List.length_append, write_length, expand, show ¬(32 : Nat) = 0 by decide, ite_false] at r
    rw [packNext, ← Nat.add_assoc, ← Nat.add_assoc]
    exact r

theorem pack (args : List Nat)
    (p : Reached c i e s cap ⟨pc,args ++ xs,mem⟩ t)
    (ok : sees c pc (wordStores args.length) = true)
    (aligned : mem.length % 32 = 0) (room : args.length + xs.length < 1024) :
    ∃ k, Reached c i e s k
      ⟨pc+2*args.length,xs,mem ++ args.flatMap (write 32)⟩ t :=
  ⟨_, packCosted args p ok aligned room⟩

@[simp] theorem sizeWords (args : List Nat) :
    (args.flatMap (write 32)).length = 32 * args.length := by
  induction args with
  | nil => rfl
  | cons _ _ h => simp only [List.flatMap_cons,List.length_append,write_length,h,List.length_cons]; omega

def ending (size : Nat) : List Insn :=
  [.lit (if size < 256 then 1 else 2) size,.lit 1 28,.op 0xfd]

private theorem footer {n : Nat} (p : Reached c i e s cap ⟨pc,xs,mem⟩ t)
    (ok : sees c pc (ending n) = true)
    (eq : mem.length = 28+n) (lim : xs.length ≤ 1022) :
    Finished c i e s (cap+6) true (mem.drop 28) s := by
  let w := if n < 256 then 1 else 2
  change sees c pc [.lit w n,.lit 1 28,.op 0xfd] = true at ok
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,av⟩,⟨b,bv⟩,f,_⟩ := ok
  have prefixPath : Path c i ⟨pc,xs,mem⟩ 6 ⟨pc+1+w+2,28::n::xs,mem⟩ := by
    refine Path.first (g := 3) (b := ⟨pc+1+w,n::xs,mem⟩) ?_ (by simp;omega) ?_
    · have hw : w = 1 ∨ w = 2 := by unfold w; split <;> simp
      generalize w = v at *
      rcases hw with rfl|rfl
      · exact Proof.Steps.push1 a av
      · simp only [step,a]; rw [← av]; rfl
    exact .cons (Proof.Steps.push1 b bv) (by simp;omega) (.refl _)
  refine (p.fixed (Storage.Path.ofPure prefixPath)).halt (Storage.step_halt ?_) (Nat.le_refl _)
  simp only [step,f]
  have len : (mem.drop 28).length = n := by simp [eq]
  have whole : (mem.drop 28).take n = mem.drop 28 := by rw [← len,List.take_length]
  change Action.halt (expand mem 28 n) true (slice mem 28 n) = _
  simp [expand,eq,slice,whole,len]

def errorBlock (c : Bytes) (pc tag arity : Nat) :=
  sees c pc [.lit 4 tag] &&
  sees c (pc+5) (wordStores (arity+1)) &&
  sees c (pc+5+2*(arity+1)) (ending (4+32*arity))

def typedCost (arity : Nat) := 3 + packCost 0 (arity+1) + 6

theorem typedCosted {m : DSL.Method} {errors : List DSL.ErrorDef}
    (err : DSL.ErrorDef) (args tail : List Nat)
    (p : Reached c i e s cap ⟨pc,args ++ tail,[]⟩ t)
    (block : errorBlock c pc (errorTag err) args.length = true)
    (declared : err ∈ errors) (arity : err.inputs.length = args.length)
    (room : args.length + tail.length ≤ 1022) :
    Settles c i e s m (.failure (.typed err.name args)) s errors ∧
    Finished c i e s (cap + typedCost args.length) true (payload err args) s := by
  simp only [errorBlock,Bool.and_eq_true] at block
  obtain ⟨⟨tag,argsOk⟩,endOk⟩ := block
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at tag
  obtain ⟨⟨a,v⟩,_⟩ := tag
  have q := tick p 3 (pc+5) (errorTag err :: (args ++ tail)) (Proof.Steps.push4 a v)
    (by simp;omega)
  have r := packCosted (xs := tail) (errorTag err :: args) q argsOk rfl (by simp;omega)
  simp only [List.nil_append,List.length_cons,List.flatMap_cons] at r
  have f := footer r endOk (by rw [List.length_append,write_length,sizeWords];omega) (by omega)
  have drop (n) (bs : Bytes) : (write 32 n ++ bs).drop 28 = write 4 n ++ bs := by rfl
  rw [drop] at f
  refine ⟨⟨rfl,err.inputs,_,declared,arity,f⟩,?_⟩
  simpa only [typedCost, payload, List.length_nil, Nat.add_assoc, Nat.zero_add] using f

theorem typed {m : DSL.Method} {errors : List DSL.ErrorDef}
    (err : DSL.ErrorDef) (args tail : List Nat)
    (p : Reached c i e s cap ⟨pc,args ++ tail,[]⟩ t)
    (block : errorBlock c pc (errorTag err) args.length = true)
    (declared : err ∈ errors) (arity : err.inputs.length = args.length)
    (room : args.length + tail.length ≤ 1022) :
    Settles c i e s m (.failure (.typed err.name args)) s errors :=
  (typedCosted (m := m) err args tail p block declared arity room).1

end FormalEVM.IR.Auto
