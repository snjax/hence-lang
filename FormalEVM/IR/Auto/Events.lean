import FormalEVM.IR.Auto.Payload

/-! Reusable checker for an arbitrary sequence of non-anonymous ABI logs.
    Payloads occupy adjacent aligned words. An event with only topics
    does not allocate memory, including when another payload precedes it. -/
namespace FormalEVM.IR.Auto
open EVM Region
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

variable {c : Bytes} {i : Input} {e : Storage.Env} {s t : Storage.State}
  {pc cap off n : Nat} {xs : List Nat} {mem : Bytes}

def logOne (t : Storage.State) (e : Storage.Env) (item : Occurrence) : Storage.State :=
  {t with logs := t.logs ++ [encodeLog e.self item]}

theorem Preserves.log {l : Layout} {item : Occurrence}
    (h : Preserves l s t) : Preserves l s (logOne t e item) := h

def width (n : Nat) := if n = 0 then 0 else if n < 256 then 1 else 2

private theorem small {v : Nat} (op : (c[pc]?.getD 0).toNat = 95+width v)
    (arg : read (width v) (c.drop (pc+1)) = v) :
    step c i ⟨pc,xs,mem⟩ = .next (if v = 0 then 2 else 3) ⟨pc+1+width v,v::xs,mem⟩ := by
  unfold width at *
  by_cases z : v = 0
  · subst v
    simp only [ite_true] at op ⊢
    simp only [step,op]
  simp only [z,ite_false] at op arg ⊢
  by_cases lt : v < 256 <;> simp only [lt,ite_true,ite_false] at arg op ⊢ <;> simp only [step,op] <;> rw [← arg] <;> rfl

def part (n off : Nat) : List Insn := [.lit (width n) n,.lit (width off) off]
def shifted (pc n off : Nat) := pc+1+width n+1+width off

def sizesCost (n off : Nat) := (if n = 0 then 2 else 3) + (if off = 0 then 2 else 3)

private theorem sizes (p : Reached c i e s cap ⟨pc,xs,mem⟩ t)
    (ok : sees c pc (part n off) = true) (room : xs.length ≤ 1022) :
    Reached c i e s (cap + sizesCost n off) ⟨shifted pc n off,off::n::xs,mem⟩ t := by
  simp only [part,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,av⟩,⟨b,bv⟩,_⟩ := ok
  have h : Path c i ⟨pc,xs,mem⟩ ((if n = 0 then 2 else 3) + ((if off = 0 then 2 else 3) + 0))
      ⟨shifted pc n off,off::n::xs,mem⟩ := by
    refine .cons (small a av) (by simp;split <;> omega) ?_
    exact .cons (small b bv) (by simp;split <;> omega) (.refl _)
  exact p.fixed (Storage.Path.ofPure h)

private theorem opLog (topics : List Nat) (limit : topics.length ≤ 4)
    (op : (c[pc]?.getD 0).toNat = 160+topics.length) (f : Frame) (fp : f.pc = pc) :
    Storage.step c i e f t = Storage.extra (160+topics.length) e f t := by
  have : topics.length = 0 ∨ topics.length = 1 ∨ topics.length = 2 ∨
      topics.length = 3 ∨ topics.length = 4 := by omega
  rcases this with h|h|h|h|h <;> simp only [Storage.step,step,fp,op,h] <;> rfl

private theorem extraLog {topics : List Nat} {data : Bytes}
    (limit : topics.length ≤ 4)
    (p : Reached c i e s cap ⟨pc,mem.length::data.length::(topics ++ xs),mem ++ data⟩ t)
    (op : (c[pc]?.getD 0).toNat = 160+topics.length) (room : xs.length ≤ 1022) :
    (e.static = true → ∀ gas, Storage.run c i e gas s = (.exception,s)) ∧
    (e.static = false → Reached c i e s (cap + (375+375*topics.length+8*data.length))
      ⟨pc+1,xs,mem ++ data⟩
      {t with logs := t.logs ++ [⟨e.self,topics,data⟩]}) := by
  have extra := opLog (c := c) (i := i) (t := t) (e := e) topics limit op
    ⟨pc,mem.length::data.length::(topics ++ xs),mem ++ data⟩ rfl
  constructor
  · intro static
    apply p.fail
    rw [extra,Nat.add_comm 160]
    simp [Storage.extra,static,show 160 ≤ topics.length + 160 by omega,show topics.length + 160 ≤ 164 by omega]
  intro rw
  refine p.fixed (Storage.one (g := 375+375*topics.length+8*data.length)
    ?_ (by simp; omega))
  rw [extra,Nat.add_comm 160]
  simp [Storage.extra,rw,show 160 ≤ topics.length + 160 by omega,show topics.length + 160 ≤ 164 by omega,
    slice,Storage.extend,expand]

def eventBlock (c : Bytes) (pc off tag words indexed : Nat) :=
  sees c pc (wordStores words) &&
  sees c (pc+2*words) [.lit 32 tag] &&
  sees c (pc+2*words+33) (part (32*words) off) &&
  sees c (shifted (pc+2*words+33) (32*words) off) [.op (161+indexed)]

def afterEvent (pc off words : Nat) := shifted (pc+2*words+33) (32*words) off + 1

/-- Cost of appending the non-indexed fields, pushing the signature and
    payload range, and logging the signature plus all indexed fields. -/
def recordCost (off words indexed : Nat) :=
  packCost off words + 3 + sizesCost (32*words) off + (375 + 375*(indexed+1) + 8*(32*words))

theorem recordCosted (item : Occurrence) (tail : List Nat)
    (p : Reached c i e s cap ⟨pc,fields false item ++ (fields true item ++ tail),mem⟩ t)
    (block : eventBlock c pc off (eventTag item.event) (fields false item).length
      (fields true item).length = true)
    (size : mem.length = off) (aligned : off % 32 = 0)
    (room : (fields false item).length + (fields true item).length + tail.length ≤ 1021)
    (limit : (fields true item).length ≤ 3) :
    (e.static = true → ∀ gas, Storage.run c i e gas s = (.exception,s)) ∧
    (e.static = false → Reached c i e s
      (cap + recordCost off (fields false item).length (fields true item).length)
      ⟨afterEvent pc off (fields false item).length,tail,mem ++ (fields false item).flatMap (write 32)⟩
      (logOne t e item)) := by
  simp only [eventBlock,Bool.and_eq_true] at block
  obtain ⟨⟨⟨a,b⟩,d⟩,f⟩ := block
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at b f
  obtain ⟨⟨op,arg⟩,_⟩ := b
  have q := packCosted (fields false item) p a (by omega) (by simp;omega)
  rw [size] at q
  have h : Path c i
      ⟨pc+2*(fields false item).length,fields true item ++ tail,
        mem ++ (fields false item).flatMap (write 32)⟩ 3
      ⟨pc+2*(fields false item).length+33,eventTag item.event :: (fields true item ++ tail),
        mem ++ (fields false item).flatMap (write 32)⟩ := by
    refine .cons (g := 3) ?_ (by simp;omega) (.refl _)
    simp only [step,op]
    rw [← arg]
    rfl
  have r := sizes (q.fixed (Storage.Path.ofPure h)) d (by simp;omega)
  have result := extraLog (topics := eventTag item.event :: fields true item) (mem := mem)
    (data := (fields false item).flatMap (write 32)) (xs := tail) (by simp;omega)
    (by rw [size,sizeWords]; exact r) (by
      rw [List.length_cons,show 160+((fields true item).length+1) = 161+(fields true item).length by omega]
      exact f.1) (by omega)
  simpa only [recordCost, afterEvent, logOne, encodeLog, List.length_cons, sizeWords,
    Nat.add_assoc] using result

theorem record (item : Occurrence) (tail : List Nat)
    (p : Reached c i e s cap ⟨pc,fields false item ++ (fields true item ++ tail),mem⟩ t)
    (block : eventBlock c pc off (eventTag item.event) (fields false item).length
      (fields true item).length = true)
    (size : mem.length = off) (aligned : off % 32 = 0)
    (room : (fields false item).length + (fields true item).length + tail.length ≤ 1021)
    (limit : (fields true item).length ≤ 3) :
    (e.static = true → ∀ gas, Storage.run c i e gas s = (.exception,s)) ∧
    (e.static = false → ∃ k, Reached c i e s k
      ⟨afterEvent pc off (fields false item).length,tail,mem ++ (fields false item).flatMap (write 32)⟩
      (logOne t e item)) := by
  have q := recordCosted item tail p block size aligned room limit
  exact ⟨q.1, fun h => ⟨_, q.2 h⟩⟩

def eventReturn (c : Bytes) (pc off : Nat) :=
  sees c pc (wordStores 1) && sees c (pc+2) (part 32 off) &&
  sees c (shifted (pc+2) 32 off) [.op 0xf3]

def answerLoggedCost (off : Nat) := packCost off 1 + sizesCost 32 off

theorem answerLoggedCosted (p : Reached c i e s cap ⟨pc,n::xs,mem⟩ t)
    (ok : eventReturn c pc off = true) (size : mem.length = off) (aligned : off % 32 = 0)
    (room : xs.length ≤ 1022) :
    Finished c i e s (cap + answerLoggedCost off) false (write 32 n) t := by
  simp only [eventReturn,Bool.and_eq_true] at ok
  obtain ⟨⟨a,b⟩,f⟩ := ok
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at f
  have q := packCosted (xs := xs) [n] p a (by omega) (by simp;omega)
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_cons,List.length_nil] at q
  rw [size] at q
  have r := sizes q b room
  refine r.halt (Storage.step_halt (g := 0) ?_) (Nat.le_of_eq (Nat.add_assoc _ _ _))
  simp only [step,f.1]
  change Action.halt (expand (mem ++ write 32 n) off 32) false (slice (mem ++ write 32 n) off 32) = _
  rw [← size]
  simp [expand,slice]
  exact List.take_of_length_le (by simp)

theorem answerLogged (p : Reached c i e s cap ⟨pc,n::xs,mem⟩ t)
    (ok : eventReturn c pc off = true) (size : mem.length = off) (aligned : off % 32 = 0)
    (room : xs.length ≤ 1022) :
    ∃ k, Finished c i e s k false (write 32 n) t :=
  ⟨_, answerLoggedCosted p ok size aligned room⟩

end FormalEVM.IR.Auto
