import FormalEVM.IR.Auto.WP
import FormalEVM.IR.Encoding
import FormalEVM.World.LocalCreateStorage

/-! Byte-checked read-only continuation of any pure prefix leaving a slot on
    the stack and memory empty. This includes the compact MSIZE encoding and
    a shared return block reached via PUSH1 or PUSH2 and JUMP. -/
namespace FormalEVM.IR.Auto.ReadWord
open EVM

private def encoding (code : Bytes) (pc : Nat) : Region.Encoding :=
  ⟨false, (code[pc]?.getD 0).toNat == 0x60⟩

private def shared (code : Bytes) (pc : Nat) : Bool :=
  let w := (encoding code pc).jump
  let dst := read w (code.drop (pc+1))
  Region.sees code pc [.lit w dst, .op 0x56] && decide (dst ∈ jumpdests code) &&
    Region.sees code dst [.op 0x5b] && wordReturn code (dst+1)

/-- PC denotes the SLOAD. A shared block must start at a genuine JUMPDEST. -/
def checked (code : Bytes) (pc : Nat) : Bool :=
  decide ((code[pc]?.getD 0).toNat = 0x54) &&
    (WP.shortReply code (pc+1) || wordReturn code (pc+1) || shared code (pc+1))

/-- Exact gas after SLOAD, including expansion for the first memory word. -/
def fee (code : Bytes) (pc : Nat) : Nat :=
  if WP.shortReply code (pc+1) then 12 else if wordReturn code (pc+1) then 13 else 25

variable {code : Bytes} {pc key cost : Nat} {i : Input}

private def Returns (code : Bytes) (i : Input) (pc x gas : Nat) : Prop :=
  ∃ a, Path code i ⟨pc,[x],[]⟩ gas a ∧ step code i a = .halt 0 false (write 32 x)

private theorem compact (x : Nat) (ok : WP.shortReply code pc = true) :
    Returns code i pc x 12 := by
  obtain ⟨zero,store,ret,last⟩ := WP.shortSteps (i := i) x ok
  refine ⟨⟨pc+4,[0,32],write 32 x⟩,?_,?_⟩
  · refine Path.first (g := 2) (b := ⟨pc+1,[0,x],[]⟩) ?_ (by simp) ?_
    · simp only [step,zero]
    refine Path.first (g := 6) (b := ⟨pc+2,[],write 32 x⟩) ?_ (by simp) last
    simp only [step,store]
    change Action.next 6 ⟨pc+2,[],put [] 0 (write 32 x)⟩ = _
    simp [put,slice]
  · simp only [step,ret]
    change Action.halt (expand (write 32 x) 0 32) false (write 32 x) = _
    simp [expand,memCost,words]

private theorem jump (x : Nat) (ok : shared code pc = true) : Returns code i pc x 25 := by
  simp only [shared,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  obtain ⟨⟨⟨⟨op,branch⟩,dest⟩,label⟩,ok⟩ := ok
  obtain ⟨tail,stop⟩ := Region.sendWithTail (i := i) (tail := []) (v := x) (by simp) ok
  refine ⟨_,?_,stop⟩
  refine Path.first ((encoding code pc).pushJump op rfl) (by simp) ?_
  refine (Checked.jump (xs := [x]) (by simp) branch dest).trans (extra := 14) ?_
  refine Path.first (g := 1) ?_ (by simp) tail
  simp only [step,label]

theorem path (pre : Path code i {} cost ⟨pc,[key],[]⟩) (h : checked code pc = true)
    (e : Storage.Env) (s : Storage.State) :
    ∃ a, Storage.Plain code i e {} s (cost + fee code pc + Storage.sloadCost (s.warm key))
      a (s.touch key) ∧ step code i a = .halt 0 false (write 32 (s.current key)) := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  obtain ⟨op,reply⟩ := h
  have returns : Returns code i (pc+1) (s.current key) (fee code pc) := by
    unfold fee
    split
    · exact compact _ (by assumption)
    next long =>
      split
      next direct =>
        exact ⟨_, Region.sendWithTail (tail := []) (by simp) direct⟩
      next indirect => exact jump _ (reply.resolve_left fun p => p.elim long indirect)
  obtain ⟨a,tail,stop⟩ := returns
  refine ⟨a,?_,stop⟩
  rw [Nat.add_right_comm]
  exact Storage.join (Storage.join (Storage.Path.ofPure pre) (Region.load op (by simp)))
    (Storage.Path.ofPure tail)

open World.Execution

def result (j : State) (f : World.Frame) (key base : Nat) : Outcome :=
  let cost := base + Storage.sloadCost (j.warmSlot f.owner key)
  if f.gas < cost then ⟨j,.exception,0,[]⟩ else
    ⟨patch j f.owner ((project j f.owner).touch key),
     .returned (write 32 (j.ledger.state.current f.owner key)),f.gas-cost,[]⟩

@[simp] theorem ledger (j : State) (f : World.Frame) (key base : Nat) :
    (result j f key base).pending.ledger = j.ledger := by
  unfold result
  dsimp only
  split
  · rfl
  · exact congrArg (·.ledger) (patch_project j f.owner)

theorem run {j : State} {f : World.Frame}
    (pre : EVM.Path code (World.Pure.input f) {} cost ⟨pc,[key],[]⟩)
    (h : checked code pc = true) (img : j.ledger.code f.codeAt = code)
    (native : World.Calls.precompile f.codeAt = false) :
    LocalCreate.run j f = some (result j f key (cost + fee code pc)) := by
  obtain ⟨_,route,stop⟩ := path pre h (context j f) (project j f.owner)
  exact LocalCreate.run_return route stop img native

end FormalEVM.IR.Auto.ReadWord
