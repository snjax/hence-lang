import FormalEVM.Proof.OracleClient
import FormalEVM.World.StaticRead

namespace FormalEVM.Proof.StaticForward
open World World.Execution LibraryClient
open StaticRead (fee grant)
set_option maxHeartbeats 720000
set_option maxRecDepth 9000

def widths (n : Nat) : Widths :=
  ⟨UInt8.ofNat (4+32*n),UInt8.ofNat (max 32 (4+32*n))⟩

def code (n sig : Nat) (a : Address) : Bytes := sized (widths n) true sig a

def remote (n : Nat) (a : Address) (j : State) (f : Frame) : Call :=
  StaticRead.ticket (probe (widths n) j f a) a (f.data.take (4+32*n)) []

def Requested (n sig : Nat) (a : Address) (j : State) (f : Frame) :=
  let p := probe (widths n) j f a
  allowed (widths n) sig (Pure.input f) ∧ setup (widths n) ≤ f.gas ∧
    fee p a ≤ p.env.gas ∧ j.depth + 1 ≤ 1024

/-- Independent of the client instruction pointer, memory and stack. -/
def afterChild (n : Nat) (a : Address) (j : State) (f : Frame) (b : Outcome) : Outcome :=
  let t := remote n a j f
  let p := probe (widths n) j f a
  let left := p.env.gas - fee p a - t.child.gas + b.gasLeft
  let post := {b.finish (j.touch a) with depth := j.depth}
  let seen := ⟨.staticCall,t.child,b.exit,b.gasLeft⟩ :: b.observed
  OracleClient.finish j post left b.exit.success (Calls.data b.exit) seen

/-- A depth refusal charges the access but creates no frame. Every
    unsupported external step propagates as none, never as a revert. -/
def result (n sig : Nat) (a : Address) (j : State) (f : Frame) (child : Option Outcome) :
    Option Outcome :=
  if allowed (widths n) sig (Pure.input f) then
    let p := probe (widths n) j f a
    if f.gas < setup (widths n) ∨ p.env.gas < fee p a then some ⟨j,.exception,0,[]⟩
    else if j.depth+1 > 1024 then some (refuse j (p.env.gas - fee p a) 29 [])
    else child.map (afterChild n a j f)
  else some (refuse j f.gas 51 [])

def body (n : Nat) (a : Address) (j : State) (f : Frame) :=
  let t := remote n a j f
  run t.entry t.child

variable {n sig : Nat} {a : Address} {j : State} {f : Frame}

theorem wireSize (small : n ≤ 7) : (widths n).wire.toNat = 4+32*n := by
  simp only [widths,UInt8.toNat_ofNat']
  omega

theorem bufferSize (small : n ≤ 7) : (widths n).buffer.toNat = max 32 (4+32*n) := by
  simp only [widths,UInt8.toNat_ofNat']
  omega

private theorem mem (d : Bytes) (k : Nat) (len : k ≤ d.length) :
    let m := EVM.put [] 0 (EVM.slice d 0 (max 32 k))
    m.take k = d.take k ∧ 32 ≤ m.length := by
  let bs := EVM.slice d 0 (max 32 k)
  have size : bs.length = max 32 k := by
    simp only [bs,EVM.slice,List.length_append,List.length_replicate,List.length_take,List.drop_zero]
    omega
  have ne : bs.isEmpty = false := List.isEmpty_eq_false_iff.mpr (by
    intro h; rw [h,List.length_nil] at size; omega)
  have eq : EVM.put [] 0 bs = bs := by simp [EVM.put,ne,EVM.slice]
  change (EVM.put [] 0 bs).take k = _ ∧ _ ≤ (EVM.put [] 0 bs).length
  rw [eq,size]
  refine ⟨?_,Nat.le_max_left ..⟩
  unfold bs
  rw [EVM.slice,List.drop_zero,
    List.take_append_of_le_length (by rw [List.length_take]; omega),List.take_take,
    Nat.min_eq_left (Nat.le_max_right ..)]

theorem site (small : n ≤ 7) (accepted : allowed (widths n) sig (Pure.input f))
    (installed : j.ledger.code f.codeAt = code n sig a) :
    StaticRead.Site (probe (widths n) j f a) a (f.data.take (4+32*n)) [] := by
  let p := probe (widths n) j f a
  have img : image p = code n sig a := installed
  have fits : (widths n).wire.toNat ≤ f.data.length := accepted.1.2
  rw [wireSize small] at fits
  have size : (f.data.take (4+32*n)).length = 4+32*n := by
    rw [List.length_take,Nat.min_eq_left fits]
  have layout := mem f.data _ fits
  rw [←bufferSize small] at layout
  refine ⟨?_,?_,?_,?_,layout.2,by decide⟩
  · change opcode p = _
    rw [opcode,img]
    rfl
  · change (image p)[p.cpu.pc+1]? = _
    rw [img]
    rfl
  · rw [size,←wireSize small]
    rfl
  · rw [size]
    exact layout.1

theorem exactRun (small : n ≤ 7) (bound : sig < 2^32) (native : Calls.precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code n sig a) :
    run j f = result n sig a j f (body n a j f) := by
  rw [run,native]
  change eval j (start j f) = _
  unfold result
  split
  next hit =>
    let p := probe (widths n) j f a
    let args := f.data.take (4+32*n)
    have path := probePath (guarded := true) bound hit installed
    have call := site small hit installed
    dsimp only
    split
    next short =>
      by_cases low : f.gas < setup (widths n)
      · exact path.low low j
      rw [path.paid (Nat.le_of_not_lt low)]
      exact call.low (short.resolve_left low) j
    next funded =>
      have setupPaid := Nat.le_of_not_lt (not_or.mp funded).1
      have paid := Nat.le_of_not_lt (not_or.mp funded).2
      rw [path.paid setupPaid]
      split
      next deep =>
        rw [call.refusal paid deep]
        exact OracleClient.resultSized (p := StaticRead.declined p a [])
          (m := StaticRead.buffer p) (data := []) (ok := false)
          (w := widths n) (sig := sig) (a := a) installed rfl rfl
      next depth =>
        rw [call.entered paid (Nat.le_of_not_lt depth)]
        change (body n a j f).bind _ = _
        cases child : body n a j f with
        | none => rfl
        | some b =>
          have ran : run (StaticRead.entry p a) (StaticRead.child p a args) = some b := child
          have loaded : image (StaticRead.finish p a args [] b) = sized (widths n) true sig a :=
            (StaticRead.image_eq ran []).trans installed
          exact OracleClient.resultSized (m := StaticRead.buffer p)
            (data := Calls.data b.exit) (ok := b.exit.success) loaded rfl rfl
  next bad => exact sizedInvalid bound bad installed

theorem unsupported :
    result n sig a j f (body n a j f) = none ↔
    Requested n sig a j f ∧ body n a j f = none := by
  unfold result Requested
  dsimp only
  split
  next hit =>
    simp only [hit,true_and]
    split
    next low => simp; omega
    next enough =>
      split
      next deep => simp; omega
      next depth =>
        simp only [Nat.le_of_not_lt (not_or.mp enough).1,Nat.le_of_not_lt (not_or.mp enough).2,
          Nat.le_of_not_lt depth,true_and,Option.map_eq_none_iff]
  next bad => simp [bad]

end FormalEVM.Proof.StaticForward
