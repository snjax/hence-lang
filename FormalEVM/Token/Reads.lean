import FormalEVM.Token.Table
import FormalEVM.EVM.Storage

namespace FormalEVM.Token
open EVM
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

/-- The concrete Solidity-compatible layout. No injectivity assumption. -/
def mapSlot (key root : Nat) := keccak (write 32 key ++ write 32 root)
def balanceSlot (owner : Nat) := mapSlot owner 0
def allowanceRoot (owner : Nat) := mapSlot owner 1
def allowanceSlot (owner spender : Nat) := mapSlot spender (allowanceRoot owner)

def readEnd (value root : Nat) : Frame := ⟨230,[0,32],write 32 value ++ write 32 root⟩

theorem readHalt (i : Input) (e : Storage.Env) (s : Storage.State) (value root : Nat) :
    Storage.step code i e (readEnd value root) s = .halt 0 false (write 32 value) := by
  apply Storage.step_halt
  change Action.halt (expand (write 32 value ++ write 32 root) 0 32) false
    (write 32 value) = _
  rw [expand, List.length_append, write_length, write_length]
  rfl

private theorem single {i : Input} {e : Storage.Env} {a b : Frame} {s t : Storage.State} {g : Nat}
    (h : Storage.step code i e a s = .next g 0 b t)
    (l : 0 < g ∧ b.stack.length ≤ 1024) :
    Storage.Path code i e a s g g b t := by
  simpa only [Nat.add_zero, Nat.zero_max] using Storage.Path.cons h l (.refl b t)

private theorem seq {i : Input} {e : Storage.Env} {a b c : Frame}
    {s t u : Storage.State} {g j : Nat}
    (p : Storage.Path code i e a s g g b t)
    (q : Storage.Path code i e b t j j c u) :
    Storage.Path code i e a s (g+j) (g+j) c u := by
  simpa only [Nat.max_eq_right (Nat.le_add_right g j)] using p.trans q

private theorem returnPath (i : Input) (value low high : Nat) :
    Path code i ⟨225,[value],write 32 low ++ write 32 high⟩ 10 (readEnd value high) := by
  let m := write 32 low ++ write 32 high
  let m' := write 32 value ++ write 32 high
  refine Path.first (g := 2) (b := ⟨226,[0,value],m⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨227,[],m'⟩) ?_ (by simp) ?_
  · change Action.next (3+expand m 0 32) ⟨227,[],m'⟩ = _
    rw [expand,show m.length = 64 by rfl]
    rfl
  refine Path.first (g := 3) (b := ⟨229,[32],m'⟩) rfl (by simp) ?_
  refine Path.first (g := 2) (b := readEnd value high) rfl (by simp [readEnd]) ?_
  exact .refl _

private theorem loadPath (i : Input) (e : Storage.Env) (s : Storage.State) (key low high : Nat) :
    let g := Storage.sloadCost (s.warm key)
    Storage.Path code i e ⟨224,[key],write 32 low ++ write 32 high⟩ s (g+10) (g+10)
      (readEnd (s.current key) high) (s.touch key) := by
  refine seq (single ?_ ?_) (Storage.Path.ofPure (returnPath i (s.current key) low high))
  · rfl
  · simp [Storage.sloadCost]; split <;> decide

private theorem startHash (i : Input) (m : Bytes) :
    Path code i ⟨219,[],m⟩ 6 ⟨223,[0,64],m⟩ := by
  refine Path.first (g := 1) (b := ⟨220,[],m⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨222,[64],m⟩) rfl (by simp) ?_
  refine Path.first (g := 2) (b := ⟨223,[0,64],m⟩) rfl (by simp) ?_
  exact .refl _

private theorem hashPath (i : Input) (e : Storage.Env) (s : Storage.State) (m : Bytes) :
    let g := 6 + (42 + expand m 0 64)
    Storage.Path code i e ⟨219,[],m⟩ s g g
      ⟨224,[keccak (slice m 0 64)],Storage.extend m 0 64⟩ s := by
  refine seq (Storage.Path.ofPure (startHash i m)) (single rfl ?_)
  constructor
  · omega
  · simp

theorem balanceOfPath (i : Input) (e : Storage.Env) (s : Storage.State) (owner : Nat) :
    let key := balanceSlot owner
    let g := 61 + Storage.sloadCost (s.warm key)
    Storage.Path code i e ⟨219,[],put [] 0 (write 32 owner)⟩ s g g
      (readEnd (s.current key) 0) (s.touch key) := by
  let m := put [] 0 (write 32 owner)
  have h : Storage.Path code i e ⟨219,[],m⟩ s 51 51
      ⟨224,[balanceSlot owner],write 32 owner ++ write 32 0⟩ s := by
    have p := hashPath i e s m
    dsimp only at p
    rw [expand,show m.length = 32 by rfl] at p
    exact p
  dsimp only
  rw [show 61 + Storage.sloadCost (s.warm (balanceSlot owner)) =
    51 + (Storage.sloadCost (s.warm (balanceSlot owner)) + 10) by omega]
  exact seq h (loadPath i e s (balanceSlot owner) owner 0)

private theorem rootStart (i : Input) (owner : Nat) :
    Path code i ⟨169,[],put [] 0 (write 32 owner)⟩ 17
      ⟨177,[0,64],write 32 owner ++ write 32 1⟩ := by
  let m := put [] 0 (write 32 owner)
  let m' := write 32 owner ++ write 32 1
  refine Path.first (g := 3) (b := ⟨171,[1],m⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨173,[32,1],m⟩) rfl (by simp) ?_
  refine Path.first (g := 6) (b := ⟨174,[],m'⟩) ?_ (by simp) ?_
  · change Action.next (3+expand m 32 32) ⟨174,[],m'⟩ = _
    rw [expand,show m.length = 32 by rfl]
    rfl
  refine Path.first (g := 3) (b := ⟨176,[64],m'⟩) rfl (by simp) ?_
  refine Path.first (g := 2) (b := ⟨177,[0,64],m'⟩) rfl (by simp) ?_
  exact .refl _

private theorem rootEnd (i : Input) (owner root : Nat) :
    Path code i ⟨178,[root],write 32 owner ++ write 32 1⟩ 28
      ⟨219,[],write 32 (read 32 (i.data.drop 36)) ++ write 32 root⟩ := by
  let spender := read 32 (i.data.drop 36)
  let m := write 32 owner ++ write 32 1
  let m' := write 32 owner ++ write 32 root
  let m'' := write 32 spender ++ write 32 root
  refine Path.first (g := 3) (b := ⟨180,[32,root],m⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨181,[],m'⟩) ?_ (by simp) ?_
  · change Action.next (3+expand m 32 32) ⟨181,[],m'⟩ = _
    rw [expand,show m.length = 64 by rfl]
    rfl
  refine Path.first (g := 3) (b := ⟨183,[36],m'⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨184,[spender],m'⟩) rfl (by simp) ?_
  refine Path.first (g := 2) (b := ⟨185,[0,spender],m'⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨186,[],m''⟩) ?_ (by simp) ?_
  · change Action.next (3+expand m' 0 32) ⟨186,[],m''⟩ = _
    rw [expand,show m'.length = 64 by rfl]
    rfl
  refine Path.first (g := 3) (b := ⟨188,[219],m''⟩) rfl (by simp) ?_
  refine Path.first (g := 8) (b := ⟨219,[],m''⟩) ?_ (by simp) (.refl _)
  have dest : 219 ∈ jumpdests code := by rw [destinations]; decide
  change (if 219 ∈ jumpdests code then Action.next 8 ⟨219,[],m''⟩ else .exception) = _
  rw [ite_eq_left dest]

theorem allowancePath (i : Input) (e : Storage.Env) (s : Storage.State) (owner : Nat) :
    let key := allowanceSlot owner (read 32 (i.data.drop 36))
    let g := 145 + Storage.sloadCost (s.warm key)
    Storage.Path code i e ⟨169,[],put [] 0 (write 32 owner)⟩ s g g
      (readEnd (s.current key) (allowanceRoot owner)) (s.touch key) := by
  let spender := read 32 (i.data.drop 36)
  let root := allowanceRoot owner
  let key := allowanceSlot owner spender
  let m := write 32 owner ++ write 32 1
  let m' := write 32 spender ++ write 32 root
  have first : Storage.Path code i e ⟨177,[0,64],m⟩ s 42 42 ⟨178,[root],m⟩ s :=
    by
      refine single ?_ (by simp)
      change Storage.Action.next (42+expand m 0 64) 0 ⟨178,[root],m⟩ s = _
      rw [expand,show m.length = 64 by rfl]
      rfl
  have second : Storage.Path code i e ⟨219,[],m'⟩ s 48 48 ⟨224,[key],m'⟩ s :=
    by
      have p := hashPath i e s m'
      dsimp only at p
      rw [expand,show m'.length = 64 by rfl] at p
      exact p
  have p := seq (seq (seq (Storage.Path.ofPure (rootStart i owner)) first)
    (Storage.Path.ofPure (rootEnd i owner root))) second
  dsimp only
  rw [show 145 + Storage.sloadCost (s.warm (allowanceSlot owner (read 32 (i.data.drop 36)))) =
    (17+42+28+48) + (Storage.sloadCost (s.warm key) + 10) by unfold key spender; omega]
  exact seq p (loadPath i e s key spender root)

end FormalEVM.Token
