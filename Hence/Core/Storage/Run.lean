import Hence.Core.Storage.Oracle
import Hence.World.Creation
import Hence.World.Series
import Hence.World.Fuel
import Hence.World.ExecutionHistory

/-! Real executions as games against the hash.

`follow` replays `Execution.drive` and asks the oracle exactly where the
bytecode of any account executes KECCAK256. `eval` returns the execution under
the given hash, so nothing here has to be trusted. An adaptive caller who also
hashes offline is a `Player`. -/
namespace Hence.Core.Storage
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution

/-- The bytes hashed by the next instruction. -/
def question (p : Process) : Option Bytes :=
  match ((image p)[p.cpu.pc]?.getD 0).toNat, p.cpu.stack with
  | 0x20, off::n::_ => some (EVM.slice p.cpu.memory off n)
  | _, _ => none

theorem extra_congr {H K : Hash} {op e f s}
    (h : ∀ off n rest, op = 0x20 → f.stack = off::n::rest →
      H.word (EVM.slice f.memory off n) = K.word (EVM.slice f.memory off n)) :
    EVM.Storage.extra (H := H) op e f s = EVM.Storage.extra (H := K) op e f s := by
  unfold EVM.Storage.extra
  dsimp only
  split <;> first
    | rfl
    | next eq => rw [h _ _ _ rfl eq]

/-- One instruction consults the hash at most at its own question. -/
theorem step_congr {H K : Hash} {p : Process}
    (h : ∀ b, question p = some b → H.word b = K.word b) : step (H := H) p = step (H := K) p := by
  unfold step EVM.Storage.step
  cases EVM.step (image p) (Pure.input p.env) p.cpu <;> try rfl
  simp only
  rw [extra_congr (H := H) (K := K)]
  intro off n rest op stk
  exact h _ (by simp only [question,op,stk])

/-- A hash that gives the same answer to everything. -/
@[instance_reducible] def answer (v : Nat) : Hash := ⟨fun _ => v % modulus,fun _ => Nat.mod_lt _ (by decide)⟩

/-- The next instruction, asking first if it hashes. -/
def move (p : Process) : Game Action :=
  match question p with
  | none => .done (step (H := Hash.keccak) p)
  | some b => .ask b fun v => .done (step (H := answer v) p)

theorem move_eval (H : Hash) (p : Process) : (move p).eval H = step (H := H) p := by
  unfold move
  split
  · next none => exact step_congr fun b hb => by rw [none] at hb; contradiction
  · next b some =>
      exact step_congr fun c hc => by
        rw [some] at hc
        cases hc
        exact Nat.mod_eq_of_lt (H.lt b)

theorem move_asked (H : Hash) (p : Process) : (move p).asked H = (question p).toList := by
  unfold move
  split <;> simp_all [Game.asked]

def follow (entry : State) : Nat → Process → Game (Option Outcome)
  | 0, _ => .done none
  | fuel+1, p => (move p).bind fun
    | .next q => follow entry fuel q
    | .enter t =>
      if precompile t.child.codeAt then .done none else
        (follow t.entry fuel (start t.entry t.child)).bind fun
          | none => .done none
          | some a => follow entry fuel (resume t a)
    | .halt e left => .done (some (close entry p e left))
    | .unsupported => .done none

theorem follow_eval (H : Hash) (entry : State) (fuel : Nat) (p : Process) :
    (follow entry fuel p).eval H = drive (H := H) entry fuel p := by
  induction fuel generalizing entry p with
  | zero => rfl
  | succ n ih =>
    rw [follow,drive,Game.eval_bind,move_eval]
    cases step (H := H) p with
    | next q => exact ih _ _
    | halt e left => rfl
    | unsupported => rfl
    | enter t =>
      simp only
      split
      · rfl
      · rw [Game.eval_bind,ih]
        cases drive (H := H) t.entry n (start t.entry t.child) with
        | none => rfl
        | some a => exact ih _ _

/-- Everything hashed from here to the end, nested calls included. -/
def hashed [H : Hash] (entry : State) (p : Process) : List Bytes :=
  (follow entry (p.env.gas+1) p).asked H

section
variable [H : Hash] {entry : State} {p q : Process} {t : Call} {a : Outcome}

private theorem follow_more {n m : Nat} (le : n ≤ m) :
    ∀ b ∈ (follow entry n p).asked H, b ∈ (follow entry m p).asked H := by
  induction n generalizing entry p m with
  | zero => intro b hb; cases hb
  | succ n ih =>
    obtain ⟨m,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
    intro b hb
    rw [follow,Game.asked_bind,move_eval,List.mem_append] at hb ⊢
    refine hb.imp id fun hb => ?_
    cases act : step p <;> rw [act] at hb <;> simp only at hb ⊢
    case next => exact ih (by omega) b hb
    case halt => cases hb
    case unsupported => cases hb
    case enter t =>
      split at hb
      · cases hb
      next native =>
        rw [ite_eq_right native]
        rw [Game.asked_bind,follow_eval,List.mem_append] at hb ⊢
        rcases hb with hb | hb
        · exact .inl (ih (by omega) b hb)
        · right
          cases child : drive t.entry n (start t.entry t.child) with
          | none => rw [child] at hb; cases hb
          | some a =>
            rw [child] at hb
            rw [drive_more child (Nat.le_of_succ_le_succ le)]
            exact ih (by omega) b hb

/-- More fuel than gas changes nothing. -/
theorem follow_same {n m : Nat} (entry : State) (p : Process) (low : p.env.gas < n)
    (low' : p.env.gas < m) : (follow entry n p).asked H = (follow entry m p).asked H := by
  induction n generalizing entry p m with
  | zero => omega
  | succ n ih =>
    obtain ⟨m,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
    rw [follow,follow,Game.asked_bind,Game.asked_bind,move_eval]
    congr 1
    cases act : step p with
    | halt | unsupported => rfl
    | next q =>
      have := next_lt act
      exact ih _ _ (by omega) (by omega)
    | enter t =>
      have came := entered_step act
      have cheap := child_gas came
      dsimp only
      split
      · rfl
      rw [Game.asked_bind,Game.asked_bind,follow_eval,follow_eval,
        ih _ (start t.entry t.child) (m := m) (show t.child.gas < n by omega) (show t.child.gas < m by omega),
        drive_eq (n := n) (m := m) _ (start t.entry t.child) (show t.child.gas < n by omega)
          (show t.child.gas < m by omega)]
      congr 1
      cases ran : drive t.entry m (start t.entry t.child) with
      | none => rfl
      | some a =>
        have paid : a.gasLeft ≤ t.child.gas := drive_metered ran
        have less : (resume t a).env.gas < p.env.gas := decrease came (a := a) paid
        exact ih _ _ (by omega) (by omega)

theorem hashed_here {b : Bytes} (h : question p = some b) : b ∈ hashed entry p := by
  unfold hashed
  rw [follow,Game.asked_bind,move_asked,h]
  exact List.mem_append_left _ (List.mem_singleton.mpr rfl)

theorem hashed_next (h : step p = .next q) (less : q.env.gas < p.env.gas) :
    ∀ b ∈ hashed entry q, b ∈ hashed entry p := by
  intro b hb
  unfold hashed
  rw [follow,Game.asked_bind,move_eval,h]
  exact List.mem_append_right _ (follow_more less b hb)

theorem hashed_child (h : step p = .enter t) (native : precompile t.child.codeAt = false)
    (less : t.child.gas < p.env.gas) :
    ∀ b ∈ hashed t.entry (start t.entry t.child), b ∈ hashed entry p := by
  intro b hb
  unfold hashed
  rw [follow,Game.asked_bind,move_eval,h]
  simp only [native,Bool.false_eq_true,↓reduceIte,Game.asked_bind]
  exact List.mem_append_right _ (List.mem_append_left _ (follow_more less b hb))

theorem hashed_resume (h : step p = .enter t) (body : run t.entry t.child = some a)
    (inside : t.child.gas < p.env.gas) (less : (resume t a).env.gas < p.env.gas) :
    ∀ b ∈ hashed entry (resume t a), b ∈ hashed entry p := by
  intro b hb
  unfold run at body
  split at body
  · contradiction
  next native =>
    unfold hashed
    rw [follow,Game.asked_bind,move_eval,h]
    simp only [native,Bool.false_eq_true,↓reduceIte,Game.asked_bind,follow_eval,
      drive_more body inside]
    exact List.mem_append_right _ (List.mem_append_right _ (follow_more less b hb))

end

def runGame (j : State) (f : Frame) : Game (Option Outcome) :=
  if precompile f.codeAt then .done none else follow j (f.gas+1) (start j f)

theorem runGame_eval (H : Hash) (j : State) (f : Frame) :
    (runGame j f).eval H = run (H := H) j f := by
  unfold runGame run
  split
  · rfl
  · exact follow_eval H ..

theorem runGame_asked (H : Hash) {j : State} {f : Frame} (native : precompile f.codeAt = false) :
    (runGame j f).asked H = hashed (H := H) j (start j f) := by
  rw [runGame,ite_eq_right (by simp [native])]; rfl

def createGame (c : Bytes) (r : Creation.Request) : Game EVM.Deployment.Receipt :=
  if 49152 < c.length ∨ r.gas < Creation.intrinsic c r then .done .invalid
  else (follow (Creation.journal c r) ((Creation.beginFrame c r).env.gas+1)
    (Creation.beginFrame c r)).bind fun out => .done (Creation.settle r out)

theorem createGame_eval (H : Hash) (c : Bytes) (r : Creation.Request) :
    (createGame c r).eval H = Creation.run (H := H) c r := by
  unfold createGame Creation.run
  split
  · rfl
  · rw [Game.eval_bind,follow_eval]; rfl

/-- What a chosen move of the adversary does to the world. Calls with
    `runGame` and calls that also create contracts can be mixed. -/
abbrev Turn (ι : Type u) := ι → State → Game (Option Outcome)

/-- The calls of `World.Execution.series`. -/
def Invocation.turn : Turn Invocation := fun i j => runGame (i.enter j) i.frame

variable {ι : Type u}

/-- Every call starts from the world its predecessor left. -/
def runs [H : Hash] (turn : Turn ι) : List ι → State → Option (List Outcome × State)
  | [], j => some ([],j)
  | i :: rest, j => match (turn i j).eval H with
    | none => none
    | some a => (runs turn rest a.pending).map fun s => (a::s.1,s.2)

theorem runs_series [H : Hash] (calls : List Invocation) (j : State) :
    runs Invocation.turn calls j = series calls j := by
  induction calls generalizing j with
  | nil => rfl
  | cons i rest ih =>
    rw [runs,series]
    rw [Invocation.turn,runGame_eval]
    cases run (i.enter j) i.frame with
    | none => rfl
    | some a =>
      simp only [ih]
      cases tail : series rest a.pending <;> simp [tail]

/-- Everything hashed on chain by a list of calls. -/
def hashedRuns [H : Hash] (turn : Turn ι) : List ι → State → List Bytes
  | [], _ => []
  | i :: rest, j => (turn i j).asked H ++
    match (turn i j).eval H with
    | none => []
    | some a => hashedRuns turn rest a.pending

/-- Everything hashed on chain by `World.Execution.series`. -/
def hashedSeries [H : Hash] : List Invocation → State → List Bytes
  | [], _ => []
  | i :: rest, j => (runGame (i.enter j) i.frame).asked H ++
    match run (i.enter j) i.frame with
    | none => []
    | some a => hashedSeries rest a.pending

theorem hashedRuns_series [H : Hash] (calls : List Invocation) (j : State) :
    hashedRuns Invocation.turn calls j = hashedSeries calls j := by
  induction calls generalizing j with
  | nil => rfl
  | cons i rest ih => simp only [hashedRuns,hashedSeries,ih,Invocation.turn,runGame_eval]

/-- The adversary sees the whole state and all receipts, hashes at will and
    picks the next move, or stops. -/
abbrev Player (ι : Type u) := State → List Outcome → Game (Option ι)

/-- At most `n` moves. The result lists the moves made and what they did. -/
def play (turn : Turn ι) (A : Player ι) : Nat → List Outcome → State →
    Game (List ι × Option (List Outcome × State))
  | 0, _, j => .done ([],some ([],j))
  | n+1, past, j => (A j past).bind fun
    | none => .done ([],some ([],j))
    | some i => (turn i j).bind fun
      | none => .done ([i],none)
      | some a => (play turn A n (a::past) a.pending).bind fun r =>
        .done (i::r.1,r.2.map fun s => (a::s.1,s.2))

/-- The game runs the real calls it chose. -/
theorem play_eval (H : Hash) (turn : Turn ι) (A : Player ι) (n : Nat) (past : List Outcome) (j : State) :
    ((play turn A n past j).eval H).2 = runs (H := H) turn ((play turn A n past j).eval H).1 j := by
  induction n generalizing past j with
  | zero => rfl
  | succ n ih =>
    rw [play,Game.eval_bind]
    cases (A j past).eval H with
    | none => rfl
    | some i =>
      simp only [Game.eval_bind]
      cases ran : (turn i j).eval H with
      | none => simp [Game.eval,runs,ran]
      | some a => simp [Game.eval_bind,Game.eval,runs,ran,ih]

theorem play_asked (H : Hash) (turn : Turn ι) (A : Player ι) (n : Nat) (past : List Outcome) (j : State) :
    ∀ b ∈ hashedRuns (H := H) turn ((play turn A n past j).eval H).1 j,
      b ∈ (play turn A n past j).asked H := by
  induction n generalizing past j with
  | zero => intro b hb; cases hb
  | succ n ih =>
    rw [play,Game.eval_bind,Game.asked_bind]
    cases (A j past).eval H with
    | none => intro b hb; cases hb
    | some i =>
      simp only [Game.eval_bind,Game.asked_bind]
      cases ran : (turn i j).eval H with
      | none =>
        intro b hb
        simp only [Game.eval,hashedRuns,ran,List.append_nil] at hb
        exact List.mem_append_right _ (List.mem_append_left _ hb)
      | some a =>
        intro b hb
        simp only [Game.eval_bind,Game.eval,hashedRuns,ran,List.mem_append] at hb
        simp only [Game.asked_bind,List.mem_append]
        exact .inr (hb.imp id fun h => .inl (ih _ _ b h))

/-- `launch` is anything that happens first, such as offline hashing and the
    creation, and `enter` is the world it leaves. `conforms` is a deterministic
    theorem about every hash and every list of moves. Then an adaptive
    adversary with at most `q` hashes in total, on chain and off, breaks the
    specification with probability at most `q(q-1)·2^f / 2^256`. -/
theorem launch_sound {β : Type v} (L : Layout) (turn : Turn ι) (launch : Game β) (enter : β → State)
    (Good : Hash → β → List ι → Option (List Outcome × State) → Prop)
    (conforms : ∀ (H : Hash) calls,
      ¬ Collides H L.fieldBits (launch.asked H ++ hashedRuns (H := H) turn calls (enter (launch.eval H))) →
      Good H (launch.eval H) calls (runs (H := H) turn calls (enter (launch.eval H))))
    (A : β → Player ι) (n q : Nat)
    (budget : ∀ H, ((launch.bind fun b => play turn (A b) n [] (enter b)).asked H).length ≤ q)
    {domain : List Bytes} (nodup : domain.Nodup)
    (cover : ∀ H, ∀ p ∈ (launch.bind fun b => play turn (A b) n [] (enter b)).asked H, p ∈ domain)
    (H : Hash) :
    Pr domain H (fun K =>
      let b := launch.eval K
      let r := (play turn (A b) n [] (enter b)).eval K
      ¬ Good K b r.1 r.2) ≤
      ((q * (q-1) * 2^L.fieldBits : Nat) : Rat) / (2^256 : Nat) := by
  refine storage_sound L (launch.bind fun b => play turn (A b) n [] (enter b)) q budget
    (fun K => Good K (launch.eval K)
      ((play turn (A (launch.eval K)) n [] (enter (launch.eval K))).eval K).1
      ((play turn (A (launch.eval K)) n [] (enter (launch.eval K))).eval K).2) ?_ nodup cover H
  intro K safe
  rw [Game.asked_bind] at safe
  rw [play_eval]
  exact conforms K _ fun bad => safe (bad.mono fun p hp => by
    rcases List.mem_append.mp hp with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (play_asked K turn _ n [] _ p h))

/-- The same for `World.Execution.series` from a fixed world. -/
theorem history_sound (L : Layout) (j : State)
    (Good : Hash → List Invocation → Option (List Outcome × State) → Prop)
    (conforms : ∀ (H : Hash) calls,
      ¬ Collides H L.fieldBits (hashedSeries (H := H) calls j) →
      Good H calls (series (H := H) calls j))
    (A : Player Invocation) (n q : Nat)
    (budget : ∀ H, ((play Invocation.turn A n [] j).asked H).length ≤ q)
    {domain : List Bytes} (nodup : domain.Nodup)
    (cover : ∀ H, ∀ p ∈ (play Invocation.turn A n [] j).asked H, p ∈ domain) (H : Hash) :
    Pr domain H (fun K => ¬ Good K ((play Invocation.turn A n [] j).eval K).1
        ((play Invocation.turn A n [] j).eval K).2) ≤
      ((q * (q-1) * 2^L.fieldBits : Nat) : Rat) / (2^256 : Nat) :=
  launch_sound L Invocation.turn (.done j) id (fun K _ => Good K)
    (fun K calls safe => by
      rw [runs_series]
      exact conforms K calls (by rw [←hashedRuns_series]; exact safe))
    (fun _ => A) n q budget nodup cover H

end Hence.Core.Storage
