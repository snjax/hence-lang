import Hence.Core.Storage.Run
import Hence.World.Fuel
import Hence.World.ExecutionHistory

/-! Gas bounds the number of hashes on chain.

A KECCAK256 costs at least 30 gas. An instruction that cannot pay ends its
frame, so each frame has at most one unpaid question, and the price of a CALL
covers the one of its child. -/
namespace Hence.Core.Storage
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution

variable [H : Hash] {p q : Process} {t : Call} {b : Bytes}

/-- A question is paid for, or the frame ends there with nothing left. -/
theorem question_pays (h : question p = some b) :
    step p = .halt .exception 0 ∨ ∃ q, step p = .next q ∧ q.env.gas + 30 ≤ p.env.gas := by
  unfold question at h
  split at h <;> try contradiction
  next off n rest op stk =>
    have act : ∃ cost cpu j, 30 ≤ cost ∧ step p = advance p cost 0 cpu j := by
      rw [step,EVM.Storage.step,EVM.step]
      dsimp only
      rw [op]
      rw [EVM.Storage.extra.eq_def]
      dsimp only
      rw [stk]
      exact ⟨_,_,_,by omega,rfl⟩
    obtain ⟨cost,cpu,j,dear,act⟩ := act
    rw [act,advance]
    split
    · exact .inl rfl
    · exact .inr ⟨_,rfl,by change p.env.gas-cost+30 ≤ _; omega⟩

omit H in
theorem overhead_covers (p : Process) (m : Message) : stipend m + 100 ≤ overhead p m := by
  unfold stipend overhead
  dsimp only
  split <;> split <;> omega

private def left : Option Outcome → Nat
  | some a => a.gasLeft
  | none => 0

theorem follow_count (fuel : Nat) (entry : State) (p : Process) :
    30 * ((follow entry fuel p).asked H).length + left ((follow entry fuel p).eval H) ≤
      p.env.gas + 30 := by
  induction fuel generalizing entry p with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases asks : question p with
    | some b =>
      rcases question_pays asks with stop | ⟨q,go,paid⟩
      · simp only [follow,Game.asked_bind,Game.eval_bind,move_asked,move_eval,asks,stop,Game.asked,
          Game.eval,left,close,Option.toList,List.length_append,List.length_cons,List.length_nil]
        omega
      · have := ih entry q
        simp only [follow,Game.asked_bind,Game.eval_bind,move_asked,move_eval,asks,go,
          Option.toList,List.length_append,List.length_cons,List.length_nil]
        omega
    | none =>
      simp only [follow,Game.asked_bind,Game.eval_bind,move_asked,move_eval,asks,
        Option.toList,List.nil_append]
      cases act : step p with
      | next q =>
        have := ih entry q
        have := next_lt act
        simp only
        omega
      | halt e l =>
        have := drive_metered (j := entry) (fuel := 1) (p := p) (a := close entry p e l)
          (by rw [drive,act])
        change l ≤ _ at this
        change 30 * 0 + l ≤ _
        omega
      | unsupported => exact Nat.zero_le _
      | enter t =>
        have came := entered_step act
        have cost := (Calls.gas came).1
        have cover := overhead_covers p t.msg
        simp only
        split
        · exact Nat.zero_le _
        have inside := ih t.entry (start t.entry t.child)
        have child : (start t.entry t.child).env.gas = t.child.gas := rfl
        rw [Game.asked_bind,Game.eval_bind,List.length_append]
        cases done : (follow t.entry n (start t.entry t.child)).eval H with
        | none =>
          simp only [Game.asked,Game.eval,List.length_nil,left]
          omega
        | some a =>
          rw [done] at inside
          have rest := ih entry (resume t a)
          have back : (resume t a).env.gas = t.suspended.env.gas + a.gasLeft := rfl
          simp only [left] at inside
          simp only
          omega

theorem runGame_count (j : State) (f : Frame) :
    30 * ((runGame j f).asked H).length ≤ f.gas + 30 := by
  unfold runGame
  split
  · exact Nat.zero_le _
  · exact Nat.le_trans (Nat.le_add_right _ _) (follow_count (f.gas+1) j (start j f))

/-- What the hashes of a finished call cost is missing from its gas. -/
theorem runGame_spent {j : State} {f : Frame} {a : Outcome} (ran : run j f = some a) :
    30 * ((runGame j f).asked H).length + a.gasLeft ≤ f.gas + 30 := by
  have bound := follow_count (H := H) (f.gas+1) j (start j f)
  rw [run] at ran
  split at ran
  · contradiction
  next native =>
    rw [runGame,ite_eq_right native]
    rw [follow_eval,ran] at bound
    exact bound

/-- The intrinsic price of a creation already covers the unpaid question. -/
theorem createGame_count (c : Bytes) (r : Creation.Request) :
    30 * ((createGame c r).asked H).length ≤ r.gas := by
  unfold createGame
  split
  · exact Nat.zero_le _
  next ok =>
    have := follow_count ((Creation.beginFrame c r).env.gas+1) (Creation.journal c r)
      (Creation.beginFrame c r)
    have gas : (Creation.beginFrame c r).env.gas = r.gas - Creation.intrinsic c r := rfl
    have base : 30 ≤ Creation.intrinsic c r := by
      unfold Creation.intrinsic EVM.Deployment.base
      omega
    rw [Game.asked_bind,Game.asked,List.append_nil]
    omega

variable {ι : Type u}

/-- The hashes the adversary makes itself while it plays. -/
def offline (turn : Turn ι) (A : Player ι) : Nat → List Outcome → State → Nat
  | 0, _, _ => 0
  | n+1, past, j => ((A j past).asked H).length +
    match (A j past).eval H with
    | none => 0
    | some i => match (turn i j).eval H with
      | none => 0
      | some a => offline turn A n (a::past) a.pending

/-- Thirty gas buy at most one hash. By `runGame_count` a call needs 30 more
    than its frame receives. A real transaction pays 21000 before its frame
    starts, so its gas limit covers this. -/
theorem play_count (turn : Turn ι) (gas : ι → Nat) 
    (same : ∀ i j, 30 * ((turn i j).asked H).length ≤ gas i)
    (A : Player ι) (n : Nat) (past : List Outcome) (j : State) :
    30 * ((play turn A n past j).asked H).length ≤
      30 * offline turn A n past j + (((play turn A n past j).eval H).1.map gas).sum := by
  induction n generalizing past j with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [play,Game.eval_bind,Game.asked_bind,offline,List.length_append]
    cases (A j past).eval H with
    | none => simp only [Game.asked,List.length_nil]; omega
    | some i =>
      have here := same i j
      simp only [Game.eval_bind,Game.asked_bind,List.length_append]
      cases (turn i j).eval H with
      | none =>
        simp only [Game.asked,Game.eval,List.length_nil,List.map_cons,List.sum_cons]
        omega
      | some a =>
        have rest := ih (a::past) a.pending
        simp only [Game.eval_bind,Game.asked_bind,Game.eval,Game.asked,List.length_append,
          List.length_nil,List.map_cons,List.sum_cons]
        omega

end Hence.Core.Storage
