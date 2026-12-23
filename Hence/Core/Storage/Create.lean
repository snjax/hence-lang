import Hence.Core.Storage.Gas
import Hence.World.LocalCreate

/-! Calls that create contracts, as games against the hash.

`LocalCreate.run` executes a frame with CREATE, such as a factory. The
constructor runs on the interpreter of `EVM.Storage`, so its hashes are asked
as well. Deriving the address of the new contract is not a KECCAK256 of the
program and asks nothing. -/
namespace Hence.Core.Storage
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution

/-! ### Constructors -/

/-- The bytes hashed by the next instruction of a constructor. -/
def localQuestion (code : Bytes) (f : EVM.Frame) : Option Bytes :=
  match (code[f.pc]?.getD 0).toNat, f.stack with
  | 0x20, off::n::_ => some (EVM.slice f.memory off n)
  | _, _ => none

variable {code : Bytes} {i : EVM.Input} {e : EVM.Storage.Env}

theorem local_congr {H K : Hash} {f : EVM.Frame} {s : EVM.Storage.State}
    (h : ∀ b, localQuestion code f = some b → H.word b = K.word b) :
    EVM.Storage.step (H := H) code i e f s = EVM.Storage.step (H := K) code i e f s := by
  unfold EVM.Storage.step
  cases EVM.step code i f <;> try rfl
  simp only
  rw [extra_congr (H := H) (K := K)]
  intro off n rest op stk
  exact h _ (by simp only [localQuestion,op,stk])

def localMove (code : Bytes) (i : EVM.Input) (e : EVM.Storage.Env) (f : EVM.Frame)
    (s : EVM.Storage.State) : Game EVM.Storage.Action :=
  match localQuestion code f with
  | none => .done (EVM.Storage.step (H := Hash.keccak) code i e f s)
  | some b => .ask b fun v => .done (EVM.Storage.step (H := answer v) code i e f s)

theorem localMove_eval (H : Hash) (f : EVM.Frame) (s : EVM.Storage.State) :
    (localMove code i e f s).eval H = EVM.Storage.step (H := H) code i e f s := by
  unfold localMove
  split
  · next none => exact local_congr fun b hb => by rw [none] at hb; contradiction
  · next b some =>
      exact local_congr fun c hc => by
        rw [some] at hc
        cases hc
        exact Nat.mod_eq_of_lt (H.lt b)

theorem localMove_asked (H : Hash) (f : EVM.Frame) (s : EVM.Storage.State) :
    (localMove code i e f s).asked H = (localQuestion code f).toList := by
  unfold localMove
  split <;> simp_all [Game.asked]

/-- `EVM.Storage.drive`. -/
def construct (code : Bytes) (i : EVM.Input) (e : EVM.Storage.Env) (entry : EVM.Storage.State) :
    Nat → Nat → EVM.Frame → EVM.Storage.State → Game EVM.Storage.Outcome
  | 0, _, _, _ => .done (.unsupported,entry)
  | fuel+1, gas, f, s => (localMove code i e f s).bind fun
    | .next g guard b t =>
      if gas < g ∨ gas < guard ∨ b.stack.length > 1024 then .done (.exception,entry)
      else construct code i e entry fuel (gas-g) b t
    | .halt g r d =>
      if gas < g then .done (.exception,entry)
      else .done (.done r d (gas-g),if r then entry else s)
    | .exception => .done (.exception,entry)
    | .unsupported => .done (.unsupported,entry)

theorem construct_eval (H : Hash) (entry : EVM.Storage.State) (fuel gas : Nat) (f : EVM.Frame)
    (s : EVM.Storage.State) : (construct code i e entry fuel gas f s).eval H =
      EVM.Storage.drive (H := H) code i e entry fuel gas f s := by
  induction fuel generalizing gas f s with
  | zero => rfl
  | succ n ih =>
    rw [construct,EVM.Storage.drive,Game.eval_bind,localMove_eval]
    cases EVM.Storage.step (H := H) code i e f s with
    | next g guard b t =>
      simp only
      split
      · rfl
      · exact ih _ _ _
    | halt => simp only; split <;> rfl
    | exception => rfl
    | unsupported => rfl

private theorem hash_cost [H : Hash] {f : EVM.Frame} {s : EVM.Storage.State} {b : Bytes}
    (h : localQuestion code f = some b) :
    ∃ g guard c t, EVM.Storage.step code i e f s = .next g guard c t ∧ 30 ≤ g := by
  unfold localQuestion at h
  split at h <;> try contradiction
  next off n rest op stk =>
    rw [EVM.Storage.step,EVM.step]
    rw [op]
    rw [EVM.Storage.extra.eq_def]
    dsimp only
    rw [stk]
    exact ⟨_,_,_,_,rfl,by omega⟩

private def rest : EVM.Storage.Outcome → Nat
  | (.done _ _ left,_) => left
  | _ => 0

theorem construct_count [H : Hash] (entry : EVM.Storage.State) (fuel gas : Nat) (f : EVM.Frame)
    (s : EVM.Storage.State) :
    30 * ((construct code i e entry fuel gas f s).asked H).length +
      rest ((construct code i e entry fuel gas f s).eval H) ≤ gas + 30 := by
  induction fuel generalizing gas f s with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [construct,Game.asked_bind,Game.eval_bind,localMove_asked,localMove_eval,
      List.length_append]
    cases asks : localQuestion code f with
    | some b =>
      obtain ⟨g,guard,c,t,act,dear⟩ := hash_cost (i := i) (e := e) (s := s) asks
      rw [act]
      simp only [Option.toList,List.length_cons,List.length_nil]
      split
      · simp only [Game.asked,Game.eval,rest,List.length_nil]; omega
      · have := ih (gas-g) c t; omega
    | none =>
      simp only [Option.toList,List.length_nil]
      cases EVM.Storage.step code i e f s with
      | next g guard c t =>
        simp only
        split
        · simp only [Game.asked,Game.eval,rest,List.length_nil]; omega
        · have := ih (gas-g) c t; omega
      | halt g r d => simp only; split <;> simp only [Game.asked,Game.eval,rest,List.length_nil] <;> omega
      | exception => exact Nat.zero_le _
      | unsupported => exact Nat.zero_le _

/-! ### CREATE -/

/-- `LocalCreate.create`. -/
def createStep (p : Process) (value off size : Nat) (stack : List Nat) : Game Action :=
  let fee := LocalCreate.cost p.cpu.memory off size
  if p.env.readOnly ∨ size > 49152 ∨ p.env.gas < fee then .done (.halt .exception 0) else
  let budget := p.env.gas - fee
  let child := budget - budget / 64
  let owner := p.env.owner
  let j := p.journal
  let n := j.ledger.nonce owner
  let paused := {p with
    cpu := ⟨p.cpu.pc + 1,stack,EVM.Storage.extend p.cpu.memory off size⟩
    env := {p.env with gas := budget - child}}
  if j.depth + 1 > 1024 ∨ j.ledger.balance owner < value ∨ n ≥ 2^64 - 1 then
    .done (LocalCreate.pushResult paused j 0 child [])
  else
    let addr := EVM.Create.address owner n
    let active := LocalCreate.attempt j owner addr
    if j.ledger.nonce addr ≠ 0 ∨ j.ledger.code addr ≠ [] then
      .done (LocalCreate.pushResult paused active 0 0 []) else
    let init := EVM.slice p.cpu.memory off size
    let state : EVM.Storage.State :=
      {warm := j.warmSlot addr, logs := j.ledger.state.logs, refund := j.ledger.state.refund}
    (construct init ⟨[],value⟩ {caller := owner.val, self := addr.val} state (child+1) child {}
      state).bind fun out => .done (LocalCreate.finish paused active addr value out)

theorem createStep_eval (H : Hash) (p : Process) (value off size : Nat) (stack : List Nat) :
    (createStep p value off size stack).eval H = LocalCreate.create (H := H) p value off size stack := by
  unfold createStep LocalCreate.create
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  rw [Game.eval_bind,construct_eval]
  rfl

/-- `LocalCreate.step`. -/
def moveCreate (p : Process) : Game Action :=
  if (image p)[p.cpu.pc]?.getD 0 = 0xf0 then
    match p.cpu.stack with
    | value :: off :: size :: rest => createStep p value off size rest
    | _ => .done (.halt .exception 0)
  else move p

theorem moveCreate_eval (H : Hash) (p : Process) :
    (moveCreate p).eval H = LocalCreate.step (H := H) p := by
  unfold moveCreate LocalCreate.step
  split
  · generalize p.cpu.stack = xs
    match xs with
    | value :: off :: size :: rest => exact createStep_eval ..
    | [] | [_] | [_,_] => rfl
  · exact move_eval H p

/-- `LocalCreate.drive`. Child calls run on the ordinary interpreter. -/
def followCreate (entry : State) : Nat → Process → Game (Option Outcome)
  | 0, _ => .done none
  | fuel+1, p => (moveCreate p).bind fun
    | .next q => followCreate entry fuel q
    | .enter t => (runGame t.entry t.child).bind fun
      | none => .done none
      | some a => followCreate entry fuel (resume t a)
    | .halt e left => .done (some (close entry p e left))
    | .unsupported => .done none

theorem followCreate_eval (H : Hash) (entry : State) (fuel : Nat) (p : Process) :
    (followCreate entry fuel p).eval H = LocalCreate.drive (H := H) entry fuel p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [followCreate,LocalCreate.drive,Game.eval_bind,moveCreate_eval]
    cases LocalCreate.step (H := H) p with
    | next q => exact ih _
    | halt e left => rfl
    | unsupported => rfl
    | enter t =>
      simp only [Game.eval_bind,runGame_eval]
      cases Execution.run (H := H) t.entry t.child with
      | none => rfl
      | some a => exact ih _

/-- `LocalCreate.run` as a game. Use it as a `Turn` for contracts that
    create others. -/
def factoryGame (j : State) (f : Frame) : Game (Option Outcome) :=
  if precompile f.codeAt then .done none else followCreate j (f.gas+1) (start j f)

theorem factoryGame_eval (H : Hash) (j : State) (f : Frame) :
    (factoryGame j f).eval H = LocalCreate.run (H := H) j f := by
  unfold factoryGame LocalCreate.run
  split
  · rfl
  · exact followCreate_eval H ..

/-! ### Gas -/

variable [H : Hash]

private def held : Action → Nat
  | .next q => q.env.gas
  | .halt _ left => left
  | _ => 0

omit H in
private theorem finish_held (p : Process) (j : State) (addr : Address) (value : Nat)
    (out : EVM.Storage.Outcome) :
    held (LocalCreate.finish p j addr value out) ≤ p.env.gas + rest out := by
  unfold LocalCreate.finish
  split
  · split
    · exact Nat.add_le_add_left (Nat.sub_le ..) _
    · exact Nat.le_add_right _ _
  · exact Nat.le_refl _
  · exact Nat.le_add_right _ _
  · exact Nat.zero_le _

/-- CREATE costs 32000, which covers the unpaid hash of the constructor. -/
private theorem createStep_count (p : Process) (value off size : Nat) (stack : List Nat) :
    30 * ((createStep p value off size stack).asked H).length +
      held ((createStep p value off size stack).eval H) ≤ p.env.gas := by
  unfold createStep
  dsimp only
  by_cases stop : p.env.readOnly ∨ size > 49152 ∨ p.env.gas < LocalCreate.cost p.cpu.memory off size
  · rw [ite_eq_left stop]; exact Nat.zero_le _
  rw [ite_eq_right stop]
  have dear : 32000 ≤ LocalCreate.cost p.cpu.memory off size := by unfold LocalCreate.cost; omega
  have paid : LocalCreate.cost p.cpu.memory off size ≤ p.env.gas := by omega
  generalize LocalCreate.cost p.cpu.memory off size = fee at dear paid ⊢
  split
  · change 30 * 0 + (p.env.gas - fee - (p.env.gas - fee - (p.env.gas - fee) / 64) +
      (p.env.gas - fee - (p.env.gas - fee) / 64)) ≤ _
    omega
  split
  · change 30 * 0 + (p.env.gas - fee - (p.env.gas - fee - (p.env.gas - fee) / 64) + 0) ≤ _
    omega
  rw [Game.asked_bind,Game.eval_bind,Game.asked,List.append_nil]
  refine Nat.le_trans (Nat.add_le_add_left (finish_held ..) _) ?_
  have made := construct_count (H := H) (code := EVM.slice p.cpu.memory off size) (i := ⟨[],value⟩)
    (e := {caller := p.env.owner.val, self := (EVM.Create.address p.env.owner
      (p.journal.ledger.nonce p.env.owner)).val})
    {warm := p.journal.warmSlot (EVM.Create.address p.env.owner (p.journal.ledger.nonce p.env.owner)),
     logs := p.journal.ledger.state.logs, refund := p.journal.ledger.state.refund}
    (p.env.gas - fee - (p.env.gas - fee) / 64 + 1) (p.env.gas - fee - (p.env.gas - fee) / 64) {}
    {warm := p.journal.warmSlot (EVM.Create.address p.env.owner (p.journal.ledger.nonce p.env.owner)),
     logs := p.journal.ledger.state.logs, refund := p.journal.ledger.state.refund}
  dsimp only
  omega

private theorem create_enters {p : Process} {value off size : Nat} {stack : List Nat} {t : Call} :
    LocalCreate.create p value off size stack ≠ .enter t := by
  unfold LocalCreate.create
  dsimp only
  split
  · nofun
  split
  · nofun
  split
  · nofun
  unfold LocalCreate.finish
  split
  · split <;> nofun
  all_goals nofun

private theorem moveCreate_count (p : Process) :
    (∃ t, LocalCreate.step p = .enter t ∧ step p = .enter t ∧ (moveCreate p).asked H = []) ∨
    ((moveCreate p).eval H = .halt .exception 0 ∧ ((moveCreate p).asked H).length ≤ 1) ∨
    ((∀ t, LocalCreate.step p ≠ .enter t) ∧
      30 * ((moveCreate p).asked H).length + held ((moveCreate p).eval H) ≤ p.env.gas) := by
  unfold moveCreate
  by_cases op : (image p)[p.cpu.pc]?.getD 0 = 0xf0
  · rw [ite_eq_left op]
    split
    next value off size rest stk =>
      refine .inr (.inr ⟨fun t => ?_,createStep_count ..⟩)
      rw [LocalCreate.step,ite_eq_left op,stk]
      exact create_enters
    · exact .inr (.inl ⟨rfl,Nat.zero_le _⟩)
  · rw [ite_eq_right op,move_eval,move_asked]
    have plain : LocalCreate.step p = step p := by rw [LocalCreate.step,ite_eq_right op]
    rw [plain]
    cases asks : question p with
    | some b =>
      rcases question_pays asks with stop | ⟨q,go,paid⟩
      · exact .inr (.inl ⟨stop,Nat.le_refl _⟩)
      · refine .inr (.inr ⟨fun t => by rw [go]; nofun,?_⟩)
        rw [go]
        change 30 * 1 + q.env.gas ≤ _
        omega
    | none =>
      cases act : step p with
      | enter t => exact .inl ⟨t,rfl,rfl,rfl⟩
      | unsupported => exact .inr (.inr ⟨nofun,Nat.zero_le _⟩)
      | next q => exact .inr (.inr ⟨nofun,by have := next_lt act; change 30 * 0 + q.env.gas ≤ _; omega⟩)
      | halt e l =>
        refine .inr (.inr ⟨nofun,?_⟩)
        have := drive_metered (j := p.journal) (fuel := 1) (p := p) (a := close p.journal p e l)
          (by rw [drive,act])
        change l ≤ _ at this
        change 30 * 0 + l ≤ _
        omega

theorem followCreate_count (fuel : Nat) (entry : State) (p : Process) :
    30 * ((followCreate entry fuel p).asked H).length ≤ p.env.gas + 30 := by
  induction fuel generalizing p with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [followCreate,Game.asked_bind,List.length_append]
    rcases moveCreate_count p with ⟨t,go,act,free⟩ | ⟨stop,one⟩ | ⟨flat,paid⟩
    · rw [moveCreate_eval,go,free]
      have came := entered_step act
      have cost := (Calls.gas came).1
      have cover := overhead_covers p t.msg
      have inside := runGame_count (H := H) t.entry t.child
      simp only [Game.asked_bind,List.length_append,List.length_nil]
      cases ran : (runGame t.entry t.child).eval H with
      | none => simp only [Game.asked,List.length_nil]; omega
      | some a =>
        rw [runGame_eval] at ran
        have := ih (resume t a)
        have back : (resume t a).env.gas = t.suspended.env.gas + a.gasLeft := rfl
        have spent := runGame_spent ran
        simp only
        omega
    · rw [stop]
      simp only [Game.asked,List.length_nil]
      omega
    · rw [moveCreate_eval] at paid ⊢
      cases act : LocalCreate.step p with
      | enter t => exact absurd act (flat t)
      | next q =>
        have := ih q
        rw [act] at paid
        simp only [held] at paid ⊢
        omega
      | halt => simp only [Game.asked,List.length_nil]; omega
      | unsupported => simp only [Game.asked,List.length_nil]; omega

/-- Thirty gas buy at most one hash here as well. -/
theorem factoryGame_count (j : State) (f : Frame) :
    30 * ((factoryGame j f).asked H).length ≤ f.gas + 30 := by
  unfold factoryGame
  split
  · exact Nat.zero_le _
  · exact followCreate_count ..

end Hence.Core.Storage
