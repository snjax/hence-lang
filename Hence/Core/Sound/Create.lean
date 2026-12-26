import Hence.Core.Storage.Create
import Hence.Core.Sound.Isolation

/-! Transactions whose first frame may create contracts.

`LocalCreate.run` agrees with `Execution.run` wherever the latter is defined,
and it executes CREATE in addition. A creation by somebody else never touches
a contract that already has code. -/
namespace Hence.Core.Sound
open EVM (Bytes Hash modulus memCost)
open World hiding Bytes
open World.Calls World.Execution Storage

variable {me : Address} {j entry : State} {p q : Process} {t : Call} {a : Outcome} {f : Frame}

/-- The next instruction is CREATE. -/
def Creates (p : Process) : Prop := (image p)[p.cpu.pc]?.getD 0 = 0xf0

instance : Decidable (Creates p) := inferInstanceAs (Decidable (_ = _))

section
variable [H : Hash]

theorem step_plain (h : ¬ Creates p) : LocalCreate.step p = step p := ite_eq_right h

/-- The ordinary machine does not know CREATE. -/
theorem step_create (h : Creates p) : step p = .unsupported := by
  unfold Creates at h
  rw [step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [h]
  change extra p = .unsupported
  rw [extra]
  dsimp only
  rw [h]
  have none_ : beginCall p = .unsupported := by
    apply unsupported_begin
    unfold dial
    change (match parse ((image p)[p.cpu.pc]?.getD 0) p.cpu.stack with
      | .unsupported => _ | .underflow => _ | .call m => _) = _
    rw [h]
    rfl
  rw [none_]
  rfl

theorem step_known (h : step p ≠ .unsupported) : LocalCreate.step p = step p :=
  step_plain fun c => h (step_create c)

theorem create_flat {value off size : Nat} {stack : List Nat} :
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

theorem top_enter (h : LocalCreate.step p = .enter t) : step p = .enter t := by
  by_cases c : Creates p
  · unfold Creates at c
    rw [LocalCreate.step,ite_eq_left c] at h
    split at h
    · exact absurd h create_flat
    · contradiction
  · rwa [step_plain c] at h

/-- What CREATE leaves alone. -/
structure Spares (me : Address) (p q : Process) : Prop where
  ether : supply q.journal.ledger.balance = supply p.journal.ledger.balance
  gas : q.env.gas + memCost q.cpu.memory.length ≤ p.env.gas + memCost p.cpu.memory.length
  less : q.env.gas ≤ p.env.gas
  depth : q.journal.depth = p.journal.depth
  value : q.env.value = p.env.value
  owner : q.env.owner = p.env.owner
  account : p.env.owner ≠ me → p.journal.ledger.code me ≠ [] →
    account me q.journal = account me p.journal

/-- The gas a constructor hands back. -/
def remaining : EVM.Storage.Outcome → Nat
  | (.done _ _ left,_) => left
  | _ => 0

omit H in
theorem finish_next {k : State} {addr : Address} {value : Nat} {out : EVM.Storage.Outcome}
    (h : LocalCreate.finish p k addr value out = .next q) :
    q.env.gas ≤ p.env.gas + remaining out ∧
    q.cpu.memory = p.cpu.memory ∧ q.env.value = p.env.value ∧ q.env.owner = p.env.owner ∧
    (q.journal = k ∨ ∃ code post, q.journal = LocalCreate.install k p.env.owner addr value code post) := by
  unfold LocalCreate.finish at h
  split at h
  · dsimp only at h
    split at h
    · cases h
      exact ⟨Nat.add_le_add_left (Nat.sub_le ..) _,rfl,rfl,rfl,.inr ⟨_,_,rfl⟩⟩
    · cases h
      exact ⟨Nat.le_add_right _ _,rfl,rfl,rfl,.inl rfl⟩
  · cases h; exact ⟨Nat.le_refl _,rfl,rfl,rfl,.inl rfl⟩
  · cases h; exact ⟨Nat.le_refl _,rfl,rfl,rfl,.inl rfl⟩
  · contradiction

omit H in
private theorem account_attempt {owner addr : Address} (foreign : owner ≠ me) (k : State) :
    account me (LocalCreate.attempt k owner addr) = account me k := by
  simp only [account,blockTime,LocalCreate.attempt,Journal.touch,ite_eq_right (Ne.symm foreign)]

omit H in
private theorem account_install {owner addr : Address} (foreign : owner ≠ me) (other : addr ≠ me)
    (k : State) (value : Nat) (code : Bytes) (post : EVM.Storage.State) :
    account me (LocalCreate.install k owner addr value code post) = account me k := by
  simp only [account,blockTime,LocalCreate.install,ite_eq_right (Ne.symm other)]
  unfold Ledger.transfer
  split
  · rfl
  · simp only [ite_eq_right (Ne.symm foreign),ite_eq_right (Ne.symm other)]

private theorem storage_metered {code : Bytes} {i : EVM.Input} {e : EVM.Storage.Env}
    {entry s : EVM.Storage.State} {fuel gas : Nat} {cpu : EVM.Frame} :
    remaining (EVM.Storage.drive code i e entry fuel gas cpu s) ≤ gas := by
  induction fuel generalizing gas cpu s with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [EVM.Storage.drive]
    cases EVM.Storage.step code i e cpu s with
    | next g guard b t =>
      dsimp only
      split
      · exact Nat.zero_le _
      · exact Nat.le_trans ih (Nat.sub_le _ _)
    | halt g r d =>
      dsimp only
      split
      · exact Nat.zero_le _
      · exact Nat.sub_le _ _
    | exception | unsupported => exact Nat.zero_le _

/-- A creation costs its creator the value and no other ether. -/
theorem create_pays {value off size : Nat} {stack : List Nat} (h : LocalCreate.create p value off size stack = .next q) :
    p.journal.ledger.balance p.env.owner ≤ q.journal.ledger.balance p.env.owner + value := by
  unfold LocalCreate.create at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · cases h; exact Nat.le_add_right _ _
  split at h
  · cases h; exact Nat.le_add_right _ _
  have ⟨_,_,_,_,world⟩ := finish_next h
  rcases world with e | ⟨code,post,e⟩
  · rw [e]; exact Nat.le_add_right _ _
  · rw [e]
    generalize EVM.Create.address _ _ = to
    change _ ≤ (Ledger.transfer (LocalCreate.attempt p.journal p.env.owner to).ledger p.env.owner to value).balance p.env.owner + value
    unfold Ledger.transfer
    split
    · exact Nat.le_add_right _ _
    · dsimp only
      rw [ite_eq_left rfl]
      change p.journal.ledger.balance p.env.owner ≤ p.journal.ledger.balance p.env.owner - value + value
      omega

theorem create_spares {value off size : Nat} {stack : List Nat}
    (h : LocalCreate.create p value off size stack = .next q) : Spares me p q := by
  unfold LocalCreate.create at h
  dsimp only at h
  split at h
  · contradiction
  next ok =>
  have paid : LocalCreate.cost p.cpu.memory off size ≤ p.env.gas := by omega
  have memory := grow_extend p.cpu.memory off size
  have fee : LocalCreate.cost p.cpu.memory off size =
      32000 + EVM.expand p.cpu.memory off size + 2 * EVM.words size := rfl
  generalize LocalCreate.cost p.cpu.memory off size = cost at *
  split at h
  · cases h
    refine ⟨rfl,?_,?_,rfl,rfl,rfl,fun _ _ => rfl⟩
    rotate_left
    · change p.env.gas - cost - _ + _ ≤ _; omega
    change p.env.gas - cost - _ + _ + memCost (EVM.Storage.extend p.cpu.memory off size).length ≤ _
    omega
  next room =>
  split at h
  · cases h
    refine ⟨rfl,?_,?_,rfl,rfl,rfl,fun foreign _ => account_attempt foreign _⟩
    rotate_left
    · change p.env.gas - cost - _ + 0 ≤ _; omega
    change p.env.gas - cost - _ + 0 + memCost (EVM.Storage.extend p.cpu.memory off size).length ≤ _
    omega
  next free =>
  have ⟨gas,mem,value_,owner,world⟩ := finish_next h
  have gas : q.env.gas ≤ p.env.gas - cost - (p.env.gas - cost - (p.env.gas - cost) / 64) +
      (p.env.gas - cost - (p.env.gas - cost) / 64) :=
    Nat.le_trans gas (Nat.add_le_add_left storage_metered _)
  refine ⟨?_,?_,by omega,by rcases world with e | ⟨_,_,e⟩ <;> rw [e] <;> rfl,value_,owner,fun foreign solid => ?_⟩
  · rcases world with e | ⟨code,post,e⟩
    · rw [e]; rfl
    · rw [e]
      refine supply_transfer _ ?_
      change value ≤ p.journal.ledger.balance p.env.owner
      omega
  · rw [mem]
    change _ + memCost (EVM.Storage.extend p.cpu.memory off size).length ≤ _
    omega
  · have other : EVM.Create.address p.env.owner (p.journal.ledger.nonce p.env.owner) ≠ me := by
      intro e
      rw [e] at free
      exact free (.inr solid)
    rcases world with e | ⟨code,post,e⟩
    · rw [e]; exact account_attempt foreign _
    · rw [e]
      exact (account_install foreign other _ _ _ _).trans (account_attempt foreign _)

/-- One step of the outer frame that enters nothing. -/
theorem top_fit (fit : Fit p) (h : LocalCreate.step p = .next q) : Fit q := by
  by_cases c : Creates p
  · unfold Creates at c
    rw [LocalCreate.step,ite_eq_left c] at h
    split at h
    · have s := create_spares (me := p.env.owner) h
      exact ⟨s.ether ▸ fit.ether,Nat.lt_of_le_of_lt s.gas fit.gas,s.depth ▸ Nat.le_trans s.less fit.deep,s.value ▸ fit.value⟩
    · contradiction
  · rw [step_plain c] at h; exact fit.next h

theorem top_foreign (foreign : p.env.owner ≠ me) (solid : p.journal.ledger.code me ≠ [])
    (h : LocalCreate.step p = .next q) :
    account me q.journal = account me p.journal ∧ q.env.owner = p.env.owner := by
  by_cases c : Creates p
  · unfold Creates at c
    rw [LocalCreate.step,ite_eq_left c] at h
    split at h
    · have s := create_spares (me := me) h
      exact ⟨s.account foreign solid,s.owner⟩
    · contradiction
  · rw [step_plain c] at h; exact foreign_next foreign h

/-! ### The block time -/

omit H in
/-- The account of the frame itself does not matter, so look at another one. -/
theorem other_than (a : Address) : ∃ b : Address, a ≠ b := by
  by_cases h : a = 0
  · exact ⟨1,by rw [h]; decide⟩
  · exact ⟨0,h⟩

theorem next_time (h : step p = .next q) : blockTime q.journal = blockTime p.journal :=
  have ⟨_,ne⟩ := other_than p.env.owner
  congrArg Account.time (foreign_next ne h).1

theorem enter_time (h : step p = .enter t) : blockTime t.entry = blockTime p.journal ∧
    blockTime t.suspended.journal = blockTime p.journal :=
  have ⟨_,ne⟩ := other_than p.env.owner
  have ⟨_,_,same,_,paid⟩ := foreign_enter ne h
  ⟨congrArg Account.time paid,congrArg Account.time same⟩

omit H in
private theorem transfer_time (j : State) (a b : Address) (v : Nat) :
    (j.ledger.transfer a b v).state = j.ledger.state := by
  unfold Ledger.transfer; split <;> rfl

theorem top_time (h : LocalCreate.step p = .next q) : blockTime q.journal = blockTime p.journal := by
  by_cases c : Creates p
  · unfold Creates at c
    rw [LocalCreate.step,ite_eq_left c] at h
    split at h
    · unfold LocalCreate.create at h
      dsimp only at h
      split at h
      · contradiction
      split at h
      · cases h; rfl
      split at h
      · cases h; rfl
      have ⟨_,_,_,_,world⟩ := finish_next h
      rcases world with e | ⟨_,_,e⟩
      · rw [e]; rfl
      · rw [e]
        exact congrArg (fun s => s.timestamp.val) (transfer_time (LocalCreate.attempt ..) ..)
    · contradiction
  · rw [step_plain c] at h; exact next_time h

theorem resume_time (h : step p = .enter t) (same : blockTime a.pending = blockTime t.entry) :
    blockTime (resume t a).journal = blockTime p.journal := by
  have ⟨x,y⟩ := enter_time h
  have := congrArg Account.time (account_resume (me := p.env.owner) (t := t) (b := a))
  refine this.trans ?_
  split
  · exact same.trans x
  · exact y

theorem ran_time (ran : run j f = some a) : blockTime a.pending = blockTime j := by
  have go : ∀ (n : Nat) {entry : State} {p : Process} {a : Outcome}, drive entry n p = some a →
      blockTime entry = blockTime p.journal → blockTime a.pending = blockTime p.journal := by
    intro n
    induction n with
    | zero => intro _ _ _ h; contradiction
    | succ n ih =>
      intro entry p a done same
      rw [drive] at done
      cases act : step p <;> rw [act] at done <;> dsimp only at done
      case unsupported => contradiction
      case halt e left =>
        cases done
        unfold close
        dsimp only
        split
        · rfl
        · exact same
      case next q =>
        have t := next_time act
        exact (ih done (same.trans t.symm)).trans t
      case enter t =>
        split at done
        · contradiction
        cases ran : drive t.entry n (start t.entry t.child) <;> rw [ran] at done
        · contradiction
        next b =>
          have r := resume_time act (ih ran rfl)
          exact (ih done (same.trans r.symm)).trans r
  exact go _ (run_eval ran) rfl

/-! ### Agreement with the ordinary machine -/

omit H in
private theorem quiet_create (c : Creates p) : question p = none := by
  unfold question
  unfold Creates at c
  rw [c]
  rfl

omit H in
private theorem ordinary (c : ¬ Creates p) : moveCreate p = move p := ite_eq_right c

/-- The ordinary machine hashes nothing else before it stops at a CREATE. -/
theorem follow_within {n : Nat} (low : p.env.gas < n) :
    ∀ b ∈ (follow entry n p).asked H, b ∈ (followCreate entry n p).asked H := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    intro b hb
    rw [follow,Game.asked_bind,move_eval,move_asked] at hb
    by_cases c : Creates p
    · rw [quiet_create c,step_create c] at hb
      cases hb
    · rw [followCreate,Game.asked_bind,ordinary c,move_eval,move_asked]
      refine List.mem_append.mpr ((List.mem_append.mp hb).imp id fun hb => ?_)
      cases act : step p <;> rw [act] at hb <;> dsimp only at hb ⊢
      case halt => cases hb
      case unsupported => cases hb
      case next q => exact ih (by have := next_lt act; omega) b hb
      case enter t =>
        have came := entered_step act
        have cheap := child_gas came
        unfold runGame
        split at hb
        · cases hb
        next native =>
        rw [ite_eq_right native]
        rw [Game.asked_bind,follow_eval] at hb ⊢
        rw [follow_same (n := n) (m := t.child.gas+1) _ (start t.entry t.child)
            (show t.child.gas < n by omega) (Nat.lt_succ_self _),
          drive_eq (n := n) (m := t.child.gas+1) _ (start t.entry t.child)
            (show t.child.gas < n by omega) (Nat.lt_succ_self _)] at hb
        refine List.mem_append.mpr ((List.mem_append.mp hb).imp id fun hb => ?_)
        cases ran : drive t.entry (t.child.gas+1) (start t.entry t.child) <;> rw [ran] at hb
        · cases hb
        next a =>
          have less : (resume t a).env.gas < p.env.gas := decrease came (a := a) (drive_metered ran)
          exact ih (by omega) b hb

theorem hashed_within {f : Frame} :
    ∀ b ∈ hashed j (start j f), World.Calls.precompile f.codeAt = false →
      b ∈ (factoryGame j f).asked H := by
  intro b hb native
  rw [factoryGame,ite_eq_right (by simp [native])]
  exact follow_within (Nat.lt_succ_self _) b hb

/-- An execution of the ordinary machine is one of the richer machine too. -/
theorem drive_agrees {n : Nat} (low : p.env.gas < n) (done : drive entry n p = some a) :
    LocalCreate.drive entry n p = some a ∧
      (followCreate entry n p).asked H = (follow entry n p).asked H := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    rw [drive] at done
    have known : step p ≠ .unsupported := fun e => by rw [e] at done; contradiction
    have c : ¬ Creates p := fun c => known (step_create c)
    rw [LocalCreate.drive,step_plain c,follow,followCreate,Game.asked_bind,Game.asked_bind,ordinary c,
      move_eval]
    cases act : step p <;> rw [act] at done <;> dsimp only at done ⊢
    case halt => exact ⟨done,rfl⟩
    case unsupported => contradiction
    case next q =>
      have ⟨x,y⟩ := ih (by have := next_lt act; omega) done
      exact ⟨x,by rw [y]⟩
    case enter t =>
      have came := entered_step act
      have cheap := child_gas came
      split at done
      · contradiction
      next native =>
      have same := drive_eq (n := n) (m := t.child.gas+1) t.entry (start t.entry t.child)
        (show t.child.gas < n by omega) (Nat.lt_succ_self _)
      rw [same] at done
      unfold runGame Execution.run
      rw [ite_eq_right native,ite_eq_right native,ite_eq_right native,Game.asked_bind,Game.asked_bind,
        follow_eval,follow_eval,same,follow_same (n := n) (m := t.child.gas+1) _ (start t.entry t.child)
            (show t.child.gas < n by omega) (Nat.lt_succ_self _)]
      cases ran : drive t.entry (t.child.gas+1) (start t.entry t.child) <;> rw [ran] at done
      · contradiction
      next b =>
        have less : (resume t b).env.gas < p.env.gas := decrease came (a := b) (drive_metered ran)
        have ⟨x,y⟩ := ih (p := resume t b) (by omega) done
        exact ⟨x,by dsimp only; rw [y]⟩

theorem run_agrees (ran : run j f = some a) :
    LocalCreate.run j f = some a ∧ (factoryGame j f).asked H = hashed j (start j f) := by
  have native := run_native ran
  have e := drive_agrees (Nat.lt_succ_self _) (run_eval ran)
  rw [LocalCreate.run,factoryGame,ite_eq_right (by simp [native]),ite_eq_right (by simp [native])]
  exact e

end
end Hence.Core.Sound
