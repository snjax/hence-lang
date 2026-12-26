import Hence.Core.Sound.Calls

/-! Addresses without a contract.

An account without code has no transient storage at the start of a transaction,
and nobody can give it any before a contract is created there. A constructor
therefore starts with empty transient storage. -/
namespace Hence.Core.Sound
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage

variable {me : Address} {j entry : State} {p q : Process} {t : Call} {a : Outcome} {f : Frame}

/-- Nothing is left in the transient storage of an unused address. -/
def Vacant (x : Account) : Prop := x.code = [] → x.nonce = 0 → x.transient = fun _ => 0

/-- The frame still runs the same code for the same account. -/
def Stays (p q : Process) : Prop := q.env.owner = p.env.owner ∧ q.env.codeAt = p.env.codeAt

private def Remains (p : Process) : Action → Prop
  | .next q => Stays p q
  | _ => True

private theorem advance_remains {cost guard : Nat} {cpu : EVM.Frame} {k : State} :
    Remains p (advance p cost guard cpu k) := by
  unfold advance
  split
  · trivial
  · exact ⟨rfl,rfl⟩

private theorem copy_remains (bs dst off size rest) :
    Remains p (copy p bs dst off size rest) := by
  unfold copy
  dsimp only
  split
  · trivial
  · exact advance_remains

private theorem refused_remains (h : beginCall p = .refused q) : Stays p q := by
  replace h := begin_refused h
  unfold dial at h
  dsimp only at h
  split at h <;> try contradiction
  simp only [invoke] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨rfl,rfl⟩

private theorem answered_remains {t : Call} {a : Outcome} (h : beginCall p = .answered t a) :
    Stays p (finishCall t a) := by
  have it := answered h
  have same := (dialled_shape it.dials).1
  exact ⟨(dialled it.dials).owner,show t.suspended.env.codeAt = _ by rw [same]⟩

private theorem extra_remains : Remains p (extra p) := by
  unfold extra
  dsimp only
  split <;> first
    | exact advance_remains
    | exact copy_remains ..
    | trivial
    | skip
  all_goals split <;> first
    | exact advance_remains
    | exact copy_remains ..
    | trivial
    | exact refused_remains (by assumption)
    | exact answered_remains (by assumption)

section
variable [H : Hash]

private theorem step_remains : Remains p (step p) := by
  unfold step
  split
  · exact advance_remains
  · split <;> trivial
  · trivial
  · exact extra_remains

/-- What a CREATE does to the world. -/
theorem create_world {value off size : Nat} {stack : List Nat}
    (h : LocalCreate.create p value off size stack = .next q) : Stays p q ∧
      let addr := EVM.Create.address p.env.owner (p.journal.ledger.nonce p.env.owner)
      let k := LocalCreate.attempt p.journal p.env.owner addr
      (q.journal = p.journal ∨ q.journal = k ∨
        ∃ code post, q.journal = LocalCreate.install k p.env.owner addr value code post) := by
  unfold LocalCreate.create at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · cases h; exact ⟨⟨rfl,rfl⟩,.inl rfl⟩
  split at h
  · cases h; exact ⟨⟨rfl,rfl⟩,.inr (.inl rfl)⟩
  have ⟨_,_,_,_,world⟩ := finish_next h
  refine ⟨?_,.inr world⟩
  unfold LocalCreate.finish at h
  split at h
  · dsimp only at h
    split at h <;> (cases h; exact ⟨rfl,rfl⟩)
  · cases h; exact ⟨rfl,rfl⟩
  · cases h; exact ⟨rfl,rfl⟩
  · contradiction

theorem create_step (c : Creates p) (h : LocalCreate.step p = .next q) :
    ∃ value off size rest, p.cpu.stack = value :: off :: size :: rest ∧
      LocalCreate.create p value off size rest = .next q := by
  unfold Creates at c
  rw [LocalCreate.step,ite_eq_left c] at h
  split at h
  next value off size rest stk => exact ⟨value,off,size,rest,stk,h⟩
  · contradiction

theorem top_stays (h : LocalCreate.step p = .next q) : Stays p q := by
  by_cases c : Creates p
  · obtain ⟨_,_,_,_,_,h⟩ := create_step c h
    exact (create_world h).1
  · rw [step_plain c] at h
    have := step_remains (p := p)
    rwa [h] at this

theorem run_code (ran : run j f = some a) : a.pending.ledger.code = j.ledger.code :=
  (watchRun (protect := fun _ _ _ => True) (images := j.ledger.code) (fun _ _ => trivial) rfl ran).2.2

/-- Running nothing changes nothing. -/
theorem step_empty (empty : image p = []) : step p = .halt (.returned []) p.env.gas := by
  unfold step EVM.Storage.step EVM.step
  rw [empty]
  rfl

/-- An address without code keeps everything but its ether. -/
private def still : Rules where
  Inv x := x.code = []
  Rel x y := y.code = x.code ∧ y.nonce = x.nonce ∧ y.transient = x.transient
  Meets _ _ _ := True

private theorem empty_disciplined (asked : List Bytes) : Disciplined me asked still where
  refl _ := ⟨rfl,rfl,rfl⟩
  trans := fun ⟨a,b,c⟩ ⟨d,e,f⟩ => ⟨d.trans a,e.trans b,f.trans c⟩
  credit := fun _ h => ⟨h,rfl,rfl,rfl⟩
  frame := by
    intro j f a own _ _ inv _ ran _
    have stop := step_empty (p := start j f) (by
      change j.ledger.code f.codeAt = []
      rw [own.2]; exact inv)
    have done := run_eval ran
    rw [halt stop] at done
    cases done
    refine ⟨trivial,?_,inv,rfl,rfl,rfl⟩
    rw [children,stop]
    exact fun _ m => absurd m List.not_mem_nil

/-- One instruction of the outer frame. -/
private theorem vacant_next (plain : p.env.codeAt = p.env.owner)
    (vacant : Vacant (account me p.journal)) (h : LocalCreate.step p = .next q) :
    Vacant (account me q.journal) := by
  by_cases c : Creates p
  · obtain ⟨value,off,size,rest,_,h⟩ := create_step c h
    obtain ⟨_,world⟩ := create_world h
    dsimp only at world
    generalize EVM.Create.address p.env.owner (p.journal.ledger.nonce p.env.owner) = addr at world
    have attempt : Vacant (account me (LocalCreate.attempt p.journal p.env.owner addr)) := by
      intro code nonce
      change (if me = p.env.owner then _ else _) = 0 at nonce
      split at nonce
      · contradiction
      · exact vacant code nonce
    rcases world with e | e | ⟨code,post,e⟩
    · rw [e]; exact vacant
    · rw [e]; exact attempt
    · rw [e]
      generalize LocalCreate.attempt p.journal p.env.owner addr = k at attempt
      intro empty nonce
      change (if me = addr then code else (k.ledger.transfer _ _ _).code me) = [] at empty
      change (if me = addr then 1 else (k.ledger.transfer _ _ _).nonce me) = 0 at nonce
      change (k.ledger.transfer _ _ _).state.transient me = _
      split at nonce
      · contradiction
      next other =>
        rw [ite_eq_right other] at empty
        unfold Ledger.transfer at empty nonce ⊢
        split at empty <;> split at nonce <;> try contradiction
        all_goals split <;> exact attempt empty nonce
  · rw [step_plain c] at h
    by_cases own : p.env.owner = me
    · intro empty _
      change q.journal.ledger.code me = [] at empty
      rw [next_code h,← own,← plain] at empty
      rw [step_empty empty] at h
      contradiction
    · rw [(foreign_next own h).1]; exact vacant

private theorem vacant_call {asked : List Bytes} {b : Outcome} (plain : p.env.codeAt = p.env.owner)
    (vacant : Vacant (account me p.journal))
    (h : step p = .enter t) (fit : Fit p) (ran : run t.entry t.child = some b)
    (known : ∀ x ∈ hashed t.entry (start t.entry t.child), x ∈ asked) :
    Vacant (account me (resume t b).journal) := by
  have code : (resume t b).journal.ledger.code = p.journal.ledger.code := by
    have := child_code h
    have e := entered (entered_step h)
    change (b.finish t.suspended.journal).ledger.code = _
    unfold Attempt.finish
    split
    · exact (run_code ran).trans this
    · rw [e.touch]; rfl
  intro empty nonce
  have before : p.journal.ledger.code me = [] := by
    rw [← code]; exact empty
  have foreign : p.env.owner ≠ me := by
    intro own
    have quiet := step_empty (p := p) (by
      change p.journal.ledger.code p.env.codeAt = []
      rw [plain,own]
      exact before)
    rw [quiet] at h
    contradiction
  obtain ⟨routed,_,same,_⟩ := foreign_enter foreign h
  have paid := enter_prior foreign h
  have kept := (empty_disciplined (me := me) asked).call routed (fit.enter h)
    (show (prior me t.entry t.child).code = [] by rw [paid]; exact before) known ran
  have after : (account me (resume t b).journal).nonce = (account me p.journal).nonce ∧
      (account me (resume t b).journal).transient = (account me p.journal).transient := by
    rw [account_resume]
    split
    · have ⟨_,n,t⟩ := kept.rel
      rw [paid] at n t
      exact ⟨n,t⟩
    · rw [same]; exact ⟨rfl,rfl⟩
  rw [after.2]
  exact vacant before (after.1 ▸ nonce)

/-- Where the outer frame stands when it creates a contract. -/
structure Point (asked : List Bytes) (entry : State) (n : Nat) (p x q : Process) (later : List Talk) : Prop
    where
  creates : Creates x
  step : LocalCreate.step x = .next q
  fit : Fit x
  stays : Stays p x
  time : blockTime x.journal = blockTime p.journal
  vacant : ∀ me, (∀ me, Vacant (account me p.journal)) → Vacant (account me x.journal)
  asks : ∀ b ∈ (moveCreate x).asked H, b ∈ asked
  rest : ∃ m, later = talks m q ∧ (∀ b ∈ (followCreate entry m q).asked H, b ∈ asked) ∧
    ∀ o, LocalCreate.drive entry n p = some o → LocalCreate.drive entry m q = some o

omit H in
theorem Stays.trans {p q r : Process} (a : Stays p q) (b : Stays q r) : Stays p r :=
  ⟨b.1.trans a.1,b.2.trans a.2⟩

omit H in
theorem Stays.plain {p q : Process} (h : Stays p q) (e : p.env.codeAt = p.env.owner) :
    q.env.codeAt = q.env.owner := h.2.trans (e.trans h.1.symm)

private theorem resume_stays {b : Outcome} (h : step p = .enter t) : Stays p (resume t b) := by
  have came := entered_step h
  replace came := (begin_entered came).1
  unfold dial at came
  dsimp only at came
  split at came <;> try contradiction
  simp only [invoke] at came
  split at came <;> try contradiction
  split at came <;> try contradiction
  split at came <;> try contradiction
  cases came
  exact ⟨rfl,rfl⟩

theorem talks_point {asked : List Bytes} {n : Nat} {before later : List Talk} {x : Process}
    (plain : p.env.codeAt = p.env.owner) (fit : Fit p)
    (known : ∀ b ∈ (followCreate entry n p).asked H, b ∈ asked)
    (split_ : talks n p = before ++ ⟨x,.created q⟩ :: later) : Point asked entry n p x q later := by
  induction n generalizing p before with
  | zero => cases before <;> contradiction
  | succ n ih =>
    have facts := talks_known fit known
    rw [talks] at split_ facts
    rw [followCreate,Game.asked_bind,moveCreate_eval] at known
    cases act : LocalCreate.step p <;> rw [act] at split_ known facts <;> dsimp only at split_ known facts
    case halt => cases before <;> contradiction
    case unsupported => cases before <;> contradiction
    case next r =>
      have tail := fun b m => known b (List.mem_append_right _ m)
      have go {bs : List Talk} (e : talks n r = bs ++ ⟨x,.created q⟩ :: later) :
          Point asked entry (n+1) p x q later := by
        have one := top_stays act
        have h := ih (one.plain plain) (top_fit fit act) tail e
        obtain ⟨m,l,a,d⟩ := h.rest
        exact ⟨h.creates,h.step,h.fit,one.trans h.stays,h.time.trans (top_time act),
          fun me v => h.vacant me fun me => vacant_next plain (v me) act,h.asks,
          m,l,a,fun o e => d o (by rw [LocalCreate.drive,act] at e; exact e)⟩
      split at split_
      next c =>
        cases before with
        | nil =>
          obtain ⟨e,l⟩ := List.cons.inj split_
          cases e
          exact ⟨c,act,fit,⟨rfl,rfl⟩,rfl,fun me v => v me,fun b m => known b (List.mem_append_left _ m),
            n,l.symm,tail,fun o e => by rw [LocalCreate.drive,act] at e; exact e⟩
        | cons y ys => exact go (List.cons.inj split_).2
      split at split_
      · cases before with
        | nil => cases (List.cons.inj split_).1
        | cons y ys => exact go (List.cons.inj split_).2
      · cases before with
        | nil => cases (List.cons.inj split_).1
        | cons y ys => exact go (List.cons.inj split_).2
      · exact go split_
    case enter t =>
      have go := top_enter act
      rw [Game.asked_bind,runGame_eval] at known
      cases ran : run t.entry t.child <;> rw [ran] at split_ known facts
      · cases before <;> contradiction
      next b =>
      cases before with
      | nil => cases (List.cons.inj split_).1
      | cons y ys =>
        have one : Stays p (resume t b) := resume_stays go
        have h := ih (p := resume t b) (one.plain plain) (fit.resume go ran)
          (fun b m => known b (List.mem_append_right _ (List.mem_append_right _ m)))
          (List.cons.inj split_).2
        obtain ⟨m,l,a,d⟩ := h.rest
        have ⟨_,_,mine⟩ := facts _ List.mem_cons_self t b rfl
        exact ⟨h.creates,h.step,h.fit,one.trans h.stays,h.time.trans (resume_time go (ran_time ran)),
          fun me v => h.vacant me fun me => vacant_call plain (v me) go fit ran mine,h.asks,
          m,l,a,fun o e => d o (by
            rw [LocalCreate.drive,act] at e
            simp only [ran] at e
            exact e)⟩

/-- The checkpoint matters only for a frame that fails. -/
theorem drive_entry {n : Nat} {j k : State} {o : Outcome} (done : LocalCreate.drive j n p = some o)
    (good : o.exit.success = true) : LocalCreate.drive k n p = some o := by
  induction n generalizing p with
  | zero => contradiction
  | succ n ih =>
    rw [LocalCreate.drive] at done ⊢
    cases act : LocalCreate.step p <;> rw [act] at done <;> dsimp only at done ⊢
    case unsupported => contradiction
    case next => exact ih done
    case halt e left =>
      cases done
      unfold close at good ⊢
      dsimp only at good ⊢
      rw [ite_eq_left good,ite_eq_left good]
    case enter t =>
      cases ran : run t.entry t.child <;> rw [ran] at done
      · contradiction
      · exact ih done

theorem follow_entry {n : Nat} {j k : State} :
    (followCreate j n p).asked H = (followCreate k n p).asked H := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [followCreate,followCreate,Game.asked_bind,Game.asked_bind]
    congr 1
    cases (moveCreate p).eval H <;> dsimp only <;> try rfl
    case next => exact ih
    case enter t =>
      rw [Game.asked_bind,Game.asked_bind]
      congr 1
      cases (runGame t.entry t.child).eval H
      · rfl
      · exact ih

end
end Hence.Core.Sound
