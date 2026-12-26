import Hence.Core.Storage.Run
import Hence.Core.Sound.Machine

/-! One contract among arbitrary others.

Only frames that execute the contract's own code for its own account can change
that account. Everything else at most sends it ether. So a theorem about its own
frames extends to every call tree, whoever starts it and however deep the
contract is entered. This holds for every hash and mentions no contract. -/
namespace Hence.Core.Sound
open EVM (Bytes Hash)
open World hiding Bytes
open World.Calls World.Execution Storage

/-- The time of the current block. -/
def blockTime (j : State) : Nat := j.ledger.state.timestamp.val

/-- What the world keeps for one address, apart from access lists. The block
    time is the same for all of them. -/
structure Account where
  code : Bytes
  storage : Nat → Nat
  transient : Nat → Nat
  balance : Nat
  nonce : Nat
  time : Nat

def account (me : Address) (j : State) : Account where
  code := j.ledger.code me
  storage := j.ledger.state.current me
  transient := j.ledger.state.transient me
  balance := j.ledger.balance me
  nonce := j.ledger.nonce me
  time := blockTime j

def Account.credit (s : Account) (value : Nat) : Account := {s with balance := s.balance + value}
def Account.debit (s : Account) (value : Nat) : Account := {s with balance := s.balance - value}

theorem Account.debit_credit {s : Account} {value : Nat} (has : value ≤ s.balance) : (s.debit value).credit value = s := by
  simp only [Account.credit,Account.debit,Nat.sub_add_cancel has]

/-- The account as it was before the caller of the frame `f` paid. `j` is the world after the payment. A contract that calls
    itself has paid as well, so there the balance is by the value lower than in both worlds. -/
def prior (me : Address) (j : State) (f : Frame) : Account := (account me j).debit (if f.owner = me then f.value else 0)

/-- The contract runs its own code. A delegate call into it runs elsewhere. -/
def Own (me : Address) (f : Frame) : Prop := f.owner = me ∧ f.codeAt = me

/-- A frame that can touch the account is one of its own, and the account has what the frame was
    paid. `j` is the world after the payment. -/
def Routed (me : Address) (j : State) (f : Frame) : Prop :=
  f.owner = me → f.codeAt = me ∧ f.value ≤ j.ledger.balance me

variable {me : Address} {j entry : State} {p q : Process} {t : Call} {a b : Outcome} {f : Frame}

theorem prior_own (own : f.owner = me) : prior me j f = (account me j).debit f.value := by unfold prior; rw [ite_eq_left own]
theorem prior_foreign (foreign : f.owner ≠ me) : prior me j f = account me j := by unfold prior; rw [ite_eq_right foreign]; rfl
theorem prior_paid (routed : Routed me j f) : (prior me j f).credit (if f.owner = me then f.value else 0) = account me j :=
  Account.debit_credit (by
    split
    next own => exact (routed own).2
    next => exact Nat.zero_le _)

private def Quiet (me : Address) (p : Process) : Action → Prop
  | .next q => account me q.journal = account me p.journal ∧ q.env.owner = p.env.owner
  | _ => True

private theorem advance_quiet {cost guard : Nat} {cpu : EVM.Frame} {k : State}
    (same : account me k = account me p.journal) : Quiet me p (advance p cost guard cpu k) := by
  unfold advance
  split
  · trivial
  · exact ⟨same,rfl⟩

private theorem copy_quiet (bs dst off size rest) :
    Quiet me p (copy p bs dst off size rest) := by
  unfold copy
  dsimp only
  split
  · trivial
  · exact advance_quiet rfl

private theorem refused_quiet (h : beginCall p = .refused q) : Quiet me p (.next q) := by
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

private theorem answered_quiet {t : Call} {a : Outcome} (h : beginCall p = .answered t a) :
    Quiet me p (.next (finishCall t a)) := by
  have it := answered h
  have own := (dialled it.dials).owner
  exact ⟨by rw [it.journal]; rfl,own⟩

private theorem extra_quiet (foreign : p.env.owner ≠ me) : Quiet me p (extra p) := by
  unfold extra
  dsimp only
  split <;> first
    | exact advance_quiet rfl
    | exact copy_quiet ..
    | trivial
    | skip
  all_goals split <;> first
    | exact copy_quiet ..
    | trivial
    | exact refused_quiet (by assumption)
    | exact answered_quiet (by assumption)
    | skip
  apply advance_quiet
  simp only [account,blockTime,writeTransient,Account.mk.injEq,true_and,and_true]
  funext k
  exact ite_eq_right (fun h => foreign h.1.symm)

variable [H : Hash]

private theorem step_quiet (foreign : p.env.owner ≠ me) : Quiet me p (step p) := by
  unfold step
  split
  · apply advance_quiet
    simp only [account,blockTime,patch,Account.mk.injEq,true_and,and_true]
    exact ite_eq_right (Ne.symm foreign)
  · split <;> trivial
  · trivial
  · exact extra_quiet foreign

theorem foreign_next (foreign : p.env.owner ≠ me) (h : step p = .next q) :
    account me q.journal = account me p.journal ∧ q.env.owner = p.env.owner := by
  have := step_quiet (me := me) foreign
  rwa [h] at this

/-- A foreign frame can only pay the account while entering it, and whatever
    it enters is either foreign or an own frame of the contract. -/
theorem foreign_enter (foreign : p.env.owner ≠ me) (h : step p = .enter t) :
    Routed me t.entry t.child ∧ t.suspended.env.owner = p.env.owner ∧
    account me t.suspended.journal = account me p.journal ∧
    ∃ value, account me t.entry = (account me p.journal).credit value := by
  have e := entered (entered_step h)
  have same : account me t.suspended.journal = account me p.journal := by rw [e.touch]; rfl
  refine ⟨?_,e.owner,same,?_⟩
  · intro own
    have route := e.dispatch
    unfold Frame.child at route
    split at route
    next n eq =>
      refine ⟨?_,own ▸ enter_held h (by rw [eq]; nofun)⟩
      split at route <;> try contradiction
      rw [←Option.some.inj route] at own ⊢; exact own
    next eq =>
      refine ⟨?_,own ▸ enter_held h (by rw [eq]; nofun)⟩
      rw [←Option.some.inj route] at own ⊢; exact own
    · rw [←Option.some.inj route] at own; exact absurd own foreign
  · have src : t.suspended.env.owner ≠ me := e.owner ▸ foreign
    rw [←same]
    by_cases pays : t.msg.transfer = 0 ∨ t.suspended.env.owner = t.msg.target
    · refine ⟨0,?_⟩
      simp only [account,blockTime,Ticket.entry,Ledger.transfer,ite_eq_left pays]; rfl
    · by_cases to : me = t.msg.target
      · refine ⟨t.msg.transfer,?_⟩
        simp only [account,blockTime,Ticket.entry,Ledger.transfer,ite_eq_right pays,Account.credit,
          ite_eq_right (Ne.symm src),ite_eq_left to]
        rw [←to]
      · refine ⟨0,?_⟩
        simp only [account,blockTime,Ticket.entry,Ledger.transfer,ite_eq_right pays,Account.credit,
          ite_eq_right (Ne.symm src),ite_eq_right to]
        rfl

/-- The value that a call of the machine carries is what the account receives. -/
theorem enter_paid (foreign : p.env.owner ≠ me) (h : step p = .enter t) :
    account me t.entry = (account me p.journal).credit (if me = t.child.owner then t.child.value else 0) := by
  have e := entered (entered_step h)
  have base : account me t.suspended.journal = account me p.journal := by rw [e.touch]; rfl
  have src : t.suspended.env.owner ≠ me := e.owner ▸ foreign
  have route := e.dispatch
  have paid : (if me = t.child.owner then t.child.value else 0) = if me = t.msg.target then t.msg.transfer else 0 := by
    unfold Frame.child at route
    unfold Message.transfer
    split at route
    next kind =>
      split at route <;> try contradiction
      rw [← Option.some.inj route,kind]
    next kind => rw [← Option.some.inj route,kind]
    next kind => rw [← Option.some.inj route,kind]; dsimp only; rw [ite_eq_right (Ne.symm foreign),ite_self]
  rw [paid,← base]
  by_cases pays : t.msg.transfer = 0 ∨ t.suspended.env.owner = t.msg.target
  · have none_ : (if me = t.msg.target then t.msg.transfer else 0) = 0 := by
      split
      next to => exact pays.resolve_right fun e => src (e.trans to.symm)
      · rfl
    rw [none_]
    simp only [account,blockTime,Ticket.entry,Ledger.transfer,ite_eq_left pays]; rfl
  · by_cases to : me = t.msg.target
    · rw [ite_eq_left to]
      simp only [account,blockTime,Ticket.entry,Ledger.transfer,ite_eq_right pays,Account.credit,
        ite_eq_right (Ne.symm src),ite_eq_left to]
      rw [← to]
    · rw [ite_eq_right to]
      simp only [account,blockTime,Ticket.entry,Ledger.transfer,ite_eq_right pays,Account.credit,
        ite_eq_right (Ne.symm src),ite_eq_right to]
      rfl

/-- Before the payment a contract is as foreign code has left it. -/
theorem enter_prior (foreign : p.env.owner ≠ me) (h : step p = .enter t) : prior me t.entry t.child = account me p.journal := by
  unfold prior
  rw [enter_paid foreign h]
  by_cases own : t.child.owner = me
  · rw [ite_eq_left own,ite_eq_left own.symm]; simp only [Account.credit,Account.debit,Nat.add_sub_cancel]
  · rw [ite_eq_right own,ite_eq_right (Ne.symm own)]; rfl

omit H in
theorem account_resume : account me (resume t b).journal =
    if b.exit.success then account me b.pending else account me t.suspended.journal := by
  simp only [resume,finishCall,Attempt.finish]
  split <;> rfl

/-! ### Rules of one contract -/

/-- `Inv` holds whenever other code runs. `Rel` relates the account before and
    after such code. `Meets` is the specification of one own frame. -/
structure Rules where
  Inv : Account → Prop
  Rel : Account → Account → Prop
  Meets : Inspection

/-- The calls a frame enters directly, with the worlds they start in. -/
def children (entry : State) : Nat → Process → List Call
  | 0, _ => []
  | fuel+1, p => match step p with
    | .next q => children entry fuel q
    | .enter t => t :: match run t.entry t.child with
      | none => []
      | some b => children entry fuel (resume t b)
    | _ => []

/-- Every frame that a call may lead to keeps the account within the rules, if it was within them before the caller paid. -/
def Rely (me : Address) (asked : List Bytes) (R : Rules) (gas : Nat) : Prop :=
  ∀ {e : State} {c : Frame} {b : Outcome}, c.gas < gas → Routed me e c → Sane e c → R.Inv (prior me e c) →
    (∀ x ∈ hashed e (start e c), x ∈ asked) → run e c = some b →
    R.Inv (account me b.pending) ∧ R.Rel (prior me e c) (account me b.pending)

/-- What a package proves about its own code, and nothing else. A frame may
    assume that everything it calls keeps the rules. -/
structure Disciplined (me : Address) (asked : List Bytes) (R : Rules) : Prop where
  refl : ∀ s, R.Rel s s
  trans : ∀ {s u v}, R.Rel s u → R.Rel u v → R.Rel s v
  credit : ∀ {s} v, R.Inv s → R.Inv (s.credit v) ∧ R.Rel s (s.credit v)
  frame : ∀ {j : State} {f : Frame} {a : Outcome}, Own me f → f.value ≤ j.ledger.balance me → Sane j f → R.Inv (prior me j f) →
    (∀ x ∈ hashed j (start j f), x ∈ asked) → run j f = some a → Rely me asked R f.gas →
    R.Meets j f a ∧
    (∀ t ∈ children j (f.gas+1) (start j f), Routed me t.entry t.child ∧ R.Inv (prior me t.entry t.child)) ∧
    R.Inv (account me a.pending) ∧ R.Rel (prior me j f) (account me a.pending)

/-- The specification for the frames it speaks about. -/
def Rules.protect (R : Rules) (me : Address) : Inspection := fun j f a => Own me f → R.Meets j f a

/-- One call and everything below it, including frames whose caller reverts. -/
structure Kept (R : Rules) (me : Address) (j : State) (f : Frame) (a : Outcome) : Prop where
  meets : R.protect me j f a
  nested : Watched (R.protect me) j (start j f) a
  inv : R.Inv (account me a.pending)
  rel : R.Rel (prior me j f) (account me a.pending)

variable {asked : List Bytes} {R : Rules}

/-- `Kept` for all calls with less than the given gas. -/
private def Below (me : Address) (asked : List Bytes) (R : Rules) (gas : Nat) : Prop :=
  ∀ {e : State} {c : Frame} {b : Outcome}, c.gas < gas → Routed me e c → Sane e c → R.Inv (prior me e c) →
    (∀ x ∈ hashed e (start e c), x ∈ asked) → run e c = some b → Kept R me e c b

theorem run_native (h : run j f = some a) : precompile f.codeAt = false := by
  unfold run at h
  split at h
  · contradiction
  · exact Bool.eq_false_iff.mpr (by assumption)

theorem run_eval (h : run j f = some a) : eval j (start j f) = some a := by
  unfold run at h
  split at h
  · contradiction
  · exact h

private theorem executed (h : run j f = some a) : Executed j f a :=
  ⟨run_native h,f.gas+1,run_eval h⟩

/-- The facts about one entered call that both kinds of callers need. -/
private theorem below_enter {gas : Nat} (ih : Below me asked R gas) (act : step p = .enter t)
    (fit : Fit p)
    (cap : p.env.gas ≤ gas) (routed : Routed me t.entry t.child) (inv : R.Inv (prior me t.entry t.child))
    (known : ∀ x ∈ hashed entry p, x ∈ asked) (done : eval entry p = some a) :
    ∃ b, run t.entry t.child = some b ∧ Kept R me t.entry t.child b ∧
      eval entry (resume t b) = some a ∧ (resume t b).env.gas < p.env.gas ∧ Fit (resume t b) ∧
      ∀ x ∈ hashed entry (resume t b), x ∈ asked := by
  have came := entered_step act
  rw [eval_enter came] at done
  cases ran : run t.entry t.child with
  | none => rw [ran] at done; contradiction
  | some b =>
    rw [ran] at done
    have cheap := child_gas came
    have less : (resume t b).env.gas < p.env.gas := decrease came (a := b) (metered ran)
    exact ⟨b,rfl,ih (Nat.lt_of_lt_of_le cheap cap) routed (fit.enter act) inv
      (fun x hx => known x (hashed_child act (run_native ran) cheap x hx)) ran,done,less,
      fit.resume act ran,
      fun x hx => known x (hashed_resume act ran cheap less x hx)⟩

private theorem own_walk {gas : Nat} (ih : Below me asked R gas) (fuel : Nat) (p : Process)
    (a : Outcome) (low : p.env.gas < fuel) (cap : p.env.gas ≤ gas) (fit : Fit p)
    (ok : ∀ t ∈ children entry fuel p, Routed me t.entry t.child ∧ R.Inv (prior me t.entry t.child))
    (known : ∀ x ∈ hashed entry p, x ∈ asked) (done : eval entry p = some a) :
    Watched (R.protect me) entry p a := by
  induction fuel generalizing p with
  | zero => omega
  | succ n loop =>
    rw [children] at ok
    cases act : step p with
    | unsupported => rw [eval,drive,act] at done; contradiction
    | halt e left =>
      rw [halt act] at done
      cases done
      exact .halt act
    | next q =>
      rw [act] at ok
      have less := next_lt act
      rw [eval_next act] at done
      exact .next act (loop q (by omega) (by omega) (fit.next act) ok
        (fun x hx => known x (hashed_next act less x hx)) done)
    | enter t =>
      rw [act] at ok
      have ⟨routed,inv⟩ := ok t (List.mem_cons_self ..)
      obtain ⟨b,ran,kept,rest,less,fit',later⟩ := below_enter ih act fit cap routed inv known done
      simp only [ran] at ok
      exact .enter act (executed ran) kept.meets kept.nested (loop (resume t b) (by omega) (by omega) fit'
        (fun u hu => ok u (List.mem_cons_of_mem _ hu)) later rest)

private theorem foreign_walk {gas : Nat} (D : Disciplined me asked R)
    (ih : Below me asked R gas) (fuel : Nat) (p : Process) (a : Outcome)
    (low : p.env.gas < fuel) (cap : p.env.gas ≤ gas) (fit : Fit p) (foreign : p.env.owner ≠ me)
    (first : R.Inv (account me entry)) (inv : R.Inv (account me p.journal))
    (rel : R.Rel (account me entry) (account me p.journal))
    (known : ∀ x ∈ hashed entry p, x ∈ asked) (done : eval entry p = some a) :
    Watched (R.protect me) entry p a ∧ R.Inv (account me a.pending) ∧
      R.Rel (account me entry) (account me a.pending) := by
  induction fuel generalizing p with
  | zero => omega
  | succ n loop =>
    cases act : step p with
    | unsupported => rw [eval,drive,act] at done; contradiction
    | halt e left =>
      rw [halt act] at done
      cases done
      refine ⟨.halt act,?_⟩
      unfold close
      dsimp only
      split
      · exact ⟨inv,rel⟩
      · exact ⟨first,D.refl _⟩
    | next q =>
      have less := next_lt act
      obtain ⟨same,owner⟩ := foreign_next foreign act
      rw [eval_next act] at done
      have ⟨tree,rest⟩ := loop q (by omega) (by omega) (fit.next act) (owner ▸ foreign) (same ▸ inv) (same ▸ rel)
        (fun x hx => known x (hashed_next act less x hx)) done
      exact ⟨.next act tree,rest⟩
    | enter t =>
      obtain ⟨routed,owner,same,_⟩ := foreign_enter foreign act
      have paid := enter_prior foreign act
      obtain ⟨b,ran,kept,rest,less,fit',later⟩ :=
        below_enter ih act fit cap routed (paid ▸ inv) known done
      have after : R.Inv (account me (resume t b).journal) ∧
          R.Rel (account me entry) (account me (resume t b).journal) := by
        rw [account_resume]
        split
        · exact ⟨kept.inv,D.trans rel (paid ▸ kept.rel)⟩
        · rw [same]; exact ⟨inv,rel⟩
      have ⟨tree,rest⟩ := loop (resume t b) (by omega) (by omega) fit'
        (show t.suspended.env.owner ≠ me from owner ▸ foreign) after.1 after.2 later rest
      exact ⟨.enter act (executed ran) kept.meets kept.nested tree,rest⟩

private theorem below (D : Disciplined me asked R) (gas : Nat) : Below me asked R gas := by
  induction gas with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro e c b cheap routed sane inv known ran
    have cap : (start e c).env.gas ≤ n := Nat.le_of_lt_succ cheap
    by_cases own : c.owner = me
    · have rely : Rely me asked R c.gas := fun h r s i k d =>
        have kept := ih (Nat.lt_of_lt_of_le h cap) r s i k d
        ⟨kept.inv,kept.rel⟩
      obtain ⟨meets,ok,inv',rel⟩ := D.frame ⟨own,(routed own).1⟩ (routed own).2 sane inv known ran rely
      exact ⟨fun _ => meets,own_walk ih _ _ _ (Nat.lt_succ_self _) cap sane.start ok known (run_eval ran),
        inv',rel⟩
    · have same : prior me e c = account me e := prior_foreign own
      rw [same] at inv
      have ⟨tree,inv',rel⟩ := foreign_walk D ih _ _ _ (Nat.lt_succ_self _) cap sane.start own inv inv
        (D.refl _) known (run_eval ran)
      rw [← same] at rel
      exact ⟨fun h => absurd h.1 own,tree,inv',rel⟩

/-- Any call in any world keeps the rules of the contract, and every own frame
    in its call tree meets the specification. -/
theorem Disciplined.call (D : Disciplined me asked R) (routed : Routed me j f) (sane : Sane j f)
    (inv : R.Inv (prior me j f)) (known : ∀ x ∈ hashed j (start j f), x ∈ asked)
    (ran : run j f = some a) : Kept R me j f a :=
  below D (f.gas+1) (Nat.lt_succ_self _) routed sane inv known ran

private theorem seen_drive {n : Nat} (done : drive entry n p = some a) :
    p.observations.length ≤ a.observed.length := by
  induction n generalizing p with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at done
    cases act : step p with
    | unsupported => rw [act] at done; contradiction
    | halt => rw [act] at done; cases done; exact Nat.le_refl _
    | next q => rw [act] at done; rw [←historyNext act]; exact ih done
    | enter t =>
      rw [act] at done
      dsimp only at done
      split at done
      · contradiction
      cases child : drive t.entry n (start t.entry t.child) with
      | none => rw [child] at done; contradiction
      | some b =>
        rw [child] at done
        have : (t.suspended.observations ++ _).length ≤ _ := ih (p := resume t b) done
        rw [historyEnter act,List.length_append] at this
        omega

/-- A frame without observations entered nothing. -/
theorem children_quiet {n : Nat} (low : p.env.gas < n) (done : eval entry p = some a)
    (quiet : a.observed = []) : children entry n p = [] := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [children]
    cases act : step p with
    | unsupported => rfl
    | halt => rfl
    | next q =>
      have := next_lt act
      rw [eval_next act] at done
      exact ih (by omega) done
    | enter t =>
      have came := entered_step act
      rw [eval_enter came] at done
      cases ran : run t.entry t.child with
      | none => rw [ran] at done; contradiction
      | some b =>
        rw [ran] at done
        have : (t.suspended.observations ++ _ :: b.observed).length ≤ _ := seen_drive done
        rw [quiet] at this
        simp at this

end Hence.Core.Sound
