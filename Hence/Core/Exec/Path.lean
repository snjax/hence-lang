import Hence.Core.Exec.Heard
import Hence.Core.Exec.Create
import Hence.Core.Exec.Aid
import Hence.Core.Sound.Contained

/-! One frame that calls other contracts, followed symbolically.

`Open.Path` lists what the frame did and what it was told. The executor
describes every such path, whatever the answers were, as long as they are
`Open.Fair`. -/
namespace Hence.Core.Exec
open EVM World World.Execution
open World.Calls hiding data
open Sound (Own Routed Rules account account_resume prior blockTime Creates)
open Open (Sized CodeStays Fair Fairly)
set_option maxRecDepth 4000

variable {c : Code} {s t : Sym} {ls : List Leaf}

/-! ### Symbolic steps -/

/-- A call of an account without code ends at once. It returns nothing and all of its gas. -/
theorem run_empty [EVM.Hash] {j : State} {f : World.Frame} {b : Outcome} (none_ : Execution.image (start j f) = [])
    (ran : Execution.run j f = some b) : b.gasLeft = f.gas ∧ b.exit = .returned [] ∧ b.pending.ledger = j.ledger := by
  have stop : Execution.step (start j f) = .halt (.returned []) f.gas := by
    unfold Execution.step
    rw [EVM.Storage.step,EVM.step]
    dsimp only
    rw [none_]
    rfl
  have done := Sound.run_eval ran
  rw [eval,Execution.drive,stop] at done
  cases done
  exact ⟨rfl,rfl,rfl⟩

/-- The parts of a state that only a call changes. -/
structure Same (s t : Sym) : Prop where
  sent : t.sent = s.sent
  outer : t.outer = s.outer
  epoch : t.epoch = s.epoch
  brief : ∃ more, t.twrites = more ++ s.twrites
  aids : t.aids = s.aids

set_option maxHeartbeats 800000 in
private theorem special_go {cost guard n : Nat} {st : List W} (h : symSpecial c s n st = .go cost guard t) :
    (Same s t ∧ t.fuel = s.fuel) ∧ n ≠ 0xf1 ∧ n ≠ 0xf4 ∧ n ≠ 0xfa := by
  unfold symSpecial at h
  split at h
  all_goals
    try unfold symRare at h
    try unfold symAnswer at h
    try unfold symCode at h
    try unfold symCopy at h
    try unfold symMove at h
    try unfold Sym.lay at h
    try unfold symPower at h
    try unfold symStore at h
    try unfold symHalt at h
    try unfold symJump at h
    try unfold Sym.pin at h
    try unfold symCall at h
    try unfold symMake at h
    try dsimp only at h
    repeat' first
      | contradiction
      | (cases h; exact ⟨⟨⟨rfl,rfl,rfl,⟨[],rfl⟩,rfl⟩,rfl⟩,by decide,by decide,by decide⟩)
      | (cases h; exact ⟨⟨⟨rfl,rfl,rfl,⟨[_],rfl⟩,rfl⟩,rfl⟩,by decide,by decide,by decide⟩)
      | (unfold symAid at h; dsimp only at h)
      | (unfold symEcho at h; dsimp only at h)
      | (with_reducible replace h := symEther_call h
         rcases h with h | ⟨_,h⟩ | h)
      | split at h

/-- What an ordinary instruction leaves alone. -/
theorem symStep_go {cost guard : Nat} (h : symStep c s = .go cost guard t) :
    Same s t ∧ t.fuel = s.fuel := by
  unfold symStep at h
  split at h
  · contradiction
  dsimp only at h
  repeat' first
    | contradiction
    | (cases h; exact ⟨⟨rfl,rfl,rfl,⟨[],rfl⟩,rfl⟩,rfl⟩)
    | exact (special_go h).1
    | (unfold symLog at h; dsimp only at h)
    | split at h

theorem symStep_byte (h : ∀ why, symStep c s ≠ .stuck why) : ∃ b, c.byte s.pc = some b := by
  unfold symStep at h
  split at h
  · exact absurd rfl (h _)
  · next b e => exact ⟨b,e⟩

/-- What the executor does at a call instruction, other than to give up: it makes the call, asks something first, or ends the frame. -/
def Move.leaves : Move → Prop
  | .call .. | .aid .. | .copy .. | .ask _ | .stop .. => True
  | _ => False

theorem symEcho_leaves {g i n out m : W} {r : List W} :
    (∃ why, symEcho s g i n out m r = .stuck why) ∨ ∃ k : Move, k.leaves ∧ symEcho s g i n out m r = k := by
  unfold symEcho
  dsimp only
  repeat' first
    | split
    | exact .inl ⟨_,rfl⟩
    | exact .inr ⟨.copy _ _,trivial,rfl⟩

theorem symCall_leaves {o : Outside} {static : Bool} {g a v i n out m : W} {r : List W} :
    (∃ why, symCall o s static g a v i n out m r = .stuck why) ∨
      ∃ k : Move, k.leaves ∧ symCall o s static g a v i n out m r = k := by
  unfold symCall
  repeat' first
    | exact .inl ⟨_,rfl⟩
    | exact .inr ⟨.call _ _,trivial,rfl⟩
    | exact .inr ⟨.aid _ _ _ _ _,trivial,rfl⟩
    | exact symEcho_leaves
    | (unfold symAid; dsimp only)
    | split

theorem symEther_leaves {v : W} {k : Move} (call : (∃ why, k = .stuck why) ∨ ∃ m : Move, m.leaves ∧ k = m) :
    (∃ why, symEther s v k = .stuck why) ∨ ∃ m : Move, m.leaves ∧ symEther s v k = m := by
  unfold symEther
  repeat' first
    | exact call
    | exact .inr ⟨.ask _,trivial,rfl⟩
    | exact .inr ⟨.stop _ _ _,trivial,rfl⟩
    | split

set_option maxHeartbeats 800000 in
/-- A call instruction is never executed as anything else. -/
theorem symStep_remote {b : UInt8} (at_ : c.byte s.pc = some b)
    (op : b.toNat = 0xf1 ∨ b.toNat = 0xf4 ∨ b.toNat = 0xfa) :
    (∃ why, symStep c s = .stuck why) ∨ ∃ m : Move, m.leaves ∧ symStep c s = m := by
  have to : symStep c s = symSpecial c s b.toNat s.stack := by
    unfold symStep
    rw [at_]
    rcases op with op | op | op <;> (dsimp only; rw [op]; rfl)
  rw [to]
  rcases op with op | op | op <;> rw [op] <;> unfold symSpecial <;>
    (split
     all_goals
      repeat' first
        | exact .inl ⟨_,rfl⟩
        | exact symCall_leaves
        | exact symEther_leaves symCall_leaves
        | contradiction
        | split)

theorem symStep_hash {b : UInt8} (at_ : c.byte s.pc = some b) (op : b.toNat = 0x20) {cost : Nat}
    {k : Kind} {data : Out} : symStep c s ≠ .stop cost k data := by
  have to : symStep c s = symSpecial c s b.toNat s.stack := by
    unfold symStep
    rw [at_]
    dsimp only; rw [op]; rfl
  rw [to,op]
  intro h
  unfold symSpecial at h
  split at h
  all_goals
    try unfold symRare at h
    try unfold symAnswer at h
    try unfold symCode at h
    try unfold symCopy at h
    try unfold symMove at h
    try unfold Sym.lay at h
    try unfold symPower at h
    try unfold symStore at h
    try unfold symHalt at h
    try unfold symJump at h
    try unfold Sym.pin at h
    try unfold symCall at h
    try unfold symMake at h
    try dsimp only at h
    repeat' first
      | contradiction
      | (unfold symAid at h; dsimp only at h)
      | (unfold symEcho at h; dsimp only at h)
      | (with_reducible replace h := symEther_call h
         rcases h with h | ⟨_,h⟩ | h)
      | split at h

theorem symStep_sha3 {b : UInt8} (at_ : c.byte s.pc = some b) (op : b.toNat = 0x20) :
    (∃ why, symStep c s = .stuck why) ∨ ∃ off n r k d sp g args t, s.stack = off :: n :: r ∧ n.count s.path = some k ∧
      s.view off k = some (d,sp,g) ∧ symStep c s = .go (30+6*words k+g) 0 t ∧ t.stack = .hash args :: r := by
  have to : symStep c s = symSpecial c s b.toNat s.stack := by
    unfold symStep
    rw [at_]
    dsimp only; rw [op]; rfl
  rw [to,op]
  match s.stack with
  | [] | [_] => exact .inl ⟨_,rfl⟩
  | off :: n :: r =>
    rw [show symSpecial c s 0x20 (off :: n :: r) = match n.count s.path with
      | some k => match s.view off k with
        | some (d,t,g) =>
          if dearest < off.strain k then .stuck tooDear else
          if longest < k/32 then .stuck "a hash of more than 8192 bytes" else
          match Mem.toArgs (k/32) d with
          | some args => .go (30+6*words k+g) 0 {(s.step (.hash args :: r)).laid t with asks := args :: s.asks}
          | none => .stuck "hash of partial words or of too many"
        | none => .stuck "symbolic hash range"
      | none => .stuck "symbolic hash range" from rfl]
    split
    · next k hk =>
      split
      · next d sp g e =>
        split
        · exact .inl ⟨_,rfl⟩
        split
        · exact .inl ⟨_,rfl⟩
        split
        · next args _ => exact .inr ⟨off,n,r,k,d,sp,g,args,_,rfl,hk,e,rfl,rfl⟩
        · exact .inl ⟨_,rfl⟩
      · exact .inl ⟨_,rfl⟩
    · exact .inl ⟨_,rfl⟩

theorem Same.trans {u : Sym} (a : Same s t) (b : Same t u) : Same s u :=
  ⟨b.sent.trans a.sent,b.outer.trans a.outer,b.epoch.trans a.epoch,
    have ⟨x,h⟩ := a.brief; have ⟨y,k⟩ := b.brief; ⟨y ++ x,by rw [k,h,List.append_assoc]⟩,b.aids.trans a.aids⟩

theorem Same.refl (s : Sym) : Same s s := ⟨rfl,rfl,rfl,⟨[],rfl⟩,rfl⟩

theorem tidy_same {c : Code} : Same s (s.tidy c) ∧ (s.tidy c).fuel = s.fuel := by
  have a : Same s s.settle ∧ s.settle.fuel = s.fuel := by
    unfold Sym.settle; split <;> exact ⟨⟨rfl,rfl,rfl,⟨[],rfl⟩,rfl⟩,rfl⟩
  have b (s : Sym) : Same s (s.label c) ∧ (s.label c).fuel = s.fuel := by
    unfold Sym.label
    split
    · split <;> exact ⟨⟨rfl,rfl,rfl,⟨[],rfl⟩,rfl⟩,rfl⟩
    · exact ⟨⟨rfl,rfl,rfl,⟨[],rfl⟩,rfl⟩,rfl⟩
  exact ⟨a.1.trans (b _).1,(b _).2.trans a.2⟩

theorem named_same (is : List Nat) : Same s (s.named is) ∧ (s.named is).fuel = s.fuel := by
  have one (s : Sym) (i : Nat) : Same s (s.nameAt i) ∧ (s.nameAt i).fuel = s.fuel := by
    unfold Sym.nameAt
    split
    · exact ⟨.refl _,rfl⟩
    · exact ⟨.refl _,rfl⟩
    · exact ⟨.refl _,rfl⟩
    · split <;> exact ⟨⟨rfl,rfl,rfl,⟨[],rfl⟩,rfl⟩,rfl⟩
  induction is generalizing s with
  | nil => exact ⟨.refl _,rfl⟩
  | cons i is ih => exact ⟨(one s i).1.trans (ih (s := s.nameAt i)).1,(ih (s := s.nameAt i)).2.trans (one s i).2⟩

/-! ### Phases -/

section
variable [H : Hash] {P : Package} {asked : List EVM.Bytes} {me : Address} {φ χ : Phase} {ρ σ : Val} {p q : Process}

/-- What stays the same while a frame runs. -/
structure Scene (P : Package) (asked : List EVM.Bytes) (me : Address) (φ : Phase) (ρ : Val) : Prop where
  owner : ρ.frame.owner = me
  body : ρ.frame.codeAt = me
  at_ : P.At asked (prior me ρ.base ρ.frame) φ
  tick : P.Ticks (blockTime ρ.base)
  /-- The storage was empty before the contract. -/
  bare : ρ.left = fun _ => 0
  /-- The limit of the transaction bounds the gas of every frame, see `Sound.allowance`. -/
  deep : ρ.frame.gas ≤ Sound.allowance ρ.base.depth

theorem Scene.agree {n : Nat} (h : Scene P asked me φ ρ) (a : Agree n ρ σ) : Scene P asked me φ σ :=
  ⟨by rw [a.frame]; exact h.owner,by rw [a.frame]; exact h.body,by rw [a.base,a.frame]; exact h.at_,
    by rw [a.base]; exact h.tick,a.left.trans h.bare,by rw [a.frame,a.base]; exact h.deep⟩

/-- A phase is a matter of the code and of the storage alone, and more ether does no harm. -/
theorem at_same {x y : Sound.Account} (h : P.At asked x φ) (code : y.code = x.code)
    (storage : y.storage = x.storage) (transient : y.transient = x.transient)
    (ether : P.spec.owes ≠ none → x.balance ≤ y.balance) : P.At asked y φ := by
  have lock : P.lock y = P.lock x := by unfold Package.lock; rw [transient]
  refine ⟨by rw [code]; exact h.code,by rw [code]; exact h.fixed,by rw [storage]; exact h.words,by rw [transient]; exact h.brief,by rw [transient]; exact h.quiet,h.keyed,?_,
    fun s e => .known fun owes => (h.covered s e).more (ether owes)⟩
  have := h.phase
  match φ with
  | .idle _ | .busy none | .busy (some _) => dsimp only at this ⊢; rw [lock]; first | exact this | (rw [storage]; exact this)

omit H in
theorem latest_over [Hash] {k v : Nat} {ws : Writes} (h : ws.latest k = some v) (f : Nat → Nat) :
    ws.over ρ f k = v := by
  induction ws with
  | nil => contradiction
  | cons w ws ih =>
    unfold Writes.latest at h
    change (if k = w.1.den ρ then w.2.den ρ else Writes.over ρ ws f k) = v
    split at h
    · next n e =>
      rw [num_den (ρ := ρ) e]
      split at h
      · next same => rw [ite_eq_left same.symm]; exact num_den h
      · next other => rw [ite_eq_right (Ne.symm other)]; exact ih h
    · contradiction

/-- A frame that has written only the lock leaves the rest of the transient storage empty. -/
theorem quiet_phase (sc : Scene P asked me φ ρ) (at_ : At ρ s p) (kept : Kept ρ s) {g : Nat} (guard : P.guard = some g)
    (only : s.twrites.only g = true) (k : Nat) (other : P.guard ≠ some k) : (account me p.journal).transient k = 0 := by
  have own := sc.owner
  subst own
  have brief : p.journal.ledger.state.transient ρ.frame.owner = _ := at_.links.tstore
  change p.journal.ledger.state.transient ρ.frame.owner k = 0
  rw [brief,kept.eq,over_other only fun e => other (guard.trans (congrArg some e.symm))]
  exact sc.at_.quiet k other

/-- The phase during a call when the lock is taken, whatever the frame has paid. -/
theorem shut_phase (sc : Scene P asked me φ ρ) (wf : ρ.WF) (at_ : At ρ s p) (kept : Kept ρ s)
    {helps : List Help} (shut : (P.outside helps).shut s = true) (paid : Nat) :
    P.At asked ((account me p.journal).debit paid) (.busy none) := by
  have l := at_.links
  have own := sc.owner
  subst own
  have base := sc.at_.code
  have brief : p.journal.ledger.state.transient ρ.frame.owner = _ := l.tstore
  refine ⟨?_,nofun,?_,?_,?_,nofun,?_,nofun⟩
  · have := l.body
    rw [sc.body] at this
    change P.Image (p.journal.ledger.code ρ.frame.owner)
    rw [this]; exact base
  · intro k lt
    change p.journal.ledger.state.current ρ.frame.owner k < _
    rw [l.store]; exact over_lt wf (wf.store s.epoch) _ k lt
  · intro k lt
    change p.journal.ledger.state.transient ρ.frame.owner k < _
    rw [brief]; exact over_lt wf (wf.tstore s.epoch) _ k lt
  · unfold Outside.shut at shut
    dsimp only [Package.outside] at shut
    split at shut
    · next g guard => exact quiet_phase sc at_ kept guard ((Bool.and_eq_true _ _).mp shut).1
    · contradiction
  · unfold Outside.shut at shut
    dsimp only [Package.outside] at shut ⊢
    split at shut
    · next g guard =>
      replace shut := ((Bool.and_eq_true _ _).mp shut).2
      split at shut
      · next v e =>
        have lock : P.lock ((account ρ.frame.owner p.journal).debit paid) = v := by
          unfold Package.lock
          rw [guard]
          change p.journal.ledger.state.transient ρ.frame.owner g = v
          rw [brief]; exact latest_over e _
        simp only [Bool.and_eq_true,bne_iff_ne,Option.isNone_iff_eq_none] at shut
        rw [lock]; exact shut
      · contradiction
    · contradiction

/-- The phase during a call when the frame has changed nothing and paid nobody. -/
theorem still_phase (sc : Scene P asked me φ ρ) (at_ : At ρ s p) (kept : Kept ρ s) (tied : s.outer = newest s.sent)
    {flow : Spec.Flow} (past : Past P ρ flow s.sent) {helps : List Help} (calm : (P.outside helps).calm s = true) :
    P.At asked (account me p.journal) φ := by
  have l := at_.links
  have own := sc.owner
  subst own
  unfold Outside.calm at calm
  obtain ⟨still,free⟩ := (Bool.and_eq_true _ _).mp calm
  simp only [Sym.still,Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq] at still
  obtain ⟨still,first⟩ := still
  refine at_same sc.at_ ?_ ?_ ?_ fun owes => Nat.le_trans (Nat.sub_le _ _) ?_
  rotate_right
  · change ρ.balance 0 ≤ p.journal.ledger.balance ρ.frame.owner
    rw [l.balance,tied]
    refine (past.spent owes).calm fun x m => ?_
    have some_ : P.spec.owes.isSome = true := Option.isSome_iff_ne_none.mpr owes
    have := List.all_eq_true.mp (((Bool.or_eq_true ..).mp free).resolve_left (by change (!P.spec.owes.isSome) ≠ true; rw [some_]; decide)) x m
    simp only [Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq] at this
    exact ⟨this.1,num_den this.2⟩
  · have := l.body
    rwa [sc.body] at this
  · have := l.store
    rw [still.1,first] at this
    exact this
  · have := l.tstore
    rw [still.2,first] at this
    exact this

omit H in
/-- What a call leaves open if there is no lock. -/
theorem open_free {helps : List Help} {static : Bool} (free : P.guard = none) : (P.outside helps).open_ static s =
    if (static && (P.outside helps).calm s || !s.twrites.isEmpty) = true then [] else ((P.spec.methods ++ P.spec.receive.toList).map (·.name)).eraseDups := by
  unfold Outside.open_
  split
  · next g some_ => cases free.symm.trans some_
  · rfl

omit H in
/-- Without a lock all methods are open. -/
theorem open_names {helps : List Help} {static : Bool} (some_ : (P.outside helps).open_ static s ≠ []) :
    P.Names ((P.outside helps).open_ static s) := by
  intro free m mem
  rw [open_free free] at some_ ⊢
  split at some_
  · exact absurd rfl some_
  next no => rw [ite_eq_right no]; exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨m,mem,rfl⟩)

/-- The phase during a call that leaves methods open. Storage has to make sense, and what is left of the ether has to
cover it. -/
theorem window_phase (sc : Scene P asked me φ ρ) (wf : ρ.WF) (at_ : At ρ s p) (kept : Kept ρ s)
    {helps : List Help} {static : Bool} (some_ : (P.outside helps).open_ static s ≠ []) {t : Spec.State} (good : P.Right (ρ.buf .code) t)
    (stands : Storage.Represents P.layout asked (s.writes.over ρ (ρ.store s.epoch)) (P.cells t) ρ.left) {paid : Nat}
    (backs : P.spec.Backs t (p.journal.ledger.balance me - paid)) :
    P.At asked ((account me p.journal).debit paid) (P.waiting ⟨t,(P.outside helps).open_ static s⟩) := by
  have l := at_.links
  have own := sc.owner
  subst own
  have store : p.journal.ledger.state.current ρ.frame.owner = _ := l.store
  have brief : p.journal.ledger.state.transient ρ.frame.owner = _ := l.tstore
  have body := l.body
  rw [sc.body] at body
  have words : ∀ k, k < modulus → (account ρ.frame.owner p.journal).storage k < modulus := fun k lt => by
    change p.journal.ledger.state.current ρ.frame.owner k < _
    rw [store]; exact over_lt wf (wf.store s.epoch) _ k lt
  have small : ∀ k, k < modulus → (account ρ.frame.owner p.journal).transient k < modulus := fun k lt => by
    change p.journal.ledger.state.transient ρ.frame.owner k < _
    rw [brief]; exact over_lt wf (wf.tstore s.epoch) _ k lt
  have holds : Storage.Represents P.layout asked (account ρ.frame.owner p.journal).storage (P.cells t) := by
    change Storage.Represents _ _ (p.journal.ledger.state.current ρ.frame.owner) _ _
    rw [store,← sc.bare]; exact stands
  have solid : P.Image (account ρ.frame.owner p.journal).code := by
    change P.Image (p.journal.ledger.code ρ.frame.owner)
    rw [body]; exact sc.at_.code
  have graven : P.Fixed (account ρ.frame.owner p.journal).code t := by
    have mine : ρ.buf .code = ρ.base.ledger.code ρ.frame.owner := by
      change ρ.base.ledger.code ρ.frame.codeAt = _; rw [sc.body]
    change P.Fixed (p.journal.ledger.code ρ.frame.owner) t
    rw [body,← mine]; exact good.2
  cases guard : P.guard with
  | none =>
    rw [Package.waiting_none guard]
    rw [open_free guard] at some_
    split at some_
    · exact absurd rfl some_
    next still =>
    have none_ : s.twrites = [] := by
      rw [Bool.or_eq_true,not_or] at still
      simpa using still.2
    have quiet : ∀ k, P.guard ≠ some k → (account ρ.frame.owner p.journal).transient k = 0 := fun k other => by
      change p.journal.ledger.state.transient ρ.frame.owner k = 0
      rw [brief,kept.eq,none_]
      exact sc.at_.quiet k other
    exact ⟨solid,fun _ e => by cases e; exact graven,words,small,quiet,fun _ e => by cases e; exact good.1.2,
      ⟨by unfold Package.lock; rw [guard],holds,good.1.1⟩,fun _ e => by cases e; exact backs⟩
  | some g =>
    have locked : P.guard ≠ none := by rw [guard]; nofun
    rw [Package.waiting_some locked]
    refine ⟨solid,fun _ e => by cases e; exact graven,words,small,?_,fun _ e => by cases e; exact good.1.2,?_,fun _ e => by cases e; exact backs⟩
    · unfold Outside.open_ at some_
      dsimp only [Package.outside] at some_
      rw [guard] at some_
      dsimp only at some_
      split at some_ <;> try contradiction
      next only => exact quiet_phase sc at_ kept guard only
    · unfold Outside.open_ at some_ ⊢
      dsimp only [Package.outside] at some_ ⊢
      rw [guard] at some_
      simp only [guard]
      dsimp only at some_
      split at some_ <;> try contradiction
      next only =>
      rw [ite_eq_left only]
      split at some_ <;> try contradiction
      next v e =>
      split at some_ <;> try contradiction
      next pos =>
      have lock : P.lock ((account ρ.frame.owner p.journal).debit paid) = v := by
        unfold Package.lock
        rw [guard]
        change p.journal.ledger.state.transient ρ.frame.owner g = v
        rw [brief]; exact latest_over e _
      rw [lock,ite_eq_right pos]
      refine ⟨pos,?_,holds,good.1.1⟩
      cases found : P.windows.lookup v with
      | none => rw [found] at some_; exact absurd rfl some_
      | some ms => rfl

/-- What the called contract starts with. The caller has paid, and also if it calls itself, nothing else has changed. -/
theorem prior_ticket {m : Message} (own : p.env.owner = me) :
    prior me (ticket p m).entry (ticket p m).child =
      {(account me p.journal).debit m.transfer with nonce := (ticket p m).entry.ledger.nonce me} := by
  subst own
  have same : (ticket p m).entry.ledger.state = p.journal.ledger.state ∧
      (ticket p m).entry.ledger.code = p.journal.ledger.code := by
    change (Ledger.transfer _ _ _ _).state = _ ∧ (Ledger.transfer _ _ _ _).code = _
    unfold Ledger.transfer; split <;> exact ⟨rfl,rfl⟩
  have balance : (ticket p m).entry.ledger.balance p.env.owner - (if m.target = p.env.owner then m.transfer else 0) =
      p.journal.ledger.balance p.env.owner - m.transfer := by
    change (Ledger.transfer p.journal.ledger p.env.owner m.target m.transfer).balance p.env.owner - _ = _
    unfold Ledger.transfer
    split
    · next none_ =>
      rcases none_ with zero | self
      · rw [zero]; split <;> rfl
      · rw [ite_eq_left self.symm]
    · next some_ =>
      dsimp only
      rw [ite_eq_left rfl,ite_eq_right fun e => some_ (.inr e.symm)]; rfl
  unfold prior Sound.Account.debit account blockTime
  rw [show (ticket p m).child.owner = m.target from rfl,show (ticket p m).child.value = m.transfer from rfl]
  dsimp only
  rw [balance,same.1,same.2]

/-- The payment changes neither code nor storage. -/
theorem entry_at {m : Message} (own : p.env.owner = me) :
    P.At asked (prior me (ticket p m).entry (ticket p m).child) χ ↔ P.At asked ((account me p.journal).debit m.transfer) χ := by
  rw [prior_ticket own]
  exact ⟨fun x => at_same x rfl rfl rfl fun _ => Nat.le_refl _,fun x => at_same x rfl rfl rfl fun _ => Nat.le_refl _⟩

/-! ### Answers -/

section
omit H

theorem transfer_state {l : Ledger Accounts} {a b : Address} {v : Nat} :
    (l.transfer a b v).state = l.state ∧ (l.transfer a b v).code = l.code ∧ (l.transfer a b v).nonce = l.nonce := by
  unfold Ledger.transfer; split <;> exact ⟨rfl,rfl,rfl⟩

theorem finish_journal {T : Call} {b : Outcome} : (finishCall T b).journal =
    {(if b.exit.success then b.pending else T.suspended.journal) with depth := T.suspended.journal.depth} := rfl

end

/-- What the certificate needs to know about an answer. -/
structure Answer (me : Address) (ms : List String) (p : Process) (T : Call) (b : Outcome) : Prop where
  gas : b.gasLeft ≤ T.child.gas
  size : (World.Calls.data b.exit).length < 2^64
  calm : Calm me ms p.journal (finishCall T b).journal
  peer : (finishCall T b).journal.warm T.msg.target = true
  warm : ∀ x, p.journal.warm x = true → (finishCall T b).journal.warm x = true
  sized : Sized (finishCall T b).journal
  stays : CodeStays p.journal (finishCall T b).journal
  ether : Sound.supply (finishCall T b).journal.ledger.balance ≤ Sound.supply p.journal.ledger.balance
  /-- Nobody can pay us during a static call. -/
  still : T.msg.kind = .staticCall → (finishCall T b).journal.ledger.balance me = p.journal.ledger.balance me

omit H in
theorem Answer.failed {ms : List String} {m : Message} {b : Outcome} (sized : Sized p.journal)
    (gas : b.gasLeft ≤ (ticket p m).child.gas)
    (words : ms ≠ [] → ∀ k, k < modulus → p.journal.ledger.state.current me k < modulus)
    (size : (World.Calls.data b.exit).length < 2^64) (no : b.exit.success = false) :
    Answer me ms p (ticket p m) b := by
  have j : (finishCall (ticket p m) b).journal = p.journal.touch m.target := by
    rw [finish_journal,no]; rfl
  refine ⟨gas,size,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [j]
  · exact ⟨rfl,fun _ => rfl,words,rfl,rfl,rfl,fun _ h => h⟩
  · change (m.target == m.target || _) = true; simp
  · exact fun x h => (Bool.or_eq_true ..).mpr (.inr h)
  · exact sized
  · exact fun _ h => h
  · exact Nat.le_refl _
  · exact fun _ => rfl

/-- The machine itself has answered. -/
theorem Answer.native {ms : List String} {m : Message} {b : Outcome} (came : beginCall p = .answered (ticket p m) b) (sized : Sized p.journal)
    (few : (ticket p m).child.gas < 2^58) (words : ms ≠ [] → ∀ k, k < modulus → p.journal.ledger.state.current me k < modulus) :
    Answer me ms p (ticket p m) b := by
  have it := answered came
  have j : (finishCall (ticket p m) b).journal = p.journal.touch m.target := it.journal
  have size : (World.Calls.data b.exit).length < 2^64 := by
    obtain ⟨price,bs,is_,⟨_,e,_⟩ | ⟨le,e,_⟩⟩ := it.answer
    · rw [e]; exact Nat.two_pow_pos 64
    · rw [e]
      change bs.length < _
      unfold Calls.builtin at is_
      split at is_ <;> cases is_
      unfold EVM.words at le
      omega
  refine ⟨it.gas,size,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [j]
  · exact ⟨rfl,fun _ => rfl,words,rfl,rfl,rfl,fun _ h => h⟩
  · change (m.target == m.target || _) = true; simp
  · exact fun x h => (Bool.or_eq_true ..).mpr (.inr h)
  · exact sized
  · exact fun _ h => h
  · exact Nat.le_refl _
  · exact fun _ => rfl

/-- No other code has seen this call. The machine refused it or answered it itself. -/
structure Unheard (me : Address) (ms : List String) (p : Process) (T : Call) (b : Outcome) (v : Talk) : Prop where
  idle : v.Idle
  answer : Answer me ms p T b
  ledger : (finishCall T b).journal.ledger = p.journal.ledger
  after : v.after.ledger = p.journal.ledger
  used : v.used = T.child.gas - b.gasLeft
  says : ∀ {ok size : Nat} {reply : EVM.Bytes}, ok = (if b.exit.success then 1 else 0) → reply = World.Calls.data b.exit →
    size = ((finishCall T b).journal.ledger.code T.child.codeAt).length →
    (v.result = .refused ∧ ok = 0 ∧ reply = []) ∨ ∃ t b, (v.result = .called t b ∨ v.result = .answered t b) ∧
      ok = (if b.exit.success then 1 else 0) ∧ reply = World.Calls.data b.exit ∧
      size = ((resume t b).journal.ledger.code t.child.codeAt).length

theorem Unheard.of {ms : List String} {m : Message} {b : Outcome} (sized : Sized p.journal) (few : (ticket p m).child.gas < 2^58)
    (words : ms ≠ [] → ∀ k, k < modulus → p.journal.ledger.state.current me k < modulus)
    (came : b = ⟨(ticket p m).suspended.journal,.refused,(ticket p m).child.gas,[]⟩ ∧
        beginCall p = .refused (finishCall (ticket p m) b) ∨ beginCall p = .answered (ticket p m) b)
    (act : LocalCreate.step p = .next (finishCall (ticket p m) b)) (plain : ¬ Creates p) :
    ∃ e, Open.note p (finishCall (ticket p m) b) = [⟨p,e⟩] ∧ Unheard me ms p (ticket p m) b ⟨p,e⟩ := by
  rcases came with ⟨eb,came⟩ | came
  · refine ⟨.refused,by unfold Open.note; rw [ite_eq_right plain,came],.inl rfl,?_,?_,rfl,?_,fun ok reply _ => .inl ⟨rfl,?_,?_⟩⟩
    · subst eb; exact .failed sized (Nat.le_refl _) words (Nat.two_pow_pos 64) rfl
    · rw [eb]; rfl
    · rw [eb]; exact (Nat.sub_self _).symm
    · rw [ok,eb]; rfl
    · rw [reply,eb]; rfl
  · have same : (finishCall (ticket p m) b).journal = p.journal.touch m.target := (answered came).journal
    refine ⟨.answered (ticket p m) b,by unfold Open.note; rw [ite_eq_right plain,came],.inr ⟨_,_,rfl⟩,
      .native came sized few words,by rw [same]; rfl,?_,rfl,fun ok reply size => .inr ⟨_,_,.inr rfl,ok,reply,size⟩⟩
    change (finishCall (ticket p m) b).journal.ledger = _
    rw [same]; rfl

/-- Whoever was called, the answer is one that the certificate covers. -/
theorem Answer.fair {m : Message} {b : Outcome} (sized : Sized p.journal) (tick : P.Ticks (blockTime p.journal))
    (fair : Fair me (P.rules asked me) (ticket p m) b) (at_ : P.At asked (prior me (ticket p m).entry (ticket p m).child) χ)
    (move : step p = .enter (ticket p m)) {ms : List String} (how : ms = [] → χ = .busy none ∨ (ticket p m).child.readOnly = true) :
    Answer me ms p (ticket p m) b := by
  cases ok : b.exit.success with
  | false => exact .failed sized fair.gas (fun _ k lt => (by
      have := at_.words k lt
      change (ticket p m).entry.ledger.state.current me k < _ at this
      rwa [show (ticket p m).entry.ledger.state = p.journal.ledger.state from transfer_state.1] at this)) fair.size ok
  | true =>
  have j : (finishCall (ticket p m) b).journal = {b.pending with depth := p.journal.depth} := by
    rw [finish_journal,ok]; rfl
  have entry : (ticket p m).entry.ledger.state = p.journal.ledger.state ∧
      (ticket p m).entry.ledger.code = p.journal.ledger.code := ⟨transfer_state.1,transfer_state.2.1⟩
  have inv : (P.rules asked me).Inv (prior me (ticket p m).entry (ticket p m).child) :=
    ⟨by change P.Ticks (blockTime (ticket p m).entry); unfold blockTime; rw [entry.1]; exact tick,χ,at_⟩
  obtain ⟨⟨_,ψ,after⟩,brief,time,body,phases⟩ := fair.keeps inv
  obtain ⟨_,_,_,shut⟩ := phases χ at_
  have store (none_ : ms = []) : (account me b.pending).storage = (account me (ticket p m).entry).storage := by
    rcases how none_ with e | ro
    · exact (shut e).1
    · rw [fair.static ro]
  refine ⟨fair.gas,fair.size,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [j]
  · refine ⟨?_,fun none_ => ?_,fun _ => after.words,?_,?_,rfl,?_⟩
    · exact body.trans (congrFun entry.2 me)
    · exact (store none_).trans (by change (ticket p m).entry.ledger.state.current me = _; rw [entry.1])
    · exact brief.trans (by change (ticket p m).entry.ledger.state.transient me = _; rw [entry.1])
    · refine Fin.ext (time.trans ?_)
      change (ticket p m).entry.ledger.state.timestamp.val = _; rw [entry.1]
    · exact fair.warm.slots me
  · exact fair.warm.accounts _ (show (m.target == m.target || _) = true by simp)
  · exact fun x h => fair.warm.accounts _ (show (x == m.target || _) = true from (Bool.or_eq_true ..).mpr (.inr h))
  · exact fair.sized
  · exact fun a h => fair.codes a (by rw [entry.2]; exact h)
  · exact Nat.le_trans fair.ether (Nat.le_of_eq (Sound.supply_enter move).1)
  · intro static
    have ro : (ticket p m).child.readOnly = true := by
      change (match m.kind with | .staticCall => true | _ => p.env.readOnly) = true
      rw [show m.kind = _ from static]
    have free : m.transfer = 0 := by unfold Message.transfer; rw [show m.kind = _ from static]
    refine (congrArg Sound.Account.balance (fair.static ro)).trans ?_
    change (p.journal.ledger.transfer p.env.owner m.target m.transfer).balance me = _
    rw [free]; rfl

/-- If no method was open, then nobody else has taken any ether. -/
theorem purse_back {m : Message} {b : Outcome} (tick : P.Ticks (blockTime p.journal)) (own : p.env.owner = me)
    (at_ : P.At asked (prior me (ticket p m).entry (ticket p m).child) χ) (how : χ = .busy none ∨ (ticket p m).child.readOnly = true)
    (fair : Fair me (P.rules asked me) (ticket p m) b) (owes : P.spec.owes ≠ none) :
    p.journal.ledger.balance me ≤ (finishCall (ticket p m) b).journal.ledger.balance me + m.transfer := by
  have before : (prior me (ticket p m).entry (ticket p m).child).balance = p.journal.ledger.balance me - m.transfer := by
    rw [prior_ticket own]; rfl
  cases ok : b.exit.success with
  | false =>
    rw [show (finishCall (ticket p m) b).journal = p.journal.touch m.target by rw [finish_journal,ok]; rfl]
    exact Nat.le_add_right _ _
  | true =>
    rw [show (finishCall (ticket p m) b).journal = {b.pending with depth := p.journal.depth} by rw [finish_journal,ok]; rfl]
    have time : blockTime (ticket p m).entry = blockTime p.journal := by
      unfold blockTime
      rw [show (ticket p m).entry.ledger.state = p.journal.ledger.state from transfer_state.1]
    have less : (prior me (ticket p m).entry (ticket p m).child).balance ≤ b.pending.ledger.balance me := by
      rcases how with e | ro
      · obtain ⟨_,_,_,_,phases⟩ := fair.keeps ⟨by change P.Ticks (blockTime (ticket p m).entry); rw [time]; exact tick,_,at_⟩
        obtain ⟨_,_,_,shut⟩ := phases _ at_
        exact (shut e).2 owes
      · refine Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_eq ?_)
        exact (congrArg Sound.Account.balance (fair.static ro)).symm
    rw [before] at less
    change _ ≤ b.pending.ledger.balance me + _
    omega

/-- After a call that left methods open, they have changed the tables as the
specification says. -/
theorem window_back {m : Message} {b : Outcome} {w : Spec.Window} (tick : P.Ticks (blockTime p.journal))
    (at_ : P.At asked (account me p.journal) (P.waiting w))
    (entry : P.At asked (prior me (ticket p m).entry (ticket p m).child) (P.waiting w))
    (fair : Fair me (P.rules asked me) (ticket p m) b) :
    ∃ u, P.Moves me (blockTime p.journal) (P.doors w.methods) w.state u ∧
      P.At asked (account me (resume (ticket p m) b).journal) (P.waiting {w with state := u}) := by
  cases ok : b.exit.success with
  | false =>
    refine ⟨w.state,.refl _ _,?_⟩
    have j : (resume (ticket p m) b).journal = p.journal.touch m.target := by
      change (finishCall _ _).journal = _
      rw [finish_journal]; dsimp only; rw [ok]; rfl
    rw [j]; exact at_
  | true =>
    have j : (resume (ticket p m) b).journal = {b.pending with depth := p.journal.depth} := by
      change (finishCall _ _).journal = _
      rw [finish_journal]; dsimp only; rw [ok]; rfl
    have time : blockTime (ticket p m).entry = blockTime p.journal := by
      unfold blockTime
      rw [show (ticket p m).entry.ledger.state = p.journal.ledger.state from transfer_state.1]
    obtain ⟨_,_,_,_,phases⟩ := fair.keeps ⟨by change P.Ticks (blockTime (ticket p m).entry); rw [time]; exact tick,_,entry⟩
    obtain ⟨ψ,after,later,_⟩ := phases _ entry
    have later : P.Later me (blockTime (ticket p m).entry) _ ψ := later
    rw [time] at later
    obtain ⟨u,rfl,moves⟩ := later.waited
    exact ⟨u,moves,by rw [j]; exact after⟩

/-! ### One instruction -/

/-- The executor goes on from an arrival. -/
def Resumes (c : Code) (all : List Leaf) (hs : List Loop) (s : Sym) : Prop :=
  ∃ n ls, walk c n true hs s = .ok ls ∧ ∀ l ∈ ls, l ∈ all

/-- Whoever stands at a head owes its invariant. -/
def Pays (all : List Leaf) (ρ : Val) : Prop :=
  ∀ l ∈ all, ∀ g, l.owed = some g → ∀ σ, Agree 1 ρ σ → σ.WF → l.state.holds σ →
    (∀ a ∈ l.state.asks, a.bytes σ ∈ σ.asked) → g.holds σ

/-- Whoever makes a call that leaves methods open shows the tables of the
specification, which has come to this call. All these tables make sense. -/
def Shown (P : Package) (flow : Spec.Flow) (all : List Leaf) (ρ : Val) : Prop :=
  flow.Holds (P.Right (ρ.buf .code)) ∧ ∀ l ∈ all, l.owed = some .window → ∀ σ, Agree 1 ρ σ → σ.WF → l.state.holds σ →
    (∀ a ∈ l.state.asks, a.bytes σ ∈ σ.asked) → Past P σ flow l.state.sent.tail → l.Shows P σ flow

theorem Shown.agree {flow : Spec.Flow} {all : List Leaf} {m : Nat} (h : Shown P flow all ρ) (a : Agree m ρ σ) :
    Shown P flow all σ :=
  ⟨by have := h.1; rwa [show ρ.buf .code = σ.buf .code from (a.buf (b := .code) rfl).symm] at this,fun l mem owed τ b => h.2 l mem owed τ ((a.mono a.pos (Nat.succ_pos 0)).trans b (Nat.le_refl _))⟩

theorem Agree.heard {n : Nat} (a : Agree n ρ σ) {x : Sent} (ok : x.within n = true) : x.heard σ = x.heard ρ := by
  simp only [Sent.within,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨lt,target⟩,value⟩,data⟩,_⟩ := ok
  unfold Sent.heard Sent.asks
  rw [a.den target,a.den value,a.mem data,a.var _ (Nat.lt_of_succ_lt lt),a.var _ lt,a.reply _ (Nat.lt_of_succ_lt lt),
    a.state _ (Nat.lt_of_succ_lt lt)]

theorem Agree.heard_all {n : Nat} (a : Agree n ρ σ) {xs : List Sent} (ok : ∀ x ∈ xs, x.within n = true) :
    xs.map (·.heard σ) = xs.map (·.heard ρ) :=
  List.map_congr_left fun x m => a.heard (ok x m)

theorem Agree.past {n : Nat} {flow : Spec.Flow} (a : Agree n ρ σ) {xs : List Sent} (ok : ∀ x ∈ xs, x.within n = true)
    (h : Past P ρ flow xs) : Past P σ flow xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    have this := ok x List.mem_cons_self
    simp only [Sent.within,Bool.and_eq_true,decide_eq_true_eq] at this
    have lt : x.id < n := Nat.lt_of_succ_lt this.1.1.1.1
    have value : x.value.within n = true := this.1.1.2
    clear this
    refine ⟨ih (fun y m => ok y (List.mem_cons_of_mem _ m)) h.1,fun some_ => ?_,fun owes => ?_⟩
    rotate_right
    · have more := h.2.2 owes
      have now : σ.balance x.id = ρ.balance x.id := by unfold Val.balance; rw [a.world _ lt,a.frame]
      have was : σ.balance (newest xs) = ρ.balance (newest xs) := by
        have lt : newest xs < n := by
          cases xs with
          | nil => exact a.pos
          | cons y ys =>
            have := ok y (List.mem_cons_of_mem _ List.mem_cons_self)
            simp only [Sent.within,Bool.and_eq_true,decide_eq_true_eq] at this
            exact Nat.lt_of_succ_lt this.1.1.1.1
        unfold Val.balance; rw [a.world _ lt,a.frame]
      rw [now,was,a.den value,a.state _ lt]; exact more
    obtain ⟨stands,valid,⟨g,follows⟩,stays⟩ := h.2.1 some_
    refine ⟨?_,by rw [a.state _ lt,show σ.buf .code = ρ.buf .code from a.buf (b := .code) rfl]; exact valid,⟨g,?_⟩,?_⟩
    · rw [a.asked,a.state _ lt,Val.store,a.world _ lt,a.frame,a.left]; exact stands
    · rw [a.heard_all fun y m => ok y (List.mem_reverse.mp m)]; exact follows
    · rw [a.heard_all fun y m => ok y (List.mem_reverse.mp m)]; exact stays

theorem Pays.agree {all : List Leaf} {m : Nat} (h : Pays all ρ) (a : Agree m ρ σ) : Pays all σ :=
  fun l mem g owed τ b => h l mem g owed τ ((a.mono a.pos (Nat.succ_pos 0)).trans b (Nat.le_refl _))

/-- If a library did not answer, then the gas is below the claim, or too many calls are open. -/
def Excused (K U : Nat) (ρ : Val) (s : Sym) : Prop :=
  ∀ i ∈ s.aids, i < s.vars ∧ (ρ.var i = 0 → ρ.frame.gas < K + U ∨ 1024 ≤ ρ.base.depth)

theorem Excused.agree {n K U V : Nat} (h : Excused K U ρ s) (ag : Agree n ρ σ) (scope : ∀ i ∈ s.aids, i < n)
    (same : t.aids = s.aids) (le : n ≤ t.vars) (more : U ≤ V) : Excused K V σ t := by
  intro i m
  rw [same] at m
  have lt := scope i m
  refine ⟨Nat.lt_of_lt_of_le lt le,fun zero => ?_⟩
  rw [ag.var i lt] at zero
  rw [ag.frame,ag.base]
  exact ((h i m).2 zero).imp (fun low => by omega) id

/-- The executor stands at `s` and the machine at `p`. `K` is the claimed gas
and `U` what other contracts have used so far. `all` are the leaves of the
whole entry. -/
structure Stage (c : Code) (K U : Nat) (all : List Leaf) (ρ : Val) (s : Sym) (p : Process) (hot : Bool)
    (hs : List Loop) : Prop where
  run : ∃ n ls, walk c n hot hs s = .ok ls ∧ ∀ l ∈ ls, l ∈ all
  wf : ρ.WF
  path : s.holds ρ
  pos : 0 < s.vars
  at_ : At ρ s p
  gas : ρ.frame.gas + slack ρ hs ≤ p.env.gas + s.cost + U
  most : p.env.gas ≤ ρ.frame.gas
  need : s.cost ≤ s.need
  fuel : ∀ i, s.fuel = some i → i < s.vars ∧ p.env.gas ≤ ρ.var i
  outer : s.outer < s.vars
  /-- The world outside is the one after the last call. -/
  tied : s.outer = newest s.sent
  kept : Kept ρ s
  sized : Sized (ρ.world s.outer)
  /-- Whoever had code at the start of the entry still has code. -/
  stays : CodeStays ρ.base (ρ.world s.outer)
  ether : Sound.supply (ρ.world s.outer).ledger.balance < modulus
  time : (ρ.world s.outer).ledger.state.timestamp = ρ.base.ledger.state.timestamp
  /-- The calls since then were static, so the contract has the same ether. -/
  purse : ρ.balance s.outer = ρ.balance s.purse
  bound : ∀ l ∈ all, l.Void ∨ l.state.need ≤ K
  loops : Loops c (Resumes c all) K ρ s.vars hs
  sents : ∀ x ∈ s.sent, x.within s.vars = true
  pays : Pays all ρ
  excused : Excused K U ρ s

theorem Sym.purse_lt {n : Nat} (pos : 0 < n) (sents : ∀ x ∈ s.sent, x.within n = true) : s.purse < n := by
  unfold Sym.purse
  cases e : s.sent.find? (!·.static) with
  | none => exact pos
  | some x =>
    have within := sents x (List.mem_of_find?_eq_some e)
    simp only [Sent.within,Bool.and_eq_true,decide_eq_true_eq] at within
    exact Nat.lt_of_succ_lt within.1.1.1.1

theorem Agree.purse {n : Nat} (ag : Agree n ρ σ) (outer : s.outer < n) (sents : ∀ x ∈ s.sent, x.within n = true)
    (h : ρ.balance s.outer = ρ.balance s.purse) (out : t.outer = s.outer) (sent : t.sent = s.sent) :
    σ.balance t.outer = σ.balance t.purse := by
  have same : t.purse = s.purse := by unfold Sym.purse; rw [sent]
  rw [same,out]
  unfold Val.balance at h ⊢
  rw [ag.world _ outer,ag.world _ (Sym.purse_lt ag.pos sents),ag.frame]
  exact h

/-- Every state on the way is as cheap as the claim says. The rounds of a loop
were paid for at its start. -/
theorem reach {n K : Nat} {hot : Bool} {hs : List Loop} {all : List Leaf} (run : walk c n hot hs s = .ok ls)
    (sub : ∀ l ∈ ls, l ∈ all) (wf : ρ.WF) (path : s.holds ρ) (pos : 0 < s.vars)
    (bound : ∀ l ∈ all, l.Void ∨ l.state.need ≤ K) (loops : Loops c (Resumes c all) K ρ s.vars hs) (pays : Pays all ρ) :
    s.need ≤ K + slack ρ hs := by
  obtain ⟨σ,ag,wf',l,mem,ok,le⟩ := walk_leaf run wf path pos
  rcases le with le | ⟨pre,h,outer,t,rfl,runs,closed,le⟩
  · have := (bound l (sub l mem)).resolve_left fun v => v σ wf' ok
    omega
  have ⟨loops',same⟩ := loops.agree ag
  have ⟨mine,part⟩ := loops'.find
  rw [slack_runs runs] at part
  cases mine with
  | wait waits => rw [runs] at waits; contradiction
  | cons _ _ made again path asks cheap pos rest =>
    obtain ⟨now,g,_,rfl⟩ := closed.now
    have law := pays _ (sub _ mem) _ rfl σ (ag.mono ag.pos (Nat.succ_pos 0)) wf' ok
      fun a m => asks a (closed.asks a m)
    have rounds : 1 ≤ h.rank σ := Nat.lt_of_le_of_lt (Nat.zero_le _) law.2
    have price := Nat.le_mul_of_pos_left h.cut.price rounds
    have cost := made.cost
    have need := closed.need
    omega

/-- The calls of a path so far, also those of libraries, are described by the values below `m`. -/
def Sym.told (m : Nat) (s : Sym) : Prop := s.outer < m ∧ (∀ x ∈ s.sent, x.within m = true) ∧ ∀ i ∈ s.aids, i < m

theorem Stage.told (h : Stage c K U all ρ s p hot hs) : s.told s.vars := ⟨h.outer,h.sents,fun i m => (h.excused i m).1⟩

/-- If the machine stands at the head of a loop, then the executor goes to the
state of the head. The machine does nothing meanwhile. -/
theorem Stage.land {K U : Nat} {all : List Leaf} {hot : Bool} {hs : List Loop}
    (h : Stage c K U all ρ s p hot hs) :
    ∃ m σ t hot' hs', Agree m ρ σ ∧ s.told m ∧ Same s t ∧ (if hot' then none else c.headAt t) = none ∧
      Stage c K U all σ t p hot' hs' := by
  obtain ⟨n,ls,run,sub⟩ := h.run
  cases none_ : (if hot then none else c.headAt s) with
  | none => exact ⟨_,ρ,s,hot,hs,.refl h.pos ρ,h.told,.refl _,none_,h⟩
  | some k =>
  cases n with
  | zero => contradiction
  | succ n =>
  rw [walk,none_] at run
  dsimp only at run
  -- both arrivals end in the same way
  have finish {g : Loop} {l : Leaf} {outer : List Loop} (runs : g.waits = false) (made : g.Made l) (again : Resumes c all (g :: outer) g.head)
      (path : g.from_.holds ρ) (asks : ∀ a ∈ g.from_.asks, a.bytes ρ ∈ ρ.asked) (cheap : g.head.need ≤ K)
      (pos : 0 < g.from_.vars) (rest : Loops c (Resumes c all) K ρ g.from_.vars outer) (alike : s.alike g.from_ = true)
      (cl : s.clear g.cut.vars g.from_.vars = some (g.head.stack,g.head.mem)) {now : List W}
      (words : looks g.from_.vars s.stack s.mem g.cut.args = some now)
      (law : g.cut.law.holds (now.map (W.den ρ)) 0)
      (gas : ρ.frame.gas + (g.cut.rank.den (now.map (W.den ρ)) * g.cut.price + slack ρ outer) ≤
        p.env.gas + g.head.cost + U) :
      ∃ m σ t hot' hs', Agree m ρ σ ∧ s.told m ∧ Same s t ∧ (if hot' then none else c.headAt t) = none ∧
        Stage c K U all σ t p hot' hs' := by
    obtain ⟨here,wf',path',rank⟩ := made.land h.wf h.at_ pos cl alike words path asks law
    have ag := ρ.land_agree pos g.cut.vars p
    simp only [Sym.alike,Bool.and_eq_true,decide_eq_true_eq] at alike
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨pc,ret⟩,ws⟩,ts⟩,lg⟩,ep⟩,out⟩,sent⟩,warm⟩,aids⟩ := alike
    have scope := made.before
    simp only [Sym.within,Bool.and_eq_true,decide_eq_true_eq] at scope
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨inAids,_⟩,_⟩,_⟩,inBrief⟩,_⟩,_⟩,_⟩,_⟩,inEpoch⟩,inOuter⟩,_⟩,inSent⟩ := scope
    have more := made.more
    have sent' : g.head.sent = g.from_.sent := by rw [made.head]; rfl
    have outer' : g.head.outer = g.from_.outer := by rw [made.head]; rfl
    have epoch' : g.head.epoch = g.from_.epoch := by rw [made.head]; rfl
    have fuel' : g.head.fuel = none := by rw [made.head]; rfl
    have aids' : g.head.aids = s.aids := by rw [made.head,aids]; rfl
    have brief' : g.head.twrites = s.twrites := by rw [made.head,ts]; rfl
    have kept' : Kept ρ g.from_ := h.kept.grow ep.symm ⟨[],ts.symm⟩
    have kept' : Kept (ρ.land g.from_.vars g.cut.vars p) g.from_ := ag.kept made.before kept'
    refine ⟨g.from_.vars,_,g.head,true,g :: outer,ag,⟨by rw [out]; exact inOuter,
      fun x m => List.all_eq_true.mp inSent x (sent ▸ m),fun i m => of_decide_eq_true (List.all_eq_true.mp inAids.2 i (aids ▸ m))⟩,
      ⟨sent'.trans sent.symm,outer'.trans out.symm,epoch'.trans ep.symm,⟨[],brief'⟩,aids'⟩,rfl,
      ⟨again,wf',path',Nat.lt_of_lt_of_le pos more,here,?_,h.most,made.cost,by rw [fuel']; nofun,
        by rw [outer']; exact Nat.lt_of_lt_of_le inOuter more,by rw [outer',sent',← out,← sent]; exact h.tied,kept'.grow epoch' ⟨[],brief'.trans ts⟩,?_,?_,?_,?_,?_,h.bound,?_,?_,h.pays.agree ag,
        h.excused.agree ag (fun i m => of_decide_eq_true (List.all_eq_true.mp inAids.2 i (aids ▸ m))) aids' more (Nat.le_refl _)⟩⟩
    · have ⟨_,same⟩ := rest.agree ag
      rw [slack_runs runs,rank,same]; exact gas
    · rw [outer',ag.world _ inOuter,← out]; exact h.sized
    · rw [outer',ag.world _ inOuter,← out,ag.base]; exact h.stays
    · rw [outer',ag.world _ inOuter,← out]; exact h.ether
    · rw [outer',ag.world _ inOuter,← out,ag.base]; exact h.time
    · exact ag.purse (by rw [out]; exact inOuter) (fun x m => List.all_eq_true.mp inSent x (sent ▸ m)) h.purse (outer'.trans out.symm) (sent'.trans sent.symm)
    · have ⟨x,_⟩ := (Loops.cons (v := g.head.vars) runs (Nat.le_refl _) made again path asks cheap pos rest).find (pre := [])
      cases x with
      | wait waits => rw [runs] at waits; contradiction
      | cons _ le made again path asks cheap pos rest =>
        have ⟨rest,_⟩ := rest.agree ag
        refine .cons runs le made again (ag.holds made.before path) (fun a mem => ?_) cheap pos rest
        have all := made.before
        simp only [Sym.within,Bool.and_eq_true] at all
        rw [ag.bytes (List.all_eq_true.mp all.1.2 a mem),ag.asked]; exact asks a mem
    · intro x m
      have scope := made.within
      simp only [Sym.within,Bool.and_eq_true] at scope
      exact List.all_eq_true.mp scope.2 x m
  split at run
  · next l back =>
    cases run
    obtain ⟨pre,g,outer,rfl,⟨runs,closed⟩ | ⟨waits,met⟩⟩ := returns_some back
    rotate_left
    · -- one of the paths from a branch
      obtain ⟨now,words,rfl⟩ := met.now
      have ⟨mine,part⟩ := h.loops.find
      have mem := sub _ (List.mem_singleton_self _)
      have cheap : g.head.need ≤ K := (h.bound _ mem).resolve_left fun v => v ρ h.wf h.path
      rw [slack_waits waits] at part
      cases mine with
      | cons runs => rw [waits] at runs; contradiction
      | wait _ le made again path asks pos rest =>
        have law := h.pays _ mem _ rfl ρ (.refl (Nat.succ_pos 0) ρ) h.wf h.path h.at_.links.asks
        refine finish (g := g.begin) rfl (made.waiting false) again path asks cheap pos rest met.alike met.clear words law.1 ?_
        have gas := h.gas
        have := Nat.mul_le_mul_right g.cut.price law.2
        have cost : g.head.cost = g.from_.cost + g.cut.bound*g.cut.price := by rw [made.head]; rfl
        have := met.cost
        change _ + (g.cut.rank.den (now.map (W.den ρ)) * g.cut.price + slack ρ outer) ≤ _ + g.head.cost + U
        omega
    obtain ⟨now,spent,words,rfl⟩ := closed.now
    have ⟨mine,part⟩ := h.loops.find
    rw [slack_runs runs] at part
    cases mine with
    | wait waits => rw [runs] at waits; contradiction
    | cons _ le made again path asks cheap pos rest =>
      have law := h.pays _ (sub _ (List.mem_singleton_self _)) _ rfl ρ (.refl (Nat.succ_pos 0) ρ) h.wf h.path h.at_.links.asks
      refine finish runs made again path asks cheap pos rest closed.alike closed.clear words law.1 ?_
      have less : g.cut.rank.den (now.map (W.den ρ)) + 1 ≤ g.rank ρ := law.2
      have := Nat.mul_le_mul_right g.cut.price less
      rw [Nat.succ_mul] at this
      have gas := h.gas
      have cost := closed.cost
      omega
  · contradiction
  split at run
  · obtain ⟨σ,ag,wf',path',pos',mono,cost,need,at_,kept⟩ := named_step k.names h.wf h.path h.pos
    have ⟨same,fuel⟩ := named_same (s := s) k.names
    generalize s.named k.names = u at run path' pos' mono cost need at_ kept same fuel
    have ⟨loops,equal⟩ := h.loops.agree ag
    refine ⟨_,σ,u,true,hs,ag,h.told,same,rfl,⟨n,ls,run,sub⟩,wf',path',pos',at_ p h.at_,?_,?_,?_,?_,?_,
      by rw [same.outer,same.sent]; exact h.tied,kept h.kept,?_,?_,?_,?_,?_,h.bound,loops.more mono,fun x m => Sent.within_more (h.sents x (same.sent ▸ m)) mono,
      h.pays.agree ag,h.excused.agree ag (fun i m => (h.excused i m).1) same.aids mono (Nat.le_refl _)⟩
    · rw [ag.frame,equal,cost]; exact h.gas
    · rw [ag.frame]; exact h.most
    · rw [cost,need]; exact h.need
    · intro i e
      rw [fuel] at e
      have ⟨lt,le⟩ := h.fuel i e
      exact ⟨Nat.lt_of_lt_of_le lt mono,by rw [ag.var i lt]; exact le⟩
    · rw [same.outer]; exact Nat.lt_of_lt_of_le h.outer mono
    · rw [same.outer,ag.world _ h.outer]; exact h.sized
    · rw [same.outer,ag.world _ h.outer,ag.base]; exact h.stays
    · rw [same.outer,ag.world _ h.outer]; exact h.ether
    · rw [same.outer,ag.world _ h.outer,ag.base]; exact h.time
    · exact ag.purse h.outer h.sents h.purse same.outer same.sent
  split at run
  · contradiction
  next g l made =>
  split at run <;> cases run
  next ls again =>
  have runs : g.waits = false := by
    unfold Sym.arrive at made
    split at made <;> try contradiction
    split at made <;> try contradiction
    dsimp only at made
    split at made <;> cases made
    rfl
  obtain ⟨rfl,_,made⟩ := arrive_made made
  obtain ⟨now,words,rfl⟩ := made.now
  have mem := sub _ List.mem_cons_self
  have law := h.pays _ mem _ rfl ρ (.refl (Nat.succ_pos 0) ρ) h.wf h.path h.at_.links.asks
  have cheap : g.head.need ≤ K := (h.bound _ mem).resolve_left fun v => v ρ h.wf h.path
  refine finish runs made ⟨n,ls,again,fun l m => sub l (List.mem_cons_of_mem _ m)⟩ h.path h.at_.links.asks cheap h.pos h.loops
    (Sym.alike_self _) made.clear words law.1 ?_
  have gas := h.gas
  have := Nat.mul_le_mul_right g.cut.price law.2
  have cost : g.head.cost = g.from_.cost + g.cut.bound*g.cut.price := by rw [made.head]; rfl
  omega

variable {K U : Nat} {all : List Leaf} {hot : Bool} {hs : List Loop}

omit H in
theorem lookup_mem {α : Type} {xs : List (String × α)} {name : String} {a : α} (h : xs.lookup name = some a) :
    (name,a) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [List.lookup_cons] at h
    split at h
    · next e => cases h; rw [beq_iff_eq.mp e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem Stage.sized_here (h : Stage c K U all ρ s p hot hs) : Sized p.journal := by
  intro a; rw [h.at_.links.code]; exact h.sized a

/-- Where the code finds nobody, nobody is. -/
theorem Stage.deserted (h : Stage c K U all ρ s p hot hs) {a : Nat} (none_ : ρ.codeSize s.outer a = 0) :
    (ρ.world s.outer).ledger.code (Fin.ofNat _ a) = [] := by
  unfold Val.codeSize at none_
  rw [Nat.mod_eq_of_lt (h.sized _)] at none_
  exact List.eq_nil_of_length_eq_zero none_

theorem Stage.purse_here (h : Stage c K U all ρ s p hot hs) : p.journal.ledger.balance p.env.owner = ρ.balance (c.purse s) := by
  have now : p.journal.ledger.balance p.env.owner = ρ.balance s.outer := by rw [h.at_.links.balance,h.at_.owner]; rfl
  unfold Code.purse
  split
  · exact now
  · exact now.trans h.purse

theorem Stage.stays_here (h : Stage c K U all ρ s p hot hs) : CodeStays ρ.base p.journal := by
  intro a c; rw [h.at_.links.code]; exact h.stays a c

theorem Stage.ether_here (h : Stage c K U all ρ s p hot hs) : Sound.supply p.journal.ledger.balance < modulus := by
  rw [h.at_.links.balance]; exact h.ether

/-- Nobody can own more than there is. -/
theorem Stage.rich (h : Stage c K U all ρ s p hot hs) {k : Journal} {a : Address}
    (le : Sound.supply k.ledger.balance ≤ Sound.supply p.journal.ledger.balance) : k.ledger.balance a < modulus :=
  Nat.lt_of_le_of_lt (Sound.le_supply _ _) (Nat.lt_of_le_of_lt le h.ether_here)

/-- The gas that a CALL names, as the executor records it: all, or at most this much. -/
def _root_.Hence.Core.Talk.Names (v : Talk) : Option Nat → Prop
  | none => v.Capped none
  | some c => v.Capped (some c)

/-- The contract's ether after the last call is what the machine sees now. -/
theorem Stage.last_purse (h : Stage c K U all ρ s p hot hs) (ag : Agree s.vars ρ σ) (owner : ρ.frame.owner = me) :
    σ.balance (newest s.sent) = p.journal.ledger.balance me := by
  rw [← h.tied,← owner,h.at_.links.balance]
  unfold Val.balance
  rw [ag.world _ h.outer,ag.frame]

/-- What may happen next. -/
inductive Turn (P : Package) (asked : List EVM.Bytes) (me : Address) (φ : Phase) (flow : Spec.Flow) (c : Code)
    (K U : Nat) (all : List Leaf) (ρ : Val) (s : Sym) (p : Process) : Prop
  | short (act : LocalCreate.step p = .halt .exception 0) (low : ρ.frame.gas < K + U)
  | stop {l : Leaf} {left : Nat} (mem : l ∈ all) (ends : l.owed = none) (path : l.state.holds ρ) (here : At ρ l.state p)
      (same : Same s l.state) (act : step p = .halt (l.kind.exit (l.data.den ρ)) left)
      (paid : l.kind ≠ .fault → ρ.frame.gas ≤ left + K + U) (excused : Excused K U ρ l.state)
  | go {σ : Val} {t : Sym} {q : Process} {hot : Bool} {hs : List Loop} (act : step p = .next q)
      (plain : (∀ r, beginCall p ≠ .refused r) ∧ ∀ t b, beginCall p ≠ .answered t b) (agree : Agree s.vars ρ σ)
      (same : Same s t) (stage : Stage c K U all σ t q hot hs)
  /-- The machine itself has copied the memory. With too little gas for that the next instruction fails. -/
  | copy {T : Call} {b : Outcome} (foreign : ∀ e, P.library ⟨p,e⟩ = none) (act : step p = .next (finishCall T b))
      (answers : beginCall p = .answered T b)
      (out : LocalCreate.step (finishCall T b) = .halt .exception 0 ∧ ρ.frame.gas < K + (U + (T.child.gas - b.gasLeft)) ∨
        ∃ σ t hot hs, Agree s.vars ρ σ ∧ Same s t ∧ Stage c K (U + (T.child.gas - b.gasLeft)) all σ t (finishCall T b) hot hs)
  | call {t : Sym} {x : Sent} {m : Message} {hot : Bool} {hs : List Loop}
      (foreign : ∀ e, P.library ⟨p,e⟩ = none)
      (act : step p = .enter (ticket p m) ∨ (∃ b, b = ⟨(ticket p m).suspended.journal,.refused,(ticket p m).child.gas,[]⟩ ∧
        step p = .next (finishCall (ticket p m) b) ∧ beginCall p = .refused (finishCall (ticket p m) b)) ∨
        ∃ b, step p = .next (finishCall (ticket p m) b) ∧ beginCall p = .answered (ticket p m) b)
      (sent : t.sent = x :: s.sent) (aids : t.aids = s.aids) (made : x.made = none) (scope : x.within t.vars = true) (id : x.id = s.vars) (vars : t.vars = s.vars+2)
      (outer : t.outer = s.vars)
      (plain : m.kind ≠ .delegateCall)
      (kind : (ticket p m).child.owner = (ticket p m).child.codeAt)
      (target : (ticket p m).child.codeAt = m.target)
      (asks : ∀ e, (Talk.mk p e).asks = some (x.asks ρ))
      (keep : ∀ σ, Agree s.vars ρ σ → σ.WF → x.asks σ = x.asks ρ ∧
        x.logs.reverse.map (SLog.den σ) = x.logs.reverse.map (SLog.den ρ))
      (owner : p.env.owner = me) (paid : ∀ σ, Agree s.vars ρ σ → x.value.den σ = m.transfer)
      (phase : x.during = [] ∧ (P.At asked (prior me (ticket p m).entry (ticket p m).child) (.busy none) ∨
          ((ticket p m).child.readOnly = true ∧ P.At asked (prior me (ticket p m).entry (ticket p m).child) φ)) ∨
        x.during ≠ [] ∧ P.Names x.during ∧ ∃ q u k, Follows flow (s.sent.reverse.map (·.heard ρ)) (.call q (some ⟨u,x.during⟩) k) ∧
          Carries (x.asks ρ) x.gas q ∧ P.At asked (account me p.journal) (P.waiting ⟨u,x.during⟩) ∧
          (m.transfer ≤ p.journal.ledger.balance me →
            P.At asked (prior me (ticket p m).entry (ticket p m).child) (P.waiting ⟨u,x.during⟩)))
      (share : ρ.frame.gas - U - K - (ρ.frame.gas - U - K)/64 ≤ (ticket p m).child.gas ∨ ∀ e, (Talk.mk p e).Pays P.spec.caps)
      (logs : Alone me (ρ.world s.outer) p.journal (x.logs.reverse.map (SLog.den ρ)))
      (after : ∀ b u, Answer me x.during p (ticket p m) b → ∃ σ, Agree s.vars ρ σ ∧ σ.state x.id = u ∧
        Stage c K (U + ((ticket p m).child.gas - b.gasLeft)) all σ t (finishCall (ticket p m) b) hot hs ∧
        σ.var x.id = (if b.exit.success then 1 else 0) ∧ σ.reply x.id = World.Calls.data b.exit ∧
        σ.var (x.id+1) = ((finishCall (ticket p m) b).journal.ledger.code m.target).length ∧
        σ.world s.vars = (finishCall (ticket p m) b).journal)
      (full : ∀ e, (Talk.mk p e).Names x.gas) :
      Turn P asked me φ flow c K U all ρ s p
  /-- A call of a library. Nothing changes that the specification or anybody else could see. If the answer is empty,
  then nobody was there. -/
  | aid {t : Sym} {m : Message} {hot : Bool} {hs : List Loop}
      (library : ∀ e, ∃ L, P.library ⟨p,e⟩ = some L)
      (act : step p = .enter (ticket p m) ∨ ∃ b, b = ⟨(ticket p m).suspended.journal,.refused,(ticket p m).child.gas,[]⟩ ∧
        step p = .next (finishCall (ticket p m) b) ∧ beginCall p = .refused (finishCall (ticket p m) b) ∧ 1024 ≤ p.journal.depth)
      (same : Same s {t with aids := s.aids}) (grow : ∀ i ∈ s.aids, i ∈ t.aids)
      (plain : m.kind ≠ .delegateCall) (kind : (ticket p m).child.owner = (ticket p m).child.codeAt)
      (phase : P.At asked (prior me (ticket p m).entry (ticket p m).child) (.busy none) ∨
        ((ticket p m).child.readOnly = true ∧ P.At asked (prior me (ticket p m).entry (ticket p m).child) φ))
      (after : ∀ b o, Answer me [] p (ticket p m) b →
        (b.exit = .refused ∧ b.gasLeft = (ticket p m).child.gas ∧ 1024 ≤ p.journal.depth ∨
          ∀ L, P.library ⟨p,.called (ticket p m) b⟩ = some L → L.Serves (ticket p m) b ∨ L.Absent (ticket p m) b) →
        ∃ σ, Agree s.vars ρ σ ∧ Stage c K U all σ t (finishCall (ticket p m) {b with observed := o}) hot hs ∧
          ∀ i ∈ t.aids, i ∈ s.aids ∨ (σ.var i ≠ 0 → σ.reply i = [] → b.exit.success = true ∧ P.Deserted ⟨p,.called (ticket p m) b⟩)) :
      Turn P asked me φ flow c K U all ρ s p
  /-- The creation of a contract of the package. -/
  | make {σ : Val} {t : Sym} {x : Sent} {q : Process} {name : String} {hot : Bool} {hs : List Loop}
      (foreign : ∀ e, P.library ⟨p,e⟩ = none)
      (act : LocalCreate.step p = .next q) (creates : Creates p)
      (sent : t.sent = x :: s.sent) (aids : t.aids = s.aids) (scope : x.within t.vars = true) (id : x.id = s.vars)
      (outer : t.outer = s.vars) (made : x.made = some name) (alone : x.during = [])
      (makes : ∃ init, P.children.lookup name = some init ∧
        (Talk.mk p (.created q)).makes = some (x.value.den ρ,init ++ x.data.den ρ))
      (keep : x.value.den σ = x.value.den ρ ∧ x.data.den σ = x.data.den ρ ∧
        x.logs.reverse.map (SLog.den σ) = x.logs.reverse.map (SLog.den ρ))
      (share : ρ.frame.gas - U - K - (ρ.frame.gas - U - K)/64 ≤ (Talk.mk p (.created q)).given)
      (logs : Alone me (ρ.world s.outer) p.journal (x.logs.reverse.map (SLog.den ρ)))
      (agree : Agree s.vars ρ σ) (stage : Stage c K (U + (Talk.mk p (.created q)).used) all σ t q hot hs)
      (word : ∃ rest, q.cpu.stack = σ.var x.id :: rest ∧ σ.reply x.id = q.returnData) (world : σ.world s.vars = q.journal) :
      Turn P asked me φ flow c K U all ρ s p

variable {flow : Spec.Flow}

theorem Turn.back {f : Fact} (h : Turn P asked me φ flow c K U all ρ (s.assume f) p) :
    Turn P asked me φ flow c K U all ρ s p := by
  cases h with
  | short a b => exact .short a b
  | stop b x e f g h i k => exact .stop b x e f ⟨g.sent,g.outer,g.epoch,g.brief,g.aids⟩ h i k
  | go a b d g h => exact .go a b d ⟨g.sent,g.outer,g.epoch,g.brief,g.aids⟩ h
  | copy a b d e =>
    exact .copy a b d (e.imp id fun ⟨σ,t,hot,hs,x,g,y⟩ => ⟨σ,t,hot,hs,x,⟨g.sent,g.outer,g.epoch,g.brief,g.aids⟩,y⟩)
  | call w a b z r d e f g i j k l m x y n o p' q q' =>
    exact .call w a b z r d e f g i j k l m x y n o p' q q'
  | aid a b g m p' d e f => exact .aid a b ⟨g.sent,g.outer,g.epoch,g.brief,rfl⟩ m p' d e f
  | make w a b c z d o e f g' g h i j k l m n => exact .make w a b c z d o e f g' g h i j k l m n

/-- An ordinary instruction is not a call. -/
theorem no_call (img : c.For (image p)) (at_ : At ρ s p) {b : UInt8} (here : c.byte s.pc = some b)
    (op : b.toNat ≠ 0xf1 ∧ b.toNat ≠ 0xf4 ∧ b.toNat ≠ 0xfa) :
    (∀ r, beginCall p ≠ .refused r) ∧ ∀ t b, beginCall p ≠ .answered t b := by
  have byte : (image p)[p.cpu.pc]? = some b := by rw [at_.pc]; exact img.at_ here
  have dials : dial p = .unsupported ∨ dial p = .exception := by
    unfold dial
    change (match parse ((image p)[p.cpu.pc]?.getD 0) p.cpu.stack with
      | .unsupported => _ | .underflow => _ | .call m => _) = _ ∨ (match parse ((image p)[p.cpu.pc]?.getD 0) p.cpu.stack with
      | .unsupported => _ | .underflow => _ | .call m => _) = _
    rw [byte,Option.getD_some]
    split
    · exact .inl rfl
    · exact .inr rfl
    next m e =>
    unfold parse at e
    split at e
    all_goals first
      | contradiction
      | (next x _ => exact absurd (by assumption) op.1)
      | (next x _ => exact absurd (by assumption) op.2.1)
      | (next x _ => exact absurd (by assumption) op.2.2)
  have same : beginCall p = dial p := by unfold beginCall; rcases dials with e | e <;> rw [e]
  rw [same]
  rcases dials with e | e <;> rw [e] <;> exact ⟨nofun,nofun⟩

omit H in
theorem fee_lt (m : Message) : stipend m + 100 ≤ overhead p m := by
  unfold stipend overhead
  dsimp only
  split <;> split <;> omega

/-- The ordinary machine stops here in the same way. -/
theorem fails (h : step p = .halt .exception 0) : LocalCreate.step p = .halt .exception 0 := by
  rw [Sound.step_known (by rw [h]; nofun),h]

omit H in
/-- A library that has no gas left had less than its bound, so the frame had less than the claim. -/
theorem lean_gas {a g h : Nat} (few : g = a - a/64) (low : g < h) : a < h + h/63 + 1 := by omega

omit H in
/-- The machine itself answers nothing at another address. -/
theorem foreign_builtin {T : Call} (no : precompile T.child.codeAt = false) : T.builtin = none := by
  unfold Ticket.builtin
  split
  · unfold Calls.builtin
    rw [ite_eq_right (fun four => by unfold precompile at no; simp [four] at no)]
    rfl
  · rfl

/-- The call of a library is a turn of the executor. The bytes of the library decide what the answer is. -/
theorem Stage.help (sc : Scene P asked me φ ρ) {helps : List Help} (known : c.outside = some (P.outside helps))
    (aided : P.Aided helps) (img : c.For (image p)) (h : Stage c K U all ρ s p hot hs)
    {n cost guard : Nat} {law : Law} {args : List W} {ls : List Leaf} (act : symStep c s = .aid cost guard law args t)
    (scope : s.within s.vars = true) (inside : ∀ w ∈ args, w.within s.vars = true) (_ : t.within t.vars = true)
    (past : Past P ρ flow s.sent) (run : walk c n false hs (s.lend cost guard t) = .ok ls) (sub : ∀ l ∈ ls, l ∈ all) (begs : s.begs law args ∈ all) :
    Turn P asked me φ flow c K U all ρ s p := by
  have wf := h.wf
  have path := h.path
  have pos := h.pos
  have gas := h.gas
  have most := h.most
  obtain ⟨o,b,byte,out,op,stack,⟨a⟩⟩ := symStep_aid act
  rw [known] at out
  have out := Option.some.inj out
  have here : (image p)[p.cpu.pc]? = some b := by rw [h.at_.pc]; exact img.at_ byte
  have own : p.env.owner = me := by rw [h.at_.env]; exact sc.owner
  have rich : p.env.gas ≤ o.gas.den ρ := by
    obtain ⟨x,e,f⟩ := a.call.fuel a.all
    rw [f]; exact (h.fuel x e).2
  have fee := a.call.overhead_le h.at_ wf path
  have price := a.price
  have guard_ := a.guard
  have loops_ {σ : Val} (ag : Agree s.vars ρ σ) (more : s.vars ≤ t.vars) :
      Loops c (Resumes c all) K σ t.vars hs ∧ slack σ hs = slack ρ hs :=
    have ⟨x,y⟩ := h.loops.agree ag
    ⟨x.more more,y⟩
  have cap : max s.need (s.cost+guard) ≤ K + slack ρ hs := by
    obtain ⟨σ,ag,wf',path',le⟩ := aid_some act scope wf path pos
    have ⟨loops,same⟩ := loops_ ag le
    exact same ▸ reach run sub wf' path' (Nat.lt_of_lt_of_le pos le) h.bound loops (h.pays.agree ag)
  have begins := a.call.dials h.at_ wf path op here stack
  have steps := Placed.steps op here
  have free : (a.call.message ρ).transfer = 0 := by rw [a.call.transfer_eq,a.static]; rfl
  have none_ : stipend (a.call.message ρ) = 0 := by unfold stipend; rw [free]; rfl
  have readOnly : (ticket p (a.call.message ρ)).child.readOnly = true := by
    change (match (if o.static then World.Kind.staticCall else .call (o.value.den ρ)) with
      | .staticCall => true | _ => p.env.readOnly) = true
    rw [a.static]; rfl
  dsimp only at begins
  by_cases low : p.env.gas < overhead p (a.call.message ρ)
  · rw [ite_eq_left low] at begins
    rw [begins] at steps
    exact .short (fails steps) (by omega)
  rw [ite_eq_right low] at begins
  have links := h.at_.links
  have vars : t.vars = s.vars+2 := congrArg Sym.vars a.after
  have fwd : forwarded (p.env.gas - overhead p (a.call.message ρ)) (a.call.message ρ).requested =
      (p.env.gas - overhead p (a.call.message ρ)) - (p.env.gas - overhead p (a.call.message ρ))/64 :=
    forwarded_all (Nat.le_trans (Nat.sub_le _ _) rich)
  have gas_ : (ticket p (a.call.message ρ)).child.gas = (p.env.gas - overhead p (a.call.message ρ)) -
      (p.env.gas - overhead p (a.call.message ρ))/64 := by
    change forwarded _ _ + stipend _ = _
    rw [none_,Nat.add_zero,fwd]
  obtain ⟨L,found,address,right⟩ := aided.named (h := a.aid) (by have := a.here; rw [← out] at this; exact this)
  have to : (a.call.message ρ).target = Fin.ofNat _ a.aid.address := by
    change Fin.ofNat _ (o.target.den ρ) = _
    rw [num_den (ρ := ρ) a.target]
  have kind : (a.call.message ρ).kind = .staticCall := by
    change (if o.static then World.Kind.staticCall else .call (o.value.den ρ)) = _
    rw [a.static]; rfl
  have library (e : Event) : P.library ⟨p,e⟩ = some L := by
    refine Package.library_some (by change P.libraries.find? (·.calls.contains p.cpu.pc) = _; rw [h.at_.pc]; exact found)
      ⟨EVM.slice (EVM.slice p.cpu.memory 0 ((a.call.message ρ).memorySize p.cpu.memory)) (a.call.message ρ).inOffset (a.call.message ρ).inSize,?_⟩
    unfold Talk.asks; dsimp only
    rw [(a.call.asks h.at_ wf path op here stack).1]
    change some ((a.call.message ρ).kind,(a.call.message ρ).target.val,_) = _
    rw [kind,to,← address]; rfl
  have law_ : a.aid.law.holds (args.map (W.den ρ)) 0 := a.law ▸ h.pays _ begs _ rfl ρ (.refl (Nat.succ_pos 0) ρ) wf path links.asks
  have ⟨_,data⟩ := a.call.asks h.at_ wf path op here stack
  have ⟨selector,heads⟩ := Help.args_den wf a.found
  have input : (ticket p (a.call.message ρ)).child.data = a.call.data.den ρ := data
  have ledger : (ticket p (a.call.message ρ)).entry.ledger = p.journal.ledger := by
    change Ledger.transfer _ _ _ _ = _
    change Ledger.transfer p.journal.ledger p.env.owner _ (a.call.message ρ).transfer = _
    rw [free]; exact ite_eq_left (.inl rfl)
  have same : Same s {t with aids := s.aids} := by rw [a.after]; exact ⟨rfl,rfl,rfl,⟨[],rfl⟩,rfl⟩
  refine .aid (t := s.lend cost guard t) (m := a.call.message ρ) (hot := false) (hs := hs) (fun e => ⟨L,library e⟩) ?_
    ⟨same.sent,same.outer,same.epoch,same.brief,rfl⟩ (by change ∀ i ∈ s.aids, i ∈ t.aids; rw [a.after]; exact fun _ => List.mem_cons_of_mem _)
    (by unfold Placed.message; cases o.static <;> nofun) rfl ?_ ?_
  · by_cases no : p.journal.depth + 1 > 1024 ∨ p.journal.ledger.balance p.env.owner < (a.call.message ρ).transfer
    · rw [ite_eq_left no] at begins
      rw [begins] at steps
      exact .inr ⟨_,rfl,steps,begins,by rw [free] at no; omega⟩
    · rw [ite_eq_right no,foreign_builtin (by
        change precompile (a.call.message ρ).target = false
        rw [to]
        have here := a.here
        rw [← out] at here
        exact aided.native _ (List.mem_of_find?_eq_some here))] at begins
      rw [begins] at steps
      exact .inl steps
  · rcases a.closed with shut | still
    · exact .inl ((entry_at own).mpr (shut_phase sc wf h.at_ h.kept (out ▸ shut) _))
    · exact .inr ⟨readOnly,(entry_at own).mpr (by rw [free]; exact still_phase sc h.at_ h.kept h.tied past (out ▸ still))⟩
  intro b o' ans serves
  have ownd : ρ.frame.codeAt = ρ.frame.owner := sc.body.trans sc.owner.symm
  -- what the bytes of the library say about this answer
  have told : (finishCall (ticket p (a.call.message ρ)) b).journal.ledger = p.journal.ledger ∧
      (ticket p (a.call.message ρ)).child.gas ≤ b.gasLeft + a.aid.gas ∧
      (b.exit.success = false → (ticket p (a.call.message ρ)).child.gas < a.aid.gas ∨ 1024 ≤ p.journal.depth) ∧
      a.aid.fact.holds ((if b.exit.success then 1 else 0) :: (World.Calls.data b.exit).length ::
        ((List.range a.aid.outputs).map fun i => EVM.read 32 ((World.Calls.data b.exit).drop (32*i))) ++
          Abi.head (a.call.data.den ρ) a.aid.inputs) 0 ∧
      (b.exit.success = true → World.Calls.data b.exit = [] → L.Absent (ticket p (a.call.message ρ)) b) := by
    have failed (no : b.exit.success = false) : (finishCall (ticket p (a.call.message ρ)) b).journal.ledger = p.journal.ledger := by
      rw [finish_journal,no]; rfl
    rcases serves with ⟨e,left,deep⟩ | serves
    · have no : b.exit.success = false := by rw [e]; rfl
      exact ⟨failed no,by omega,fun _ => .inr deep,.inl (by rw [no]; rfl),fun yes => by rw [no] at yes; contradiction⟩
    rcases serves L (library _) with serves | absent
    case inr =>
      -- nobody is there, so the machine stops at once
      have none_ : image (start (ticket p (a.call.message ρ)).entry (ticket p (a.call.message ρ)).child) = [] := by
        change (ticket p (a.call.message ρ)).entry.ledger.code (a.call.message ρ).target = _; rw [to,← address]; exact absent.code
      obtain ⟨gas_,exit,kept⟩ := run_empty none_ absent.ran
      have yes : b.exit.success = true := by rw [exit]; rfl
      refine ⟨?_,by rw [gas_]; omega,fun no => by rw [yes] at no; contradiction,.inr (.inl (by rw [exit]; rfl)),fun _ _ => absent⟩
      rw [finish_journal,yes]; exact kept.trans ledger
    have sane : Sound.Sane (ticket p (a.call.message ρ)).entry (ticket p (a.call.message ρ)).child :=
      ⟨by rw [ledger]; exact h.ether_here,by
          have deep := sc.deep
          have least := Sound.overhead_least p (a.call.message ρ)
          change _ ≤ Sound.allowance (p.journal.depth+1)
          rw [links.depth,Sound.allowance,gas_]
          omega,by change (a.call.message ρ).transfer < _; rw [free]; exact Nat.two_pow_pos 256,
        by rw [input,a.call.data_length h.at_ wf path]; exact a.short⟩
    have done := right (j := (ticket p (a.call.message ρ)).entry) (f := (ticket p (a.call.message ρ)).child) (b := b)
      to rfl (by change (ticket p (a.call.message ρ)).entry.ledger.code (a.call.message ρ).target = _; rw [to,← address]; exact serves.code)
      (by change ∀ k, k < _ → (ticket p (a.call.message ρ)).entry.ledger.state.current (a.call.message ρ).target k < _; rw [to,← address]; exact serves.words)
      (by change ∀ k, k < _ → (ticket p (a.call.message ρ)).entry.ledger.state.transient (a.call.message ρ).target k < _; rw [to,← address]; exact serves.brief)
      sane (by intro x; rw [ledger]; exact h.sized_here x) readOnly free (by rw [input,a.call.data_length h.at_ wf path,a.size]) (by rw [input]; exact selector)
      (by rw [input,← heads]; exact law_) serves.ran
    obtain ⟨kept,⟨no,few⟩ | ⟨bs,exit,long,used,says⟩⟩ := done
    · exact ⟨failed no,by omega,fun _ => .inl few,.inl (by rw [no]; rfl),fun yes => by rw [no] at yes; contradiction⟩
    · have yes : b.exit.success = true := by rw [exit]; rfl
      refine ⟨?_,used,fun no => by rw [yes] at no; contradiction,.inr (.inr ⟨?_,?_⟩),fun _ empty => ?_⟩
      rotate_left 3
      · rw [exit] at empty
        change bs = [] at empty
        rw [empty] at long
        have := a.some_
        change 0 = _ at long
        omega
      · rw [finish_journal,yes]; exact kept.trans ledger
      · rw [exit]; exact long
      · rw [yes,exit]
        change a.aid.says.holds (1 :: bs.length :: _) 0
        rw [long,← input]; exact says
  obtain ⟨kept,used,fails_,says,gone⟩ := told
  have facts := a.call.quiet_returns (a := a.aid) (args := args) (b := {b with observed := o'}) h.at_ wf path pos stack scope rfl
    (by rw [sc.owner]; exact ans.calm) kept ans.warm (ans.sized _) ans.size (h.rich ans.ether) a.found says inside
  dsimp only at facts
  generalize sel : a.call.answer ρ (finishCall (ticket p (a.call.message ρ)) {b with observed := o'}) b.exit.success (fun _ _ => 0) = σ at facts
  obtain ⟨ag,wf',path',at'⟩ := facts
  rw [← a.after] at path' at'
  have flag : σ.var s.vars = if b.exit.success then 1 else 0 := by rw [← sel]; exact ite_eq_left rfl
  have ⟨loops,same_⟩ := loops_ ag (by omega)
  have outer : t.outer = s.outer := same.outer
  have less := ans.gas
  have reply : σ.reply s.vars = World.Calls.data b.exit := by rw [← sel]; exact ite_eq_left rfl
  refine ⟨σ,ag,⟨⟨n,_,run,sub⟩,wf',path',?_,at'.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,?_,?_,?_,?_,?_,
    same.outer.trans (h.tied.trans (congrArg newest same.sent.symm)),?_,?_,?_,?_,?_,?_,
    h.bound,loops,?_,h.pays.agree ag,?_⟩,?_⟩
  rotate_right
  · intro i m
    change i ∈ t.aids at m
    rw [a.after] at m
    rcases List.mem_cons.mp m with rfl | m
    · refine .inr fun yes empty => ?_
      have yes : b.exit.success = true := by
        rw [flag] at yes
        cases e : b.exit.success with
        | true => rfl
        | false => rw [e] at yes; exact absurd rfl yes
      exact ⟨yes,L,_,_,library _,rfl,gone yes (reply ▸ empty)⟩
    · exact .inl m
  · change 0 < t.vars; omega
  · rw [ag.frame,same_]
    change _ ≤ (p.env.gas - overhead p (a.call.message ρ)) - forwarded (p.env.gas - overhead p (a.call.message ρ))
      (a.call.message ρ).requested + b.gasLeft + (s.cost+cost) + _
    rw [fwd]
    omega
  · rw [ag.frame]
    change (p.env.gas - overhead p (a.call.message ρ)) - forwarded (p.env.gas - overhead p (a.call.message ρ))
      (a.call.message ρ).requested + b.gasLeft ≤ _
    rw [fwd]
    omega
  · change s.cost+cost ≤ max s.need (s.cost+guard); omega
  · intro i e
    change t.fuel = _ at e
    rw [a.after] at e; cases e
  · change t.outer < t.vars; have := h.outer; omega
  · exact (ag.kept scope h.kept).grow same.epoch same.brief
  · change Sized (σ.world t.outer); rw [outer,ag.world _ h.outer]; exact h.sized
  · change CodeStays _ (σ.world t.outer); rw [outer,ag.world _ h.outer,ag.base]; exact h.stays
  · change Sound.supply (σ.world t.outer).ledger.balance < _; rw [outer,ag.world _ h.outer]; exact h.ether
  · change (σ.world t.outer).ledger.state.timestamp = _; rw [outer,ag.world _ h.outer,ag.base]; exact h.time
  · exact ag.purse h.outer h.sents h.purse outer same.sent
  · intro x m
    change x ∈ t.sent at m
    rw [same.sent] at m
    exact Sent.within_more (h.sents x m) (by change s.vars ≤ t.vars; omega)
  · intro i m
    change i ∈ t.aids at m
    rw [a.after] at m
    change i < t.vars ∧ _
    rcases List.mem_cons.mp m with rfl | m
    · refine ⟨by omega,fun zero => ?_⟩
      rw [flag] at zero
      have no : b.exit.success = false := by
        cases e : b.exit.success with
        | false => rfl
        | true => rw [e] at zero; contradiction
      rw [ag.frame,ag.base]
      rcases fails_ no with few | deep
      · have := lean_gas gas_ few
        exact .inl (by omega)
      · exact .inr (links.depth ▸ deep)
    · have ⟨lt,x⟩ := h.excused i m
      refine ⟨by omega,fun zero => ?_⟩
      rw [ag.var i lt] at zero
      rw [ag.frame,ag.base]; exact x zero

/-- A call that the machine itself answers is a turn of the executor. -/
theorem Stage.echo (sc : Scene P asked me φ ρ) {helps : List Help} (known : c.outside = some (P.outside helps))
    (aided : P.Aided helps) (img : c.For (image p)) (h : Stage c K U all ρ s p hot hs)
    {n cost : Nat} {ls : List Leaf} (act : symStep c s = .copy cost t) (scope : s.within s.vars = true) (weighs : c.weighs t.pc = true)
    (run : walk c n false hs (s.pay cost t) = .ok ls) (sub : ∀ l ∈ ls, l ∈ all) :
    Turn P asked me φ flow c K U all ρ s p := by
  have wf := h.wf
  have path := h.path
  have pos := h.pos
  have gas := h.gas
  have most := h.most
  obtain ⟨o,b,byte,out,op,stack,ran⟩ := symStep_dials (m := .copy cost t) trivial act
  rw [known] at out
  obtain ⟨a⟩ := Operands.echoes ran
  have here : (image p)[p.cpu.pc]? = some b := by rw [h.at_.pc]; exact img.at_ byte
  have rich : p.env.gas ≤ o.gas.den ρ := by
    obtain ⟨x,e,f⟩ := a.fuel
    rw [f]; exact (h.fuel x e).2
  have fee := a.overhead_le h.at_ wf path
  have price := a.price
  have links := h.at_.links
  have begins := a.begins h.at_ wf path op here stack rich fun enough => by
    have deep := sc.deep
    rw [← links.depth] at deep
    refine Nat.lt_of_not_le fun many => ?_
    have := Sound.allowance_deep many
    omega
  have steps := Placed.steps op here
  by_cases low : p.env.gas < overhead p (a.message ρ)
  · rw [ite_eq_left low] at begins
    rw [begins] at steps
    obtain ⟨path',more⟩ := copy_some act
    have ⟨loops,_⟩ := h.loops.agree (.refl pos ρ)
    have cap : max s.need (s.cost+cost) ≤ K + slack ρ hs :=
      reach run sub wf (by unfold Sym.holds Sym.pay; dsimp only; rw [path']; exact path) (Nat.lt_of_lt_of_le pos more) h.bound (loops.more more) h.pays
    exact .short (fails steps) (by omega)
  rw [ite_eq_right low] at begins
  rw [begins] at steps
  obtain ⟨path',more⟩ := copy_some act
  have ⟨loops,_⟩ := h.loops.agree (.refl pos ρ)
  have cap : max s.need (s.cost+cost) ≤ K + slack ρ hs :=
    reach run sub wf (by unfold Sym.holds Sym.pay; dsimp only; rw [path']; exact path) (Nat.lt_of_lt_of_le pos more) h.bound (loops.more more) h.pays
  have foreign (e : Event) : P.library ⟨p,e⟩ = none := by
    have : helps.find? (·.pc = p.cpu.pc) = none := by
      have plain := a.alone
      rw [h.at_.pc]; rw [← Option.some.inj out] at plain; exact plain
    exact Package.library_none (aided.others this)
  have gas_ : (ticket p (a.message ρ)).child.gas = (p.env.gas - overhead p (a.message ρ)) -
      (p.env.gas - overhead p (a.message ρ))/64 := by
    change forwarded _ _ + stipend _ = _
    unfold stipend; rw [a.transfer,a.forwards rich]; rfl
  refine .copy foreign steps begins ?_
  by_cases poor : (ticket p (a.message ρ)).child.gas < 15 + 3*EVM.words a.n
  · obtain ⟨few,at_pc,same,bound,none_⟩ := a.fails rich poor
    refine .inl ⟨fails (weighs_fails (c := c) ?_ (by rw [same]; exact img) few),?_⟩
    · rw [at_pc,h.at_.pc]
      have : t.pc = s.pc+1 := by rw [a.after]; rfl
      rw [← this]; exact weighs
    · rw [none_]; omega
  obtain ⟨ag,wf',path',at'⟩ := a.returns h.at_ wf path pos stack scope poor
  have same : Same s t := by rw [a.after]; exact ⟨rfl,rfl,rfl,⟨[],rfl⟩,rfl⟩
  have ⟨loops,equal⟩ := h.loops.agree ag
  have left_ : (a.echo p ρ).gasLeft = (ticket p (a.message ρ)).child.gas - (15 + 3*EVM.words a.n) := by
    unfold Echoed.echo; dsimp only; rw [ite_eq_right poor]
  refine .inr ⟨_,s.pay cost t,false,hs,ag,⟨same.sent,same.outer,same.epoch,same.brief,same.aids⟩,⟨n,_,run,sub⟩,wf',path',Nat.lt_of_lt_of_le pos more,
    at'.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,?_,?_,?_,?_,?_,by change t.outer = newest t.sent; rw [same.outer,same.sent]; exact h.tied,
    (ag.kept scope h.kept).grow same.epoch same.brief,?_,?_,?_,?_,?_,
    h.bound,loops.more more,fun x m => Sent.within_more (h.sents x (same.sent ▸ m)) more,h.pays.agree ag,
    h.excused.agree ag (fun i m => (h.excused i m).1) same.aids more (Nat.le_add_right _ _)⟩
  · rw [ag.frame,equal]
    change _ ≤ (p.env.gas - overhead p (a.message ρ)) - forwarded (p.env.gas - overhead p (a.message ρ))
      (a.message ρ).requested + (a.echo p ρ).gasLeft + (s.cost+cost) + _
    rw [a.forwards rich]
    omega
  · rw [ag.frame]
    change (p.env.gas - overhead p (a.message ρ)) - forwarded (p.env.gas - overhead p (a.message ρ))
      (a.message ρ).requested + (a.echo p ρ).gasLeft ≤ _
    rw [a.forwards rich]
    omega
  · change s.cost+cost ≤ max s.need (s.cost+cost); omega
  · intro i e
    change t.fuel = _ at e
    rw [a.after] at e; cases e
  · change t.outer < t.vars; rw [same.outer]; exact Nat.lt_of_lt_of_le h.outer more
  · change Sized (Val.world _ t.outer); rw [same.outer,ag.world _ h.outer]; exact h.sized
  · change CodeStays _ (Val.world _ t.outer); rw [same.outer,ag.world _ h.outer,ag.base]; exact h.stays
  · change Sound.supply (Val.world _ t.outer).ledger.balance < _; rw [same.outer,ag.world _ h.outer]; exact h.ether
  · change (Val.world _ t.outer).ledger.state.timestamp = _; rw [same.outer,ag.world _ h.outer,ag.base]; exact h.time
  · exact ag.purse h.outer h.sents h.purse same.outer same.sent

set_option maxHeartbeats 1600000 in
/-- Every instruction of the machine is a turn of the executor, which does not
stand at a new head. -/
theorem Stage.turn (sc : Scene P asked me φ ρ)
    {helps : List Help} (known : c.outside = some (P.outside helps)) (aided : P.Aided helps) (kids : ∀ x ∈ P.children, Quiet x.2)
    (img : c.For (image p))
    (asks : ∀ b, Storage.question p = some b → b ∈ ρ.asked) (h : Stage c K U all ρ s p hot hs)
    (same_ : ρ.asked = asked) (shown : Shown P flow all ρ) (past : Past P ρ flow s.sent)
    (none_ : (if hot then none else c.headAt s) = none) :
    Turn P asked me φ flow c K U all ρ s p := by
  obtain ⟨n,ls,run,sub⟩ := h.run
  induction n generalizing s ls hot hs with
  | zero => contradiction
  | succ n ih =>
    have wf := h.wf
    have path := h.path
    have pos := h.pos
    have gas := h.gas
    have most := h.most
    have cap := reach run sub wf path pos h.bound h.loops h.pays
    have sound := step_sound h.at_ wf path (fun _ => h.sized_here) h.purse_here asks img
    -- a later state has the same loops
    have loops_ {σ : Val} {u : Sym} (ag : Agree s.vars ρ σ) (more : s.vars ≤ u.vars) :
        Loops c (Resumes c all) K σ u.vars hs ∧ slack σ hs = slack ρ hs :=
      have ⟨a,b⟩ := h.loops.agree ag
      ⟨a.more more,b⟩
    rw [walk,none_] at run
    dsimp only at run
    split at run <;> rename_i act <;> rw [act] at sound
    · contradiction
    · -- the end
      rename_i cost k data
      cases run
      have mem := sub _ (List.mem_singleton_self _)
      have cap : max s.need (s.cost+cost) ≤ K := (h.bound _ mem).resolve_left
        fun v => v ρ wf path
      have ends (left : Nat) (e : step p = .halt (k.exit (data.den ρ)) left)
          (paid : k ≠ .fault → ρ.frame.gas ≤ left + K + U) : Turn P asked me φ flow c K U all ρ s p :=
        .stop mem rfl path
          (h.at_.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ⟨rfl,rfl,rfl,⟨[],rfl⟩,rfl⟩ e paid h.excused
      by_cases ne : k = .fault
      · subst ne; exact ends 0 sound fun no => absurd rfl no
      have ⟨paid,le,stop⟩ : ∃ d, d ≤ cost ∧ step p = if p.env.gas < d then .halt .exception 0
          else .halt (k.exit (data.den ρ)) (p.env.gas-d) := by
        cases k
        · exact sound
        · exact sound
        · exact absurd rfl ne
      split at stop
      · exact .short (fails stop) (by omega)
      · exact ends _ stop fun _ => by omega
    · -- a question
      rename_i q
      split at run
      · -- both paths go on as one
        next g parts =>
        obtain ⟨waits,path',vars',asks',_,_,made⟩ := parting_made parts
        split at run <;> cases run
        next a b r ha hb hr =>
        have into {l : Leaf} : l ∈ a ∨ l ∈ b ∨ l ∈ r → l ∈ all := fun m => sub l (by
          rcases m with m | m | m
          · exact List.mem_append_left _ (List.mem_append_left _ m)
          · exact List.mem_append_left _ (List.mem_append_right _ m)
          · exact List.mem_append_right _ m)
        have loops : Loops c (Resumes c all) K ρ s.vars (g :: hs) :=
          .wait waits (Nat.le_of_eq vars') made ⟨n,r,hr,fun l m => into (.inr (.inr m))⟩
            (by unfold Sym.holds; rw [path']; exact path) (by rw [asks']; exact h.at_.links.asks)
            (by rw [vars']; exact pos) (by rw [vars']; exact h.loops)
        have gas : ρ.frame.gas + slack ρ (g :: hs) ≤ p.env.gas + s.cost + U := by
          rw [slack_waits waits]; exact gas
        rcases q.total ρ with f | f
        · exact (ih (s := s.assume (q.fact true)) (past := past) ⟨⟨n,_,ha,fun l m => into (.inl m)⟩,wf,assume_holds wf path f,pos,
            h.at_.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,gas,most,h.need,h.fuel,h.outer,h.tied,h.kept,h.sized,h.stays,h.ether,h.time,h.purse,
            h.bound,loops,h.sents,h.pays,h.excused⟩ rfl _ ha fun l m => into (.inl m)).back
        · exact (ih (s := s.assume (q.fact false)) (past := past) ⟨⟨n,_,hb,fun l m => into (.inr (.inl m))⟩,wf,assume_holds wf path f,pos,
            h.at_.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,gas,most,h.need,h.fuel,h.outer,h.tied,h.kept,h.sized,h.stays,h.ether,h.time,h.purse,
            h.bound,loops,h.sents,h.pays,h.excused⟩ rfl _ hb fun l m => into (.inr (.inl m))).back
      split at run <;> cases run
      next a b ha hb =>
      rcases q.total ρ with f | f
      · exact (ih (s := s.assume (q.fact true)) (past := past) ⟨⟨n,_,ha,fun l m => sub l (List.mem_append_left _ m)⟩,wf,assume_holds wf path f,pos,
          h.at_.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,gas,most,h.need,h.fuel,h.outer,h.tied,h.kept,h.sized,h.stays,h.ether,h.time,h.purse,
          h.bound,h.loops,h.sents,h.pays,h.excused⟩ rfl _ ha fun l m => sub l (List.mem_append_left _ m)).back
      · exact (ih (s := s.assume (q.fact false)) (past := past) ⟨⟨n,_,hb,fun l m => sub l (List.mem_append_right _ m)⟩,wf,assume_holds wf path f,pos,
          h.at_.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,gas,most,h.need,h.fuel,h.outer,h.tied,h.kept,h.sized,h.stays,h.ether,h.time,h.purse,
          h.bound,h.loops,h.sents,h.pays,h.excused⟩ rfl _ hb fun l m => sub l (List.mem_append_right _ m)).back
    · -- GAS
      split at run <;> try contradiction
      next ok =>
      have sound : step p = advance p 2 0
        ⟨p.cpu.pc+1,(p.env.gas-2) :: p.cpu.stack,p.cpu.memory⟩ p.journal := sound
      have size : p.cpu.stack.length = s.stack.length := by rw [h.at_.stack,List.length_map]
      by_cases low : p.env.gas < 2
      · rw [advance,ite_eq_left (.inl low)] at sound
        have agree := ρ.with_agree pos 0
        have ⟨loops,same⟩ := loops_ (u := s.reading) agree (Nat.le_succ _)
        have : max s.need (s.cost+2) ≤ K + slack ρ hs := same ▸ reach run sub (wf.with (n := s.vars) (v := 0) (by decide))
          (have h := agree.holds ok.2 path; h) (Nat.succ_pos s.vars) h.bound loops (h.pays.agree agree)
        exact .short (fails sound) (by omega)
      · have small : p.env.gas-2 < modulus :=
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt most (Nat.lt_trans wf.gas (by decide)))
        rw [advance,ite_eq_right (by simp only [List.length_cons,size]; omega)] at sound
        have sound : step p = .next (next p 2
          ⟨p.cpu.pc+1,(p.env.gas-2) :: p.cpu.stack,p.cpu.memory⟩ p.journal) := sound
        have agree := ρ.with_agree pos (p.env.gas-2)
        have at' := agree.at_ ok.2 h.at_
        obtain ⟨b,byte⟩ := symStep_byte (by rw [act]; nofun)
        refine .go sound (no_call img h.at_ byte ?_) agree (t := s.reading) (hot := false) (hs := hs) ⟨rfl,rfl,rfl,⟨[],rfl⟩,rfl⟩ ?_
        · refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩ <;>
            rcases symStep_remote byte (by simp [e]) with ⟨_,x⟩ | ⟨_,d,x⟩ <;> rw [act] at x <;> first | contradiction | (subst x; exact d)
        · have ⟨loops,same⟩ := loops_ (u := s.reading) agree (Nat.le_succ _)
          refine ⟨⟨n,_,run,sub⟩,wf.with small,(have h := agree.holds ok.2 path; h),Nat.succ_pos _,
            ⟨regas at'.env _,congrArg (·+1) h.at_.pc,?_,at'.mem,at'.ret,
            at'.links.same rfl rfl rfl rfl rfl rfl⟩,?_,?_,?_,?_,?_,h.tied,(agree.kept (s := s) ok.2 h.kept :),?_,?_,h.ether,h.time,h.purse,h.bound,loops,
            fun x m => Sent.within_more (h.sents x m) (Nat.le_succ _),h.pays.agree agree,
            h.excused.agree agree (fun i m => (h.excused i m).1) rfl (Nat.le_succ _) (Nat.le_refl _)⟩
          · change _ :: p.cpu.stack = _ :: _
            rw [at'.stack]
            exact congrArg (· :: _) (ite_eq_left rfl).symm
          · rw [same]
            change ρ.frame.gas + _ ≤ p.env.gas-2 + (s.cost+2) + U
            omega
          · change p.env.gas-2 ≤ ρ.frame.gas
            omega
          · change s.cost+2 ≤ max s.need (s.cost+2)
            omega
          · intro i e
            cases e
            exact ⟨Nat.lt_succ_self _,Nat.le_of_eq (ite_eq_left rfl).symm⟩
          · exact Nat.lt_succ_of_lt h.outer
          · exact h.sized
          · exact h.stays
    · -- a call
      rename_i cost t
      split at run <;> try contradiction
      next ok =>
      obtain ⟨ls',run,sub',offers⟩ := walk_offers run
      have offers := fun h => sub _ (offers h)
      have sub := fun l m => sub l (sub' l m)
      clear sub'
      obtain ⟨o,b,byte,out,op,stack,ran⟩ := symStep_call act
      rw [known] at out
      obtain ⟨pl,price,after,plain⟩ := Operands.placed ran
      have here : (image p)[p.cpu.pc]? = some b := by rw [h.at_.pc]; exact img.at_ byte
      have own : p.env.owner = me := by
        rw [h.at_.env]; exact sc.owner
      have rich (all : pl.named = none) : p.env.gas ≤ o.gas.den ρ := by
        obtain ⟨x,e,f⟩ := pl.fuel all
        rw [f]; exact (h.fuel x e).2
      have named (e : Event) : (Talk.mk p e).named = some (o.gas.den ρ) := by
        unfold Talk.named; dsimp only
        rw [(pl.asks h.at_ wf path op here stack).1]; rfl
      have fee := Nat.le_trans (pl.overhead_le h.at_ wf path) pl.least_le
      rw [← price] at fee
      have cap : max s.need (s.cost+cost) ≤ K + slack ρ hs := by
        obtain ⟨σ,ag,wf',path',le⟩ := answer_some act ok.1 wf path pos
        have ⟨loops,same⟩ := loops_ (u := s.pay cost t) ag le
        exact same ▸ reach run sub wf' path' (Nat.lt_of_lt_of_le pos le) h.bound loops (h.pays.agree ag)
      have begins := pl.dials h.at_ wf path op here stack
      have steps := Placed.steps op here
      have rest := fee_lt (p := p) (pl.message ρ)
      dsimp only at begins
      by_cases low : p.env.gas < overhead p (pl.message ρ)
      · rw [ite_eq_left low] at begins
        rw [begins] at steps
        exact .short (fails steps) (by omega)
      rw [ite_eq_right low] at begins
      have links := h.at_.links
      have vars : t.vars = s.vars+2 := by rw [after]; rfl
      have sent : t.sent = pl.sent :: s.sent := congrArg Sym.sent after
      have scope : pl.sent.within t.vars = true := by
        have all := ok.2
        simp only [Sym.within,Bool.and_eq_true] at all
        exact List.all_eq_true.mp all.2 _ (sent ▸ List.mem_cons_self)
      have gas_ : (ticket p (pl.message ρ)).child.gas = forwarded (p.env.gas - overhead p (pl.message ρ))
          (pl.message ρ).requested + stipend (pl.message ρ) := rfl
      have fle := forwarded_le (p.env.gas - overhead p (pl.message ρ)) (pl.message ρ).requested
      have used : s.cost + cost ≤ K + slack ρ hs := by omega
      have foreign (e : Event) : P.library ⟨p,e⟩ = none := by
        have : helps.find? (·.pc = p.cpu.pc) = none := by rw [h.at_.pc]; rw [← Option.some.inj out] at plain; exact plain
        exact Package.library_none (aided.others this)
      have full (e : Event) : (Talk.mk p e).Names pl.sent.gas := by
        change (Talk.mk p e).Names pl.named
        cases all : pl.named with
        | none =>
          intro r is
          rw [named e] at is
          rw [← Option.some.inj is]; exact rich all
        | some c =>
          refine ⟨_,named e,?_⟩
          rw [← (pl.capped all).1]
          exact (o.gas.range_has wf path 8).2
      refine .call (t := s.pay cost t) (x := pl.sent) (m := pl.message ρ) (hot := false) (hs := hs) (full := full) foreign ?_ ?_
        (by change t.aids = _; rw [after]; rfl) rfl scope rfl vars ?_
        (by unfold Placed.message; cases o.static <;> nofun) rfl rfl ?_ ?_ own ?_ ?_ ?_ ?_ ?_
      · by_cases no : p.journal.depth + 1 > 1024 ∨ p.journal.ledger.balance p.env.owner < (pl.message ρ).transfer
        · rw [ite_eq_left no] at begins
          rw [begins] at steps
          exact .inr (.inl ⟨_,rfl,steps,begins⟩)
        · rw [ite_eq_right no] at begins
          split at begins
          · rw [begins] at steps
            exact .inr (.inr ⟨_,steps,begins⟩)
          · rw [begins] at steps
            exact .inl steps
      · exact sent
      · change t.outer = _; rw [after]; rfl
      · intro e
        have ⟨form,data⟩ := pl.asks h.at_ wf path op here stack
        unfold Talk.asks
        dsimp only
        rw [form]
        change some (_,_,EVM.slice (EVM.slice p.cpu.memory 0 _) (o.off.den ρ) pl.n) = _
        rw [data]
        unfold Sent.asks Placed.message Placed.sent
        cases o.static <;> rfl
      · intro σ ag wf_
        have all := ok.1
        simp only [Sym.within,Bool.and_eq_true] at all
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,st⟩,mem⟩,_⟩,_⟩,_⟩,logs⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := all
        rw [stack] at st
        constructor
        · unfold Sent.asks
          have target : o.target.within s.vars = true :=
            List.all_eq_true.mp st _ (by unfold Operands.stack; split <;> simp)
          have data : pl.sent.data.den σ = pl.sent.data.den ρ := pl.data_same h.at_ wf path ok.1 stack ag wf_
          have value : o.static = false → o.value.den σ = o.value.den ρ := fun no =>
            ag.den (List.all_eq_true.mp st _ (by unfold Operands.stack; rw [no]; simp))
          rw [data,show pl.sent.target = o.target from rfl,ag.den target]
          unfold Placed.sent
          dsimp only
          cases no : o.static
          · simp only [Bool.false_eq_true,↓reduceIte]; rw [value no]
          · rfl
        · exact List.map_congr_left fun l m => ag.log (List.all_eq_true.mp logs l (List.mem_reverse.mp m))
      · intro σ ag
        have all := ok.1
        simp only [Sym.within,Bool.and_eq_true] at all
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,st⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := all
        rw [stack] at st
        rw [pl.transfer_eq]
        change (if o.static then W.lit 0 else o.value).den σ = _
        cases no : o.static
        · exact ag.den (List.all_eq_true.mp st _ (by unfold Operands.stack; rw [no]; simp))
        · rfl
      · have out := Option.some.inj out
        by_cases none_ : pl.sent.during = []
        · refine .inl ⟨none_,?_⟩
          rcases pl.closed with shut | ⟨static,still⟩ | some_
          · exact .inl ((entry_at own).mpr (shut_phase sc wf h.at_ h.kept (out ▸ shut) _))
          · refine .inr ⟨?_,(entry_at own).mpr (by
              rw [show (pl.message ρ).transfer = 0 by rw [pl.transfer_eq,static]; rfl]
              exact still_phase sc h.at_ h.kept h.tied past (out ▸ still))⟩
            change (match (if o.static then World.Kind.staticCall else .call (o.value.den ρ)) with
              | .staticCall => true | _ => p.env.readOnly) = true
            rw [static]; rfl
          · exact absurd none_ some_
        · refine .inr ⟨none_,?_,?_⟩
          · rw [show pl.sent.during = (P.outside helps).open_ o.static s by rw [out]; rfl] at none_ ⊢
            exact open_names none_
          have opens : t.opens = true := by
            unfold Sym.opens; rw [sent]; simpa using none_
          have shows := shown.2 _ (offers opens) rfl ρ (.refl (Nat.succ_pos 0) ρ) wf path links.asks
            (by change Past P ρ flow t.sent.tail; rw [sent]; exact past)
          unfold Leaf.Shows at shows
          rw [show (s.offers cost t).state.sent = pl.sent :: s.sent from sent] at shows
          obtain ⟨q,u,k,follows,sends,_,stands,backs⟩ := shows
          have good := (follows.holds shown.1 fun x m some_ => by
            obtain ⟨y,mem,rfl⟩ := List.mem_map.mp m
            exact past.good y (List.mem_reverse.mp mem) some_).1
          have during : pl.sent.during = (P.outside helps).open_ o.static s := by rw [out]; rfl
          -- the ether before the call and the value, as the machine sees them
          have purse : ρ.balance (newest s.sent) = p.journal.ledger.balance me := by
            rw [← h.tied,← sc.owner,links.balance]; rfl
          have value : pl.sent.value.den ρ = (pl.message ρ).transfer := by
            rw [pl.transfer_eq]
            change (if o.static then W.lit 0 else o.value).den ρ = _
            cases o.static <;> rfl
          rw [purse,value] at backs
          refine ⟨q,u,k,follows,sends,?_,fun funds => (entry_at own).mpr ?_⟩ <;> rw [during] at none_ ⊢
          · refine window_phase (paid := 0) sc wf h.at_ h.kept none_ good (same_ ▸ stands) (backs.more ?_)
            unfold unspent; split <;> omega
          · refine window_phase sc wf h.at_ h.kept none_ good (same_ ▸ stands) ?_
            unfold unspent at backs; rwa [ite_eq_left funds] at backs
      · cases all : pl.named with
        | none =>
          left
          have fwd : forwarded (p.env.gas - overhead p (pl.message ρ)) (pl.message ρ).requested =
              (p.env.gas - overhead p (pl.message ρ)) - (p.env.gas - overhead p (pl.message ρ))/64 :=
            forwarded_all (Nat.le_trans (Nat.sub_le _ _) (rich all))
          rw [gas_,fwd]
          omega
        | some c =>
          right
          intro e
          obtain ⟨top,zero,_,g,mem,le⟩ := pl.capped all
          have most : o.gas.den ρ ≤ c := top ▸ (o.gas.range_has wf path 8).2
          refine ⟨?_,_,named e,g,?_,Nat.le_trans most le⟩
          · have form := (pl.asks h.at_ wf path op here stack).1
            have data : EVM.slice (EVM.slice p.cpu.memory 0 ((pl.message ρ).memorySize p.cpu.memory))
                (pl.message ρ).inOffset (pl.message ρ).inSize = [] := by
              change EVM.slice _ _ pl.n = []
              rw [← W.count_den wf path pl.size,num_den (ρ := ρ) zero]; rfl
            unfold Talk.asks; dsimp only; rw [form]; dsimp only
            rw [data]
            exact ⟨_,_,rfl⟩
          · have same : P.outside helps = o.outside := Option.some.inj out
            rw [← same] at mem; exact mem
      · change Alone me (ρ.world s.outer) p.journal (s.logs.reverse.map _)
        refine ⟨links.code,links.balance,links.nonce,links.time.trans h.time.symm,fun a ne => ?_,links.logs⟩
        exact links.others a (by rw [sc.owner]; exact ne)
      · intro b u ans
        have ownd : ρ.frame.codeAt = ρ.frame.owner := sc.body.trans sc.owner.symm
        obtain ⟨ag,wf',path',at'⟩ := pl.returns h.at_ wf path pos stack ok.1 ownd rfl
          (by rw [sc.owner]; exact ans.calm) u (ans.stays _) ans.peer (ans.sized _) ans.size (h.rich ans.ether)
        rw [← after] at path' at'
        have outer : t.outer = s.vars := by rw [after]; rfl
        have world : (pl.answer ρ (finishCall (ticket p (pl.message ρ)) b) b.exit.success u).world s.vars =
          (finishCall (ticket p (pl.message ρ)) b).journal := ite_eq_left rfl
        have ⟨loops,same⟩ := loops_ (u := s.pay cost t) ag (by change s.vars ≤ t.vars; omega)
        refine ⟨_,ag,ite_eq_left rfl,⟨⟨n,_,run,sub⟩,wf',path',?_,at'.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,?_,?_,?_,?_,?_,
          outer.trans (congrArg newest sent).symm,?_,?_,?_,?_,?_,?_,
          h.bound,loops,?_,h.pays.agree ag,h.excused.agree ag (fun i m => (h.excused i m).1) (by change t.aids = _; rw [after]; rfl)
            (by change s.vars ≤ t.vars; omega) (Nat.le_add_right _ _)⟩,ite_eq_left rfl,ite_eq_left rfl,?_,world⟩
        · change 0 < t.vars; omega
        · rw [ag.frame,same]
          change _ ≤ (p.env.gas - overhead p (pl.message ρ)) - forwarded (p.env.gas - overhead p (pl.message ρ))
            (pl.message ρ).requested + b.gasLeft + (s.cost+cost) + _
          have := ans.gas
          omega
        · rw [ag.frame]
          change (p.env.gas - overhead p (pl.message ρ)) - forwarded (p.env.gas - overhead p (pl.message ρ))
            (pl.message ρ).requested + b.gasLeft ≤ _
          have := ans.gas
          omega
        · change s.cost+cost ≤ max s.need (s.cost+cost); omega
        · intro i e
          change t.fuel = _ at e
          rw [after] at e; cases e
        · change t.outer < t.vars; omega
        · have w := ok.1
          have twrites : t.twrites = s.twrites := by rw [after]; rfl
          have brief := (ag.at_ ok.1 h.at_).links.tstore
          have kept := ag.kept ok.1 h.kept
          by_cases none_ : o.outside.open_ o.static s = []
          · refine kept.grow ?_ ⟨[],twrites⟩
            change t.epoch = _
            rw [after]; unfold Placed.after; rw [none_]; rfl
          · have epoch : t.epoch = s.vars := by
              rw [after]; unfold Placed.after
              have : (o.outside.open_ o.static s).isEmpty = false := by simpa using none_
              simp only [this]; rfl
            refine .inr ?_
            · change t.twrites.over _ (Val.tstore _ t.epoch) = t.twrites.over _ _
              have after_ : (finishCall (ticket p (pl.message ρ)) b).journal.ledger.state.transient me =
                  p.journal.ledger.state.transient me := ans.calm.brief
              have own' : (pl.answer ρ (finishCall (ticket p (pl.message ρ)) b) b.exit.success u).frame.owner = me :=
                sc.owner
              rw [own'] at brief
              have now : Val.tstore (pl.answer ρ (finishCall (ticket p (pl.message ρ)) b) b.exit.success u) s.vars = s.twrites.over
                  (pl.answer ρ (finishCall (ticket p (pl.message ρ)) b) b.exit.success u) (Val.tstore
                  (pl.answer ρ (finishCall (ticket p (pl.message ρ)) b) b.exit.success u) 0) := by
                refine Eq.trans ?_ kept.eq
                rw [← brief,← after_,← world]
                unfold Val.tstore
                rw [own']
              rw [epoch,twrites,now]
              exact over_twice _ _
        · change Sized (Val.world _ t.outer)
          rw [outer,world]; exact ans.sized
        · change CodeStays _ (Val.world _ t.outer)
          rw [outer,world,ag.base]; exact fun a c => ans.stays a (h.stays_here a c)
        · change Sound.supply (Val.world _ t.outer).ledger.balance < _
          rw [outer,world]; exact Nat.lt_of_le_of_lt ans.ether h.ether_here
        · change (Val.world _ t.outer).ledger.state.timestamp = _
          rw [outer,world,ag.base,ans.calm.time]; exact links.time
        · have sent : t.sent = pl.sent :: s.sent := congrArg Sym.sent after
          change Val.balance _ t.outer = Val.balance _ t.purse
          cases static : o.static with
          | false =>
            have mine : t.purse = s.vars := by
              unfold Sym.purse; rw [sent,List.find?_cons,show pl.sent.static = false from static]; rfl
            rw [mine,outer]
          | true =>
            have older : t.purse = s.purse := by
              unfold Sym.purse; rw [sent,List.find?_cons,show pl.sent.static = true from static]; rfl
            have quiet := ans.still (by change (if o.static then World.Kind.staticCall else _) = _; rw [static]; rfl)
            rw [older,outer]
            unfold Val.balance
            rw [world,ag.world _ (Sym.purse_lt pos h.sents),ag.frame,sc.owner,quiet,links.balance,← sc.owner]
            exact h.purse
        · have all := ok.2
          simp only [Sym.within,Bool.and_eq_true] at all
          exact List.all_eq_true.mp all.2
        · exact (ite_eq_right (by change s.vars + 1 ≠ s.vars; omega)).trans (ite_eq_left rfl)
    · -- a creation
      rename_i cost t
      split at run <;> try contradiction
      next ok =>
      obtain ⟨o,b,v,off,len,r,byte,out,op,stack,ran⟩ := symStep_make act
      rw [known] at out
      cases out
      obtain ⟨k,price,after⟩ := symMake_crafted ran
      have here : (image p)[p.cpu.pc]? = some b := by rw [h.at_.pc]; exact img.at_ byte
      have creates : Creates p := by
        unfold Creates; rw [here]; exact UInt8.toNat_inj.mp op
      have stk : p.cpu.stack = v.den ρ :: k.off :: k.size :: r.map (W.den ρ) := by
        rw [h.at_.stack,stack,List.map_cons,List.map_cons,List.map_cons,num_den (ρ := ρ) k.offset,num_den (ρ := ρ) k.length]
      have go : LocalCreate.step p = LocalCreate.create p (v.den ρ) k.off k.size (r.map (W.den ρ)) := by
        unfold Creates at creates
        rw [LocalCreate.step,ite_eq_left creates,stk]
      have ownd : ρ.frame.codeAt = ρ.frame.owner := sc.body.trans sc.owner.symm
      have solid : p.journal.ledger.code p.env.owner ≠ [] := by
        intro none_
        have same : image p = p.journal.ledger.code p.env.owner := by
          unfold Execution.image; rw [h.at_.env]; exact congrArg _ ownd
        rw [same,none_] at here; cases here
      have code := k.initcode img h.at_ v
      have child : (k.name,k.init) ∈ P.children := lookup_mem k.known
      have fee : LocalCreate.cost p.cpu.memory k.off k.size = cost := by
        rw [price]
        change 32000 + EVM.expand p.cpu.memory k.off k.size + _ = 32000 + grow s k.off k.size + _
        rw [h.at_.grow k.flat]
      have cap : max s.need (s.cost+cost) ≤ K + slack ρ hs := by
        obtain ⟨σ,ag,wf',path',le⟩ := make_some act ok.1 wf path pos
        have ⟨loops,same⟩ := loops_ (u := s.pay cost t) ag le
        exact same ▸ reach run sub wf' path' (Nat.lt_of_lt_of_le pos le) h.bound loops (h.pays.agree ag)
      rcases create_crafts (kids _ child) code (readOnly_of h.at_ path k.writes) k.small
        (Nat.lt_of_le_of_lt most wf.gas) (W.den_lt wf v) solid with ⟨low,stop⟩ | ⟨rich,q,w,next_,done⟩
      · exact .short (go.trans stop) (by omega)
      rw [fee] at rich done
      have spent := (Sound.create_spares (me := p.env.owner) next_).ether
      obtain ⟨ag,wf',path',at'⟩ := k.returns h.at_ wf path pos stack ok.1 ownd done (h.rich (Nat.le_of_eq spent))
      have before := ok.1
      have within := ok.2
      subst after
      simp only [Sym.within,Bool.and_eq_true] at before within
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,st⟩,mem⟩,_⟩,_⟩,_⟩,logs⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := before
      rw [stack] at st
      have links := h.at_.links
      have word : (Crafted.answer ρ s q w).var s.vars = w := ite_eq_left rfl
      have said : (Crafted.answer ρ s q w).reply s.vars = q.returnData := ite_eq_left rfl
      have world : (Crafted.answer ρ s q w).world s.vars = q.journal := ite_eq_left rfl
      have top := go.trans next_
      have budget : (Talk.mk p (.created q)).budget = p.env.gas - cost := by
        unfold Talk.budget; dsimp only; rw [stk]; dsimp only; rw [fee]
      have given_ : (Talk.mk p (.created q)).given = p.env.gas - cost - (p.env.gas - cost)/64 := by
        unfold Talk.given; dsimp only; rw [budget]
      have used : (Talk.mk p (.created q)).used = p.env.gas - cost - q.env.gas := by
        unfold Talk.used; dsimp only; rw [budget]
      have left_ := done.gas
      have ⟨loops,same⟩ := loops_ (u := s.pay cost (k.after v r)) ag (Nat.le_add_right _ 2)
      have foreign (e : Event) : P.library ⟨p,e⟩ = none := by
        refine Package.library_none (aided.others (List.find?_eq_none.mpr fun x m e => ?_))
        have e : x.pc = p.cpu.pc := by simpa using e
        have there := aided.place x m
        have code : P.Image (image p) := by
          unfold Execution.image
          have own : p.env.codeAt = ρ.frame.codeAt := by rw [h.at_.env]
          rw [own,h.at_.links.body,sc.body]
          exact sc.at_.code
        have there := (P.text_for code).at_ there
        rw [e,here] at there
        cases there
        contradiction
      refine .make (t := s.pay cost (k.after v r)) (x := k.sent v) (hot := false) (hs := hs) foreign top creates rfl rfl
        (List.all_eq_true.mp within.2 _ List.mem_cons_self) rfl rfl rfl rfl ⟨k.init,k.known,?_⟩ ⟨?_,?_,?_⟩ ?_ ?_ ag ?_
        ⟨_,by rw [done.cpu]; exact congrArg (· :: _) word.symm,said⟩ world
      · unfold Talk.makes; dsimp only; rw [stk]; dsimp only; rw [code]; rfl
      · exact ag.den (List.all_eq_true.mp st _ List.mem_cons_self)
      · change ((s.mem.slice _ _).drop _).den _ = ((s.mem.slice _ _).drop _).den ρ
        rw [Mem.drop_den,Mem.drop_den,Mem.slice_den,Mem.slice_den,ag.mem mem]
      · exact List.map_congr_left fun l m => ag.log (List.all_eq_true.mp logs l (List.mem_reverse.mp m))
      · rw [given_]; omega
      · change Alone me (ρ.world s.outer) p.journal (s.logs.reverse.map _)
        refine ⟨links.code,links.balance,links.nonce,links.time.trans h.time.symm,fun a ne => ?_,links.logs⟩
        exact links.others a (by rw [sc.owner]; exact ne)
      · refine ⟨⟨n,_,run,sub⟩,wf',path',Nat.lt_of_lt_of_le pos (Nat.le_add_right _ 2),
          at'.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,?_,?_,?_,nofun,?_,rfl,
          (ag.kept ok.1 h.kept).grow rfl ⟨[],rfl⟩,?_,?_,?_,?_,?_,h.bound,loops,?_,h.pays.agree ag,
          h.excused.agree ag (fun i m => (h.excused i m).1) rfl (Nat.le_add_right _ 2) (Nat.le_add_right _ _)⟩
        · rw [ag.frame,same,used]
          change ρ.frame.gas + _ ≤ q.env.gas + (s.cost+cost) + _
          omega
        · rw [ag.frame]; omega
        · change s.cost+cost ≤ max s.need (s.cost+cost); omega
        · change s.vars < s.vars+2; omega
        · change Sized ((Crafted.answer ρ s q w).world s.vars)
          rw [world]; exact Open.top_sized top h.sized_here
        · change CodeStays _ ((Crafted.answer ρ s q w).world s.vars)
          rw [world,ag.base]
          exact fun a c => by rw [Open.top_code top (h.stays_here a c)]; exact h.stays_here a c
        · change Sound.supply ((Crafted.answer ρ s q w).world s.vars).ledger.balance < _
          rw [world,spent]; exact h.ether_here
        · change ((Crafted.answer ρ s q w).world s.vars).ledger.state.timestamp = _
          rw [world,ag.base,done.calm.time]; exact links.time
        · rfl
        · exact List.all_eq_true.mp within.2
    · -- a call of a library
      rename_i cost guard law args t
      split at run <;> try contradiction
      next ok =>
      obtain ⟨ls',run,sub',begs⟩ := walk_begs run
      exact h.help sc known aided img act ok.1 (List.all_eq_true.mp ok.2.2) ok.2.1 past run (fun l m => sub l (sub' l m)) (sub _ begs)
    · -- a copy by the machine
      rename_i cost t
      split at run <;> try contradiction
      next ok =>
      exact h.echo sc known aided img act ok.1 ok.2.2 run sub
    · -- an ordinary instruction
      rename_i cost guard t
      split at run <;> try contradiction
      next wide =>
      obtain ⟨paid,floor,cpu,k,go,pos',le,leg,at'⟩ := sound
      obtain ⟨σ,ag,wf',path',pos'',mono,cost_,need_,same,kept⟩ :=
        tidy_step (s := s.charge cost guard t) wf path pos
      have more := (symStep_go act).1
      have kept := kept (h.kept.grow (t := s.charge cost guard t) more.epoch more.brief)
      have keeps := tidy_same (c := c) (s := s.charge cost guard t)
      have ⟨first,fuel⟩ := symStep_go act
      have first : Same s ((s.charge cost guard t).tidy c) :=
        Same.trans (t := s.charge cost guard t) ⟨first.sent,first.outer,first.epoch,first.brief,first.aids⟩ keeps.1
      have aids := first.aids
      have fuel : ((s.charge cost guard t).tidy c).fuel = s.fuel := keeps.2.trans fuel
      generalize ((s.charge cost guard t).tidy c) = u at run path' pos'' mono cost_ need_ same first fuel aids kept
      have cost_ : u.cost = s.cost+cost := cost_
      have need_ : u.need = max s.need (s.cost+max cost guard) := need_
      have ⟨loops,equal⟩ := loops_ (u := u) ag mono
      have cap := equal ▸ reach run sub wf' path' pos'' h.bound loops (h.pays.agree ag)
      by_cases low : p.env.gas < paid ∨ p.env.gas < floor
      · rw [advance,ite_eq_left (by omega)] at go
        exact .short (fails go) (by omega)
      · have width : cpu.stack.length ≤ 1024 := by
          have e := congrArg List.length at'.stack
          rw [List.length_map] at e
          exact e ▸ wide.1
        rw [advance,ite_eq_right (by omega)] at go
        have go : step p = .next (next p paid cpu k) := go
        have at' : At ρ (s.charge cost guard t) (next p paid cpu k) :=
          at'.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        obtain ⟨b,byte⟩ := symStep_byte (by rw [act]; nofun)
        have mono : s.vars ≤ u.vars := mono
        have ag : Agree s.vars ρ σ := ag
        refine .go go (no_call img h.at_ byte ?_) ag (hot := false) (hs := hs) first ?_
        · refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩ <;>
            rcases symStep_remote byte (by simp [e]) with ⟨_,x⟩ | ⟨_,d,x⟩ <;> rw [act] at x <;> first | contradiction | (subst x; exact d)
        · refine ⟨⟨n,_,run,sub⟩,wf',path',pos'',same _ at',?_,?_,?_,?_,?_,by rw [first.outer,first.sent]; exact h.tied,?_,?_,?_,?_,?_,?_,h.bound,loops,
            fun x m => Sent.within_more (h.sents x (first.sent ▸ m)) mono,h.pays.agree ag,
            h.excused.agree ag (fun i m => (h.excused i m).1) aids mono (Nat.le_refl _)⟩
          · rw [ag.frame,cost_,equal]
            change ρ.frame.gas + _ ≤ p.env.gas-paid + (s.cost+cost) + U
            omega
          · rw [ag.frame]
            change p.env.gas-paid ≤ ρ.frame.gas
            omega
          · omega
          · intro i e
            rw [fuel] at e
            have ⟨lt,le⟩ := h.fuel i e
            refine ⟨Nat.lt_of_lt_of_le lt mono,?_⟩
            rw [ag.var i lt]
            change p.env.gas-paid ≤ _
            omega
          · rw [first.outer]; exact Nat.lt_of_lt_of_le h.outer mono
          · exact kept
          · rw [first.outer,ag.world _ h.outer]; exact h.sized
          · rw [first.outer,ag.world _ h.outer,ag.base]; exact h.stays
          · rw [first.outer,ag.world _ h.outer]; exact h.ether
          · rw [first.outer,ag.world _ h.outer,ag.base]; exact h.time
          · exact ag.purse h.outer h.sents h.purse first.outer first.sent

omit H in
theorem hash_byte {b : EVM.Bytes} (h : Storage.question p = some b) :
    ((image p)[p.cpu.pc]?.getD 0).toNat = 0x20 := by
  unfold Storage.question at h
  split at h
  · assumption
  · contradiction

/-- A hash that the frame cannot pay for need not be known. -/
theorem Stage.hashes (img : c.For (image p)) {b : EVM.Bytes} (q : Storage.question p = some b)
    (h : Stage c K U all ρ s p hot hs) (none_ : (if hot then none else c.headAt s) = none) :
    (step p = .halt .exception 0 ∧ ρ.frame.gas < K + U) ∨ ∃ r, step p = .next r := by
  obtain ⟨n,ls,run,sub⟩ := h.run
  have tag := hash_byte q
  cases n with
  | zero => contradiction
  | succ n =>
    have wf := h.wf
    have path := h.path
    have pos := h.pos
    have gas := h.gas
    rw [walk,none_] at run
    dsimp only at run
    obtain ⟨b,byte⟩ := symStep_byte (c := c) (s := s) (by intro w e; rw [e] at run; contradiction)
    have here : (image p)[p.cpu.pc]? = some b := by rw [h.at_.pc]; exact img.at_ byte
    rw [here] at tag
    rcases symStep_sha3 byte tag with ⟨_,e⟩ | ⟨off,k,r,w,d,sp,g,args,t,st,hk,seen,e,top⟩ <;> rw [e] at run
    · contradiction
    dsimp only at run
    split at run <;> try contradiction
    next wide =>
    have stk : p.cpu.stack = off.den ρ :: k.den ρ :: r.map (W.den ρ) := by rw [h.at_.stack,st]; rfl
    have act := step_sha3 (by unfold opcode; rw [here]; exact tag) stk
    have price := (Sym.view_den wf path (s := s) h.at_.mem seen).2.2
    rw [W.count_den wf path hk,advance] at act
    split at act
    · next low =>
      refine .inl ⟨act,?_⟩
      obtain ⟨σ,ag,wf',path',pos',mono,_,need_,_⟩ :=
        tidy_step (s := s.charge (30+6*words w+g) 0 t) wf path pos
      have ⟨loops,equal⟩ := h.loops.agree ag
      have cap := equal ▸ reach run sub wf' path' pos' h.bound (loops.more mono) (h.pays.agree ag)
      have need_ : ((s.charge (30+6*words w+g) 0 t).tidy c).need = max s.need (s.cost+max _ 0) := need_
      have wide := wide.1
      rw [top,List.length_cons] at wide
      simp only [List.length_cons,List.length_map] at low
      omega
    · exact .inr ⟨_,act⟩

/-! ### The whole path -/

/-- A talk and the entry that the executor made for it, after the calls `pre`. -/
structure Told (P : Package) (asked : List EVM.Bytes) (me : Address) (φ : Phase) (flow : Spec.Flow) (σ : Val)
    (pre : List Sent) (x : Sent) (v : Talk) : Prop where
  asks : match x.made with
    | none => v.asks = some (x.asks σ)
    | some name => ∃ init, P.children.lookup name = some init ∧
      v.makes = some (x.value.den σ,init ++ x.data.den σ)
  /-- The flag, the returned data and the code of the target, or the new address. -/
  answer : match x.made with
    | none => (v.result = .refused ∧ σ.var x.id = 0 ∧ σ.reply x.id = []) ∨ ∃ t b, (v.result = .called t b ∨ v.result = .answered t b) ∧
      σ.var x.id = (if b.exit.success then 1 else 0) ∧ σ.reply x.id = World.Calls.data b.exit ∧
      σ.var (x.id+1) = ((resume t b).journal.ledger.code t.child.codeAt).length
    | some _ => ∃ q rest, v.result = .created q ∧ q.cpu.stack = σ.var x.id :: rest ∧ σ.reply x.id = q.returnData
  shut : x.during = [] → ∀ t b, v.result = .called t b → P.At asked (prior me t.entry t.child) (.busy none) ∨
    (t.child.readOnly = true ∧ P.At asked (prior me t.entry t.child) φ)
  /-- Others see the tables `u` and leave those that the valuation gives. -/
  window : x.during ≠ [] → P.Names x.during ∧ ∃ q u k, Follows flow (pre.map (·.heard σ)) (.call q (some ⟨u,x.during⟩) k) ∧
    (∀ t b, v.result = .called t b → P.At asked (prior me t.entry t.child) (P.waiting ⟨u,x.during⟩)) ∧
    P.Moves me (blockTime σ.base) (P.doors x.during) u (σ.state x.id) ∧ ((∀ t b, v.result ≠ .called t b) → σ.state x.id = u) ∧
    P.At asked (account me v.after) (P.waiting ⟨σ.state x.id,x.during⟩)
  /-- The executor makes only calls that pass on all gas. -/
  full : x.made = none → v.Names x.gas

inductive Tells (P : Package) (asked : List EVM.Bytes) (me : Address) (φ : Phase) (flow : Spec.Flow) (σ : Val) :
    List Sent → List Sent → List Talk → Prop
  | nil {pre : List Sent} : Tells P asked me φ flow σ pre [] []
  | cons {pre : List Sent} {x : Sent} {v : Talk} {xs : List Sent} {vs : List Talk}
      (head : Told P asked me φ flow σ pre x v) (tail : Tells P asked me φ flow σ (pre ++ [x]) xs vs) :
      Tells P asked me φ flow σ pre (x :: xs) (v :: vs)
  /-- The specification does not know the calls by which the code copies its memory. -/
  | skip {pre : List Sent} {v : Talk} {xs : List Sent} {vs : List Talk} (idle : v.Idle)
      (tail : Tells P asked me φ flow σ pre xs vs) : Tells P asked me φ flow σ pre xs (v :: vs)

theorem Agree.told {n : Nat} (a : Agree n ρ σ) {pre : List Sent} {x : Sent} {v : Talk}
    (before : ∀ y ∈ pre, y.within n = true) (ok : x.within n = true)
    (h : Told P asked me φ flow ρ pre x v) : Told P asked me φ flow σ pre x v := by
  simp only [Sent.within,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨lt,target⟩,value⟩,data⟩,_⟩ := ok
  refine ⟨?_,?_,h.shut,?_,h.full⟩
  · unfold Sent.asks; rw [a.den target,a.den value,a.mem data]; exact h.asks
  · rw [a.var _ (Nat.lt_of_succ_lt lt),a.var _ lt,a.reply _ (Nat.lt_of_succ_lt lt)]; exact h.answer
  · rw [a.heard_all before,a.base,a.state _ (Nat.lt_of_succ_lt lt)]; exact h.window

theorem Agree.logged {n : Nat} (a : Agree n ρ σ) {x : Sent} (ok : x.within n = true) :
    x.logs.reverse.map (SLog.den σ) = x.logs.reverse.map (SLog.den ρ) := by
  simp only [Sent.within,Bool.and_eq_true] at ok
  refine List.map_congr_left fun l m => a.log (List.all_eq_true.mp ok.2 l (List.mem_reverse.mp m))

theorem Agree.tells {n : Nat} (a : Agree n ρ σ) {pre xs : List Sent} {vs : List Talk}
    (before : ∀ y ∈ pre, y.within n = true) (ok : ∀ x ∈ xs, x.within n = true)
    (h : Tells P asked me φ flow ρ pre xs vs) : Tells P asked me φ flow σ pre xs vs := by
  induction h with
  | nil => exact .nil
  | skip idle _ ih => exact .skip idle (ih before ok)
  | cons head _ ih =>
    refine .cons (a.told before (ok _ List.mem_cons_self) head) (ih (fun y m => ?_) fun x m => ok x (List.mem_cons_of_mem _ m))
    rcases List.mem_append.mp m with m | m
    · exact before y m
    · rw [List.mem_singleton.mp m]; exact ok _ List.mem_cons_self

/-- One more call that the specification knows. -/
theorem Past.next {x : Sent} (ag : Agree s.vars ρ σ) (sents : ∀ y ∈ s.sent, y.within s.vars = true)
    (past : Past P ρ flow s.sent) (same : σ.asked = asked) (bare : σ.left = fun _ => 0) (owner : σ.frame.owner = me)
    (window : x.during ≠ [] → ∃ q u k, Follows flow (s.sent.reverse.map (·.heard ρ)) (.call q (some ⟨u,x.during⟩) k) ∧
      Carries (x.asks σ) x.gas q ∧ P.spec.Stills x.during u (σ.state x.id))
    (made : x.during ≠ [] → x.made = none)
    (back : x.during ≠ [] → P.At asked (account me (σ.world x.id)) (P.waiting ⟨σ.state x.id,x.during⟩))
    (same_ : x.during ≠ [] → (σ.world x.id).ledger.code me = σ.buf .code)
    (spent : P.spec.owes ≠ none → x.during = [] → σ.balance (newest s.sent) ≤ σ.balance x.id + x.value.den σ) :
    Past P σ flow (x :: s.sent) := by
  refine ⟨ag.past sents past,fun some_ => ?_,fun owes => ?_⟩
  rotate_right
  · split
    · next none_ => exact spent owes none_
    · next some_ =>
      have := (back some_).covered _ (P.waiting_state _)
      rw [← owner] at this; exact this
  obtain ⟨stands,valid,keyed⟩ := (back some_).waits
  obtain ⟨q,u,k,follows,sends,still⟩ := window some_
  have before := ag.heard_all fun y m => sents y (List.mem_reverse.mp m)
  have one : Follows (.call q (some ⟨u,x.during⟩) k) [x.heard σ] (k (σ.state x.id) ((x.heard σ).reply q)) :=
    .window (x := x.heard σ) some_ rfl (Carries.meets (made some_) sends) (.nil _)
  refine ⟨?_,⟨⟨valid,keyed⟩,by rw [← same_ some_]; exact (back some_).waits_fixed⟩,⟨k (σ.state x.id) ((x.heard σ).reply q),?_⟩,?_⟩
  · rw [same,bare]; unfold Val.store; rw [owner]; exact stands
  · rw [List.reverse_cons,List.map_append,before]
    exact follows.append one
  · rw [List.reverse_cons,List.map_append,before]
    exact .append follows (past.stays follows) ⟨fun _ e => by cases e; exact still,.nil _⟩

theorem Agree.logged_all {n : Nat} (a : Agree n ρ σ) {xs : List Sent} (ok : ∀ x ∈ xs, x.within n = true) :
    Exec.logged σ xs = Exec.logged ρ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have := ih fun x m => ok x (List.mem_cons_of_mem _ m)
    unfold Exec.logged at this ⊢
    rw [List.flatMap_cons,List.flatMap_cons,this,a.logged (ok x List.mem_cons_self)]

omit H in
theorem Alone.after {j k l : State} {a b : List EVM.Storage.Log} (x : Alone me j k a) (y : Alone me k l b) :
    Alone me j l (a ++ b) :=
  ⟨y.code.trans x.code,y.balance.trans x.balance,y.nonce.trans x.nonce,y.time.trans x.time,
    fun c ne => ⟨(y.others c ne).1.trans (x.others c ne).1,(y.others c ne).2.trans (x.others c ne).2⟩,
    by rw [y.logs,x.logs,List.append_assoc]⟩

/-- An answer of a library on the way from `s` to `t` was empty only if nobody was there. -/
def Unmet (P : Package) (vs : List Talk) (σ : Val) (s t : Sym) : Prop :=
  ∀ i ∈ t.aids, i ∈ s.aids ∨ (σ.var i ≠ 0 → σ.reply i = [] → ∃ v ∈ vs, P.Deserted v)

/-- The gas ran out in a call that the machine itself answers. `vs` are the calls so far, without those of libraries. -/
def Fails (K U : Nat) (ρ : Val) (vs : List Talk) (r : Process) : Prop :=
  LocalCreate.step r = .halt .exception 0 ∧ ρ.frame.gas < K + (U + (vs.map Talk.used).sum)

/-- After these calls the accounts have the code of the last world of the path. -/
def Coded (ρ : Val) (s : Sym) (vs : List Talk) (σ : Val) (t : Sym) : Prop :=
  ∀ i : State, i.ledger.code = (ρ.world s.outer).ledger.code → (Talk.last i vs).ledger.code = (σ.world t.outer).ledger.code

/-- Where the executor is after a part of a path. -/
structure Arrives (P : Package) (asked : List EVM.Bytes) (me : Address) (φ : Phase) (flow : Spec.Flow) (c : Code)
    (K U : Nat) (all : List Leaf) (ρ : Val) (s : Sym) (vs : List Talk) (r : Process) : Prop where
  now : Fails K U ρ (P.foreign vs) r ∨ ∃ m σ t hot hs new, Agree m ρ σ ∧ s.told m ∧
    Stage c K (U + ((P.foreign vs).map Talk.used).sum) all σ t r hot hs ∧ t.sent = new.reverse ++ s.sent ∧
    Tells P asked me φ flow σ s.sent.reverse new (P.foreign vs) ∧ Past P σ flow t.sent ∧ Unmet P vs σ s t ∧
    (∀ own k, Alone me (σ.world t.outer) k own → Threads me (ρ.world s.outer) (P.foreign vs) (logged σ new ++ own) k) ∧
    Coded ρ s vs σ t
  fed : Fed (ρ.frame.gas - U) K P.spec.caps (P.foreign vs)

omit H in
theorem Sym.told.both {m n : Nat} (a : s.told m) (b : s.told n) : s.told (min m n) := by
  rcases Nat.le_total m n with h | h
  · rwa [Nat.min_eq_left h]
  · rwa [Nat.min_eq_right h]

omit H in
theorem Same.told {m : Nat} (same : Same s t) (h : t.told m) : s.told m :=
  ⟨same.outer ▸ h.1,fun x mem => h.2.1 x (same.sent ▸ mem),fun i mem => h.2.2 i (same.aids ▸ mem)⟩

/-- A step without a talk in front of a path. -/
theorem Arrives.first {m : Nat} {vs : List Talk} {r : Process} (ag : Agree m ρ σ) (told : s.told m) (same : Same s t)
    (h : Arrives P asked me φ flow c K U all σ t vs r) : Arrives P asked me φ flow c K U all ρ s vs r := by
  obtain ⟨⟨dead,low⟩ | ⟨n,τ,u,hot,hs,new,ag',told',stage,sent,tells,past,unmet,threads,coded⟩,fed⟩ := h
  · exact ⟨.inl ⟨dead,ag.frame ▸ low⟩,by rw [← ag.frame]; exact fed⟩
  refine ⟨.inr ⟨min m n,τ,u,hot,hs,new,(ag.mono (Nat.min_le_left _ _) (Nat.lt_min.mpr ⟨ag.pos,ag'.pos⟩)).trans ag' (Nat.min_le_right _ _),
    told.both (same.told told'),stage,by rw [sent,same.sent],same.sent ▸ tells,past,fun i m => same.aids ▸ unmet i m,?_⟩,
    by rw [← ag.frame]; exact fed⟩
  unfold Coded
  rw [← ag.world _ told.1,← same.outer]
  exact ⟨threads,coded⟩

omit H in
theorem Threads.same {j k l : State} {vs : List Talk} {own : List EVM.Storage.Log} (e : k.ledger = j.ledger)
    (h : Threads me j vs own l) : Threads me k vs own l := by
  have move {i : State} {o : List EVM.Storage.Log} (a : Alone me j i o) : Alone me k i o :=
    ⟨by rw [e]; exact a.code,by rw [e]; exact a.balance,by rw [e]; exact a.nonce,by rw [e]; exact a.time,
      by rw [e]; exact a.others,by rw [e]; exact a.logs⟩
  induction h with
  | last a => exact .last (move a)
  | skip r _ ih => exact .skip r (ih e move)
  | call a t _ => exact .call (move a) t

/-- One talk in front of a path. -/
theorem Arrives.talk {x : Sent} {v : Talk} {vs : List Talk} {r : Process} (foreign : P.library v = none)
    (told : Told P asked me φ flow σ s.sent.reverse x v) (sent : t.sent = x :: s.sent) (aids : t.aids = s.aids)
    (agree : Agree s.vars ρ σ) (known : s.told s.vars) (outer : t.outer = s.vars)
    (alone : Alone me (ρ.world s.outer) v.parent.journal (x.logs.reverse.map (SLog.den σ)))
    (after : v.after.ledger = (σ.world t.outer).ledger)
    (share : match v.result with
      | .refused | .answered _ _ => True
      | _ => ρ.frame.gas - U - K - (ρ.frame.gas - U - K)/64 ≤ v.given ∨ v.Pays P.spec.caps)
    (h : Arrives P asked me φ flow c K (U + v.used) all σ t vs r) : Arrives P asked me φ flow c K U all ρ s (v :: vs) r := by
  have all := Package.foreign_keep foreign vs
  have fed_ (fed : Fed (σ.frame.gas - (U + v.used)) K P.spec.caps (P.foreign vs)) :
      Fed (ρ.frame.gas - U) K P.spec.caps (P.foreign (v :: vs)) := by
    rw [all]; exact ⟨share,by rw [Nat.sub_sub,← agree.frame]; exact fed⟩
  obtain ⟨⟨dead,low⟩ | ⟨n,τ,u,hot,hs,new,ag,told',stage,sent',tells,past,unmet,threads,coded⟩,fed⟩ := h
  · refine ⟨.inl ⟨dead,?_⟩,fed_ fed⟩
    rw [all,List.map_cons,List.sum_cons,← Nat.add_assoc U,← agree.frame]; exact low
  have scope : x.within n = true := told'.2.1 x (by rw [sent]; exact List.mem_cons_self)
  have more : s.vars ≤ n := Nat.le_of_lt (outer ▸ told'.1)
  refine ⟨.inr ?_,fed_ fed⟩
  rw [all]
  refine ⟨s.vars,τ,u,hot,hs,x :: new,agree.trans ag more,known,?_,?_,
    .cons (ag.told (fun y m => Sent.within_more (known.2.1 y (List.mem_reverse.mp m)) more) scope told)
      (by rw [sent,List.reverse_cons] at tells; exact tells),past,
    fun i m => (unmet i m).imp (fun old => aids ▸ old) (fun gone a b => (gone a b).imp fun _ x => ⟨List.mem_cons_of_mem _ x.1,x.2⟩),?_,
    fun _ _ => coded _ (congrArg Ledger.code after)⟩
  · rw [List.map_cons,List.sum_cons,← Nat.add_assoc]; exact stage
  · rw [sent',sent,List.reverse_cons,List.append_assoc]; rfl
  · intro own k a
    unfold logged
    rw [List.flatMap_cons,ag.logged scope,List.append_assoc]
    exact .call alone (Threads.same after (threads own k a))

/-- A call in front of a path that nobody else has seen and that the specification does not know. -/
theorem Arrives.skipped {v : Talk} {vs : List Talk} {r : Process} (foreign : P.library v = none) (idle : v.Idle)
    (ag : Agree s.vars ρ σ) (told : s.told s.vars) (same : Same s t) (after : v.after.ledger.code = (σ.world t.outer).ledger.code)
    (h : Arrives P asked me φ flow c K (U + v.used) all σ t vs r) : Arrives P asked me φ flow c K U all ρ s (v :: vs) r := by
  have all := Package.foreign_keep foreign vs
  have h := h.first ag told same
  refine ⟨?_,?_⟩ <;> rw [all]
  · rcases h.now with ⟨dead,low⟩ | ⟨n,τ,u,hot,hs,new,ag',told',stage,sent,tells,past,unmet,threads,coded⟩
    · exact .inl ⟨dead,by rw [List.map_cons,List.sum_cons,← Nat.add_assoc U]; exact low⟩
    · refine .inr ⟨n,τ,u,hot,hs,new,ag',told',by rw [List.map_cons,List.sum_cons,← Nat.add_assoc]; exact stage,sent,.skip idle tells,past,
        fun i m => (unmet i m).imp id fun gone a b => (gone a b).imp fun _ x => ⟨List.mem_cons_of_mem _ x.1,x.2⟩,
        fun own k a => .skip idle (threads own k a),
        fun _ _ => coded _ (by rw [after,same.outer,ag.world _ told.1])⟩
  · refine ⟨?_,by rw [Nat.sub_sub]; exact h.fed⟩
    rcases idle with e | ⟨_,_,e⟩ <;> rw [e] <;> trivial

/-- The call of a library in front of a path does not count for the specification. -/
theorem Arrives.helped {v : Talk} {L : LibraryAt} {vs : List Talk} {r : Process} (library : P.library v = some L)
    (ag : Agree s.vars ρ σ) (told : s.told s.vars) (same : Same s {t with aids := s.aids})
    (grow : ∀ i ∈ s.aids, i ∈ t.aids) (after : v.after.ledger.code = (σ.world t.outer).ledger.code)
    (gone : ∀ i ∈ t.aids, i ∈ s.aids ∨ (σ.var i ≠ 0 → σ.reply i = [] → P.Deserted v))
    (h : Arrives P asked me φ flow c K U all σ t vs r) : Arrives P asked me φ flow c K U all ρ s (v :: vs) r := by
  have all := Package.foreign_drop library vs
  obtain ⟨⟨dead,low⟩ | ⟨n,τ,u,hot,hs,new,ag',told',stage,sent,tells,past,unmet,threads,coded⟩,fed⟩ := h
  · exact ⟨.inl ⟨dead,by rw [all,← ag.frame]; exact low⟩,by rw [all,← ag.frame]; exact fed⟩
  have sent_ : t.sent = s.sent := same.sent
  have outer : t.outer = s.outer := same.outer
  refine ⟨?_,?_⟩ <;> rw [all]
  · refine .inr ⟨min s.vars n,τ,u,hot,hs,new,(ag.mono (Nat.min_le_left _ _) (Nat.lt_min.mpr ⟨ag.pos,ag'.pos⟩)).trans ag' (Nat.min_le_right _ _),
      ?_,stage,by rw [sent,sent_],sent_ ▸ tells,past,fun i m => ?_,?_,fun _ _ => coded _ after⟩
    · refine ⟨Nat.lt_min.mpr ⟨told.1,outer ▸ told'.1⟩,fun x m => ?_,?_⟩
      · rcases Nat.le_total s.vars n with h | h
        · rw [Nat.min_eq_left h]; exact told.2.1 x m
        · rw [Nat.min_eq_right h]; exact told'.2.1 x (sent_ ▸ m)
      · exact fun i m => Nat.lt_min.mpr ⟨told.2.2 i m,told'.2.2 i (grow i m)⟩
    · rcases unmet i m with old | new_
      · rcases gone i old with older | gone
        · exact .inl older
        · have lt := told'.2.2 i old
          rw [← ag'.var i lt,← ag'.reply i lt] at gone
          exact .inr fun a b => ⟨v,List.mem_cons_self,gone a b⟩
      · exact .inr fun a b => have ⟨v,m,h⟩ := new_ a b; ⟨v,List.mem_cons_of_mem _ m,h⟩
    · rw [← ag.world _ told.1,← outer]
      exact threads
  · rw [← ag.frame]; exact fed

/-- The code and the scene of a frame. -/
structure Setting (P : Package) (asked : List EVM.Bytes) (me : Address) (φ : Phase) (c : Code) (ρ : Val) : Prop
    extends Scene P asked me φ ρ where
  asks : ρ.asked = asked
  img : ∀ x, P.Image x → c.For x
  world : ∃ helps, c.outside = some (P.outside helps) ∧ P.Aided helps
  kids : ∀ x ∈ P.children, Quiet x.2

theorem Setting.agree {n : Nat} (h : Setting P asked me φ c ρ) (a : Agree n ρ σ) : Setting P asked me φ c σ :=
  ⟨h.toScene.agree a,a.asked.trans h.asks,h.img,h.world,h.kids⟩

theorem Setting.image (h : Setting P asked me φ c ρ) (at_ : At ρ s p) : c.For (Execution.image p) := by
  refine h.img _ ?_
  have body := at_.links.body
  unfold Execution.image
  have own : p.env.codeAt = ρ.frame.codeAt := by rw [at_.env]
  rw [own,body,h.body]
  exact h.at_.code

omit H in
theorem not_create (h : Storage.question p ≠ none) : ¬ Creates p := by
  intro c
  cases q : Storage.question p with
  | none => exact h q
  | some b =>
    have := hash_byte q
    unfold Creates at c
    rw [c] at this
    contradiction

theorem asked_here (h : ∀ b ∈ (Storage.moveCreate p).asked H, b ∈ asked) :
    ∀ b, Storage.question p = some b → b ∈ asked := by
  intro b q
  have no : ¬ Creates p := not_create (by rw [q]; nofun)
  refine h b ?_
  unfold Storage.moveCreate
  rw [ite_eq_right (show ¬ (Execution.image p)[p.cpu.pc]?.getD 0 = 0xf0 from no),Storage.move_asked,q]
  exact List.mem_singleton.mpr rfl

theorem question_enter {T : Call} (h : step p = .enter T) : Storage.question p = none := by
  cases q : Storage.question p with
  | none => rfl
  | some b =>
    unfold Storage.question at q
    split at q
    · next tag st =>
      rw [step_sha3 tag st,advance] at h
      split at h <;> contradiction
    · contradiction

omit H in
theorem Answer.observed {ms : List String} {T : Call} {b : Outcome} (h : Answer me ms p T b) (o : List Observation) :
    Answer me ms p T {b with observed := o} := ⟨h.gas,h.size,h.calm,h.peer,h.warm,h.sized,h.stays,h.ether,h.still⟩

/-- A creation costs its creator what it pays. -/
theorem make_pays {value : Nat} {c : EVM.Bytes} (creates : Creates p) (go : LocalCreate.step p = .next q)
    (makes : (Talk.mk p (.created q)).makes = some (value,c)) :
    p.journal.ledger.balance p.env.owner ≤ q.journal.ledger.balance p.env.owner + value := by
  unfold LocalCreate.step at go
  have op : (Execution.image p)[p.cpu.pc]?.getD 0 = 0xf0 := creates
  rw [ite_eq_left op] at go
  split at go
  · next value' off size rest stack =>
    unfold Talk.makes at makes
    rw [stack] at makes
    cases makes
    exact Sound.create_pays go
  · contradiction

/-- The executor follows every path of the frame. -/
theorem follow {vs : List Talk} {r : Process} (path : Open.Path asked p vs r) (h : Stage c K U all ρ s p hot hs)
    (at_ : Setting P asked me φ c ρ) (shown : Shown P flow all ρ) (past : Past P ρ flow s.sent)
    (fair : Fairly me (P.rules asked me) vs) (served : P.Served vs) : Arrives P asked me φ flow c K U all ρ s vs r := by
  induction path generalizing ρ s U hot hs with
  | here p => exact ⟨.inr ⟨_,ρ,s,hot,hs,[],.refl h.pos ρ,h.told,h,rfl,.nil,past,fun _ m => .inl m,fun _ _ a => .last a,fun _ e => e⟩,trivial⟩
  | @next p q r vs act asks rest ih =>
    obtain ⟨m,ρ',s',hot,hs,ag₀,told₀,same₀,none_,h⟩ := h.land
    refine .first ag₀ told₀ same₀ ?_
    have at_ := at_.agree ag₀
    have shown := shown.agree ag₀
    have past : Past P ρ' flow s'.sent := same₀.sent ▸ ag₀.past told₀.2.1 past
    clear ag₀ told₀ same₀
    generalize ρ' = ρ at *
    generalize s' = s at *
    obtain ⟨helps,known,aided⟩ := at_.world
    have turn := h.turn at_.toScene known aided at_.kids (at_.image h.at_) (by rw [at_.asks]; exact asked_here asks) at_.asks
      shown past none_
    cases turn with
    | short e => rw [e] at act; contradiction
    | @make σ t x q' name _ _ foreign e creates sent aids scope id outer made alone makes keep share logs ag stage word world =>
      rw [e] at act
      cases act
      have note : Open.note p q = [⟨p,.created q⟩] := by unfold Open.note; rw [ite_eq_left creates]
      rw [note] at fair served ⊢
      have at' := at_.agree ag
      have past' : Past P σ flow t.sent := by
        rw [sent]
        refine .next ag h.sents past at'.asks at'.bare at'.owner (fun some_ => absurd alone some_) (fun some_ => absurd alone some_)
          (fun some_ => absurd alone some_) (fun some_ => absurd alone some_) fun owes _ => ?_
        rw [keep.1]
        obtain ⟨_,_,makes⟩ := makes
        have own : p.env.owner = me := by rw [h.at_.env]; exact at_.owner
        have pays := make_pays creates e makes
        rw [own] at pays
        rw [h.last_purse ag at_.owner]
        unfold Val.balance
        rw [id,world,at'.owner]; exact pays
      have arr := ih (U := U + (Talk.mk p (.created q)).used) stage at' (shown.agree ag) past'
        (fun v mem => fair v (List.mem_cons_of_mem _ mem)) (Package.Served.right (vs := [_]) served)
      refine .talk (foreign _) ⟨?_,?_,nofun,fun some_ => absurd alone some_,fun e => by rw [made] at e; cases e⟩ sent aids ag h.told outer (by rw [keep.2.2]; exact logs) ?_ (Or.inl share) arr
      · rw [made]; dsimp only; rw [keep.1,keep.2.1]; exact makes
      · obtain ⟨rest,top⟩ := word
        rw [made]; exact ⟨q,rest,rfl,top⟩
      · rw [outer,world]; rfl
    | stop _ _ _ _ _ e _ _ => rw [Sound.step_known (by rw [e]; nofun),e] at act; contradiction
    | @go σ t q' _ _ e plain ag same stage =>
      rw [Sound.step_known (by rw [e]; nofun),e] at act
      cases act
      have note : Open.note p q = [] := by
        unfold Open.note
        rw [ite_eq_right (fun c => by rw [Sound.step_create c] at e; contradiction)]
        split
        · next r e => exact absurd e (plain.1 r)
        · next t b e => exact absurd e (plain.2 t b)
        · rfl
      rw [note] at fair served ⊢
      exact (ih stage (at_.agree ag) (shown.agree ag) (by rw [same.sent]; exact ag.past h.sents past) fair served).first ag h.told same
    | @copy T b foreign e answers out =>
      rw [Sound.step_known (by rw [e]; nofun),e] at act
      cases act
      have note : Open.note p (finishCall T b) = [⟨p,.answered T b⟩] := by
        unfold Open.note
        rw [ite_eq_right (fun c => by rw [Sound.step_create c] at e; contradiction),answers]
      rw [note] at fair served ⊢
      rcases out with ⟨dead,low⟩ | ⟨σ,t,_,_,ag,same,stage⟩
      · cases rest with
        | here =>
          have all := Package.foreign_keep (foreign (.answered T b)) []
          exact ⟨.inl ⟨dead,by rw [List.append_nil,all]; exact low⟩,by rw [List.append_nil,all]; exact ⟨trivial,trivial⟩⟩
        | next act => rw [dead] at act; contradiction
        | call act => rw [dead] at act; contradiction
      · exact Arrives.skipped (foreign _) (.inr ⟨_,_,rfl⟩) ag h.told same stage.at_.links.code
          (ih stage (at_.agree ag) (shown.agree ag) (by rw [same.sent]; exact ag.past h.sents past)
            (fun v mem => fair v (List.mem_cons_of_mem _ mem)) (Package.Served.right (vs := [_]) served))
    | @aid t m _ _ library e same grow plain kind phase after =>
      rcases e with e | ⟨b,eb,e,refused,deep⟩
      · rw [Sound.step_known (by rw [e]; nofun),e] at act; contradiction
      rw [Sound.step_known (by rw [e]; nofun),e] at act
      cases act
      have note : Open.note p (finishCall (ticket p m) b) = [⟨p,.refused⟩] := by
        unfold Open.note
        rw [ite_eq_right (fun c => by rw [Sound.step_create c] at e; contradiction),refused]
      obtain ⟨L,library⟩ := library .refused
      rw [note] at fair served ⊢
      have ans : Answer me [] p (ticket p m) b := by
        subst eb
        exact .failed h.sized_here (Nat.le_refl _) (fun some_ => absurd rfl some_) (Nat.two_pow_pos 64) rfl
      obtain ⟨σ,ag,stage,gone⟩ := after b b.observed ans (.inl ⟨by rw [eb],by rw [eb],deep⟩)
      have sent_ : t.sent = s.sent := same.sent
      refine Arrives.helped library ag h.told same grow
        (h.at_.links.code.trans (by rw [show t.outer = s.outer from same.outer,ag.world _ h.outer])) (fun i m => (gone i m).imp id fun x a b => ?_)
        (ih stage (at_.agree ag) (shown.agree ag) (by rw [sent_]; exact ag.past h.sents past)
          (fun v mem => fair v (List.mem_cons_of_mem _ mem)) (Package.Served.right (vs := [_]) served))
      have no := (x a b).1
      rw [eb] at no; contradiction
    | @call t x m _ _ foreign e sent aids made scope id vars outer plain owner target asks' keep own paid phase share logs after full =>
      obtain ⟨b,e,came⟩ : ∃ b, step p = .next (finishCall (ticket p m) b) ∧
          (b = ⟨(ticket p m).suspended.journal,.refused,(ticket p m).child.gas,[]⟩ ∧ beginCall p = .refused (finishCall (ticket p m) b) ∨
            beginCall p = .answered (ticket p m) b) := by
        rcases e with e | ⟨b,eb,e,refused⟩ | ⟨b,e,answers⟩
        · rw [Sound.step_known (by rw [e]; nofun),e] at act; contradiction
        · exact ⟨b,e,.inl ⟨eb,refused⟩⟩
        · exact ⟨b,e,.inr answers⟩
      have no : ¬ Creates p := fun c => by rw [Sound.step_create c] at e; contradiction
      rw [Sound.step_known (by rw [e]; nofun),e] at act
      cases act
      obtain ⟨event,note,quiet⟩ := Unheard.of (me := me) (ms := x.during) h.sized_here (by
          have deep := at_.deep
          have := Sound.allowance_le ρ.base.depth
          have most := h.most
          have : stipend m ≤ 2300 := by unfold stipend; split <;> omega
          have := forwarded_le (p.env.gas - overhead p m) m.requested
          change forwarded (p.env.gas - overhead p m) m.requested + stipend m < _
          omega) (fun some_ => by
          rcases phase with ⟨none_,_⟩ | ⟨_,_,_,_,_,_,_,here,_⟩
          · exact absurd none_ some_
          · exact here.words) came (by rw [Sound.step_known (by rw [e]; nofun),e]) no
      rw [note] at fair served ⊢
      have names : x.during ≠ [] → P.Names x.during := fun some_ => phase.elim (fun h => absurd h.1 some_) (·.2.1)
      obtain ⟨u,back⟩ : ∃ u, x.during ≠ [] → ∃ q k, Follows flow (s.sent.reverse.map (·.heard ρ))
          (.call q (some ⟨u,x.during⟩) k) ∧ Carries (x.asks ρ) x.gas q ∧
          P.At asked (account me p.journal) (P.waiting ⟨u,x.during⟩) := by
        rcases phase with ⟨none_,_⟩ | ⟨_,_,q,u,k,follows,sends,here,_⟩
        · exact ⟨fun _ _ => 0,fun some_ => absurd none_ some_⟩
        · exact ⟨u,fun _ => ⟨q,k,follows,sends,here⟩⟩
      obtain ⟨σ,ag,state,stage,ok,reply,size,world⟩ := after b u quiet.answer
      have at' := at_.agree ag
      have past' : Past P σ flow t.sent := by
        rw [sent]
        refine .next ag h.sents past at'.asks at'.bare at'.owner (fun some_ => ?_) (fun _ => made) (fun some_ => ?_) (fun _ => ?_) fun _ _ => ?_
        rotate_right
        · rw [h.last_purse ag at_.owner]
          unfold Val.balance
          rw [id,world,at'.owner]
          change _ ≤ (finishCall (ticket p m) b).journal.ledger.balance me + _
          rw [quiet.ledger]; exact Nat.le_add_right _ _
        · obtain ⟨q,k,follows,sends,_⟩ := back some_
          exact ⟨q,u,k,follows,by rw [(keep σ ag stage.wf).1]; exact sends,by rw [state]; exact .refl _ _ _⟩
        · obtain ⟨_,_,_,_,here⟩ := back some_
          rw [state,id,world]
          exact at_same here (by change (finishCall (ticket p m) b).journal.ledger.code me = _; rw [quiet.ledger]; rfl)
            (by change (finishCall (ticket p m) b).journal.ledger.state.current me = _; rw [quiet.ledger]; rfl)
            (by change (finishCall (ticket p m) b).journal.ledger.state.transient me = _; rw [quiet.ledger]; rfl)
            fun _ => by change _ ≤ (finishCall (ticket p m) b).journal.ledger.balance me; rw [quiet.ledger]; exact Nat.le_refl _
        · have := stage.at_.links.body
          rw [at'.body] at this
          change _ = σ.base.ledger.code σ.frame.codeAt
          rw [id,world,at'.body]; exact this
      have arr := ih (U := U + ((ticket p m).child.gas - b.gasLeft)) stage at' (shown.agree ag) past'
        (fun v mem => fair v (List.mem_cons_of_mem _ mem)) (Package.Served.right (vs := [_]) served)
      refine .talk (foreign _) ⟨by rw [made,(keep σ ag stage.wf).1]; exact asks' _,by rw [made]; exact quiet.says ok reply (by rw [size,target]),
        fun _ t b e => (by rcases quiet.idle with x | ⟨_,_,x⟩ <;> rw [show event = _ from x] at e <;> cases e),fun some_ => ?_,fun _ => full _⟩ sent aids ag h.told outer
        (by rw [(keep σ ag stage.wf).2]; exact logs) ?_ ?_ ?_
      · obtain ⟨q,k,follows,sends,here⟩ := back some_
        refine ⟨names some_,q,u,k,?_,fun t b e => ?_,by rw [state]; exact .refl _ _,fun _ => state,by
          rw [state]
          exact at_same here (by change (Talk.mk p event).after.ledger.code me = _; rw [quiet.after]; rfl)
            (by change (Talk.mk p event).after.ledger.state.current me = _; rw [quiet.after]; rfl)
            (by change (Talk.mk p event).after.ledger.state.transient me = _; rw [quiet.after]; rfl)
            fun _ => by change _ ≤ (Talk.mk p event).after.ledger.balance me; rw [quiet.after]; exact Nat.le_refl _⟩
        · rw [ag.heard_all fun y m => h.sents y (List.mem_reverse.mp m)]; exact follows
        · rcases quiet.idle with x | ⟨_,_,x⟩ <;> rw [show event = _ from x] at e <;> cases e
      · rw [outer,world,quiet.ledger]; exact quiet.after
      · rcases quiet.idle with x | ⟨_,_,x⟩ <;> rw [show event = _ from x] <;> trivial
      · rw [quiet.used]; exact arr
  | @call p r T b vs act rest ih =>
    have e := Sound.top_enter act
    obtain ⟨m,ρ',s',hot,hs,ag₀,told₀,same₀,none_,h⟩ := h.land
    refine .first ag₀ told₀ same₀ ?_
    have at_ := at_.agree ag₀
    have shown := shown.agree ag₀
    have past : Past P ρ' flow s'.sent := same₀.sent ▸ ag₀.past told₀.2.1 past
    clear ag₀ told₀ same₀
    generalize ρ' = ρ at *
    generalize s' = s at *
    obtain ⟨helps,known,aided⟩ := at_.world
    have turn := h.turn at_.toScene known aided at_.kids (at_.image h.at_) (by rw [question_enter e]; nofun) at_.asks shown
      past none_
    cases turn with
    | short x => rw [act] at x; contradiction
    | make _ x => rw [act] at x; contradiction
    | stop _ _ _ _ _ x _ _ => rw [e] at x; contradiction
    | go x => rw [e] at x; contradiction
    | copy _ x => rw [e] at x; contradiction
    | @aid t m _ _ library e' same grow plain kind phase after =>
      have e' : Action.enter T = .enter (ticket p m) := by
        rcases e' with e' | ⟨b,_,e',_⟩
        · exact e.symm.trans e'
        · rw [e] at e'; contradiction
      cases e'
      have fair₁ := fair _ List.mem_cons_self _ _ rfl
      have time : blockTime p.journal = blockTime ρ.base := by
        have : p.journal.ledger.state.timestamp = ρ.base.ledger.state.timestamp := h.at_.links.time
        unfold blockTime; rw [this]
      have tick : P.Ticks (blockTime p.journal) := by rw [time]; exact at_.tick
      have ans : Answer me [] p (ticket p m) b := by
        rcases phase with x | ⟨ro,x⟩
        · exact .fair h.sized_here tick fair₁ x e fun _ => .inl rfl
        · exact .fair h.sized_here tick fair₁ x e fun _ => .inr ro
      obtain ⟨L,known_⟩ := library (.called (ticket p m) b)
      obtain ⟨σ,ag,stage,gone⟩ := after b (⟨m.kind,(ticket p m).child,b.exit,b.gasLeft⟩ :: b.observed) ans
        (.inr fun L e => served _ List.mem_cons_self L e _ _ rfl)
      have sent_ : t.sent = s.sent := same.sent
      exact Arrives.helped known_ ag h.told same grow stage.at_.links.code (fun i m => (gone i m).imp id fun x a b => (x a b).2)
        (ih stage (at_.agree ag) (shown.agree ag) (by rw [sent_]; exact ag.past h.sents past)
          (fun v mem => fair v (List.mem_cons_of_mem _ mem)) (Package.Served.right (vs := [_]) served))
    | @call t x m _ _ foreign e' sent aids made scope id vars outer plain owner target asks' keep own paid phase share logs after full =>
      have e' : Action.enter T = .enter (ticket p m) := by
        rcases e' with e' | ⟨b,_,e',_⟩ | ⟨b,e',_⟩
        · exact e.symm.trans e'
        · rw [e] at e'; contradiction
        · rw [e] at e'; contradiction
      cases e'
      have fair₁ := fair _ List.mem_cons_self _ _ rfl
      have time : blockTime p.journal = blockTime ρ.base := by
        have : p.journal.ledger.state.timestamp = ρ.base.ledger.state.timestamp := h.at_.links.time
        unfold blockTime; rw [this]
      have tick : P.Ticks (blockTime p.journal) := by rw [time]; exact at_.tick
      have names : x.during ≠ [] → P.Names x.during := fun some_ => phase.elim (fun h => absurd h.1 some_) (·.2.1)
      have funds : m.transfer ≤ p.journal.ledger.balance me := by
        have := (entered (entered_step e)).funds
        rwa [own] at this
      have ans : Answer me x.during p (ticket p m) b := by
        rcases phase with ⟨none_,x | ⟨ro,x⟩⟩ | ⟨some_,_,_,_,_,_,_,_,x⟩
        · exact .fair h.sized_here tick fair₁ x e fun _ => .inl rfl
        · exact .fair h.sized_here tick fair₁ x e fun _ => .inr ro
        · exact .fair h.sized_here tick fair₁ (x funds) e fun none_ => absurd none_ some_
      obtain ⟨u,back⟩ : ∃ u, x.during ≠ [] → ∃ q w k, Follows flow (s.sent.reverse.map (·.heard ρ))
          (.call q (some ⟨w,x.during⟩) k) ∧ Carries (x.asks ρ) x.gas q ∧
          P.At asked (prior me (ticket p m).entry (ticket p m).child) (P.waiting ⟨w,x.during⟩) ∧
          P.Moves me (blockTime p.journal) (P.doors x.during) w u ∧
          P.At asked (account me (resume (ticket p m) b).journal) (P.waiting ⟨u,x.during⟩) := by
        rcases phase with ⟨none_,_⟩ | ⟨_,_,q,w,k,follows,sends,here,entry⟩
        · exact ⟨fun _ _ => 0,fun some_ => absurd none_ some_⟩
        · obtain ⟨u,moves,back⟩ := window_back tick here (entry funds) fair₁
          exact ⟨u,fun _ => ⟨q,w,k,follows,sends,entry funds,moves,back⟩⟩
      obtain ⟨σ,ag,state,stage,ok,reply,size,world⟩ := after _ u (ans.observed
        (⟨m.kind,(ticket p m).child,b.exit,b.gasLeft⟩ :: b.observed))
      have at' := at_.agree ag
      have past' : Past P σ flow t.sent := by
        rw [sent]
        refine .next ag h.sents past at'.asks at'.bare at'.owner (fun some_ => ?_) (fun _ => made) (fun some_ => ?_) (fun _ => ?_) fun owes none_ => ?_
        rotate_right
        · rw [h.last_purse ag at_.owner,paid σ ag]
          unfold Val.balance
          rw [id,world,at'.owner]
          rcases phase with ⟨_,x | ⟨ro,x⟩⟩ | ⟨some_,_⟩
          · exact purse_back (b := b) tick own x (.inl rfl) fair₁ owes
          · exact purse_back (b := b) tick own x (.inr ro) fair₁ owes
          · exact absurd none_ some_
        · obtain ⟨q,w,k,follows,sends,here,moves,_⟩ := back some_
          exact ⟨q,w,k,follows,by rw [(keep σ ag stage.wf).1]; exact sends,by rw [state]; exact moves.kept (names some_)⟩
        · obtain ⟨_,_,_,_,_,_,_,here⟩ := back some_
          rw [state,id,world]; exact here
        · have := stage.at_.links.body
          rw [at'.body] at this
          change _ = σ.base.ledger.code σ.frame.codeAt
          rw [id,world,at'.body]; exact this
      have arr := ih (U := U + ((ticket p m).child.gas - b.gasLeft)) stage at' (shown.agree ag) past'
        (fun v mem => fair v (List.mem_cons_of_mem _ mem)) (Package.Served.right (vs := [_]) served)
      refine .talk (foreign _) ⟨by rw [made,(keep σ ag stage.wf).1]; exact asks' _,by rw [made]; exact .inr ⟨_,_,.inl rfl,ok,reply,by rw [size,target]; rfl⟩,?_,fun some_ => ?_,fun _ => full _⟩ sent aids ag
        h.told outer (by rw [(keep σ ag stage.wf).2]; exact logs) ?_ (share.imp (fun s => s) fun pays => pays _) arr
      · intro none_ t b e
        cases e
        rcases phase with ⟨_,x | ⟨ro,x⟩⟩ | ⟨some_,_⟩
        · exact .inl x
        · exact .inr ⟨ro,x⟩
        · exact absurd none_ some_
      · obtain ⟨q,w,k,follows,sends,here,moves,later⟩ := back some_
        refine ⟨names some_,q,w,k,?_,fun t b e => ?_,by rw [state,ag.base,← time]; exact moves,fun no => absurd rfl (no _ _),by rw [state]; exact later⟩
        · rw [ag.heard_all fun y m => h.sents y (List.mem_reverse.mp m)]; exact follows
        · cases e; exact here
      · rw [outer,world]; rfl

end

end Hence.Core.Exec
