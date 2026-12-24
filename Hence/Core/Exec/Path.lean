import Hence.Core.Exec.Heard
import Hence.Core.Exec.Create

/-! One frame that calls other contracts, followed symbolically.

`Open.Path` lists what the frame did and what it was told. The executor
describes every such path, whatever the answers were, as long as they are
`Open.Fair`. -/
namespace Hence.Core.Exec
open EVM World World.Execution
open World.Calls hiding data
open Sound (Own Routed Rules account account_resume blockTime Creates)
open Open (Sized Fair Fairly)
set_option maxRecDepth 4000

variable {c : Code} {s t : Sym} {ls : List Leaf}

/-! ### Symbolic steps -/

/-- The parts of a state that only a call changes. -/
structure Same (s t : Sym) : Prop where
  sent : t.sent = s.sent
  outer : t.outer = s.outer
  epoch : t.epoch = s.epoch
  brief : ∃ more, t.twrites = more ++ s.twrites

private theorem special_go {cost guard n : Nat} {st : List W} (h : symSpecial c s n st = .go cost guard t) :
    (Same s t ∧ t.fuel = s.fuel) ∧ n ≠ 0xf1 ∧ n ≠ 0xf4 ∧ n ≠ 0xfa := by
  unfold symSpecial at h
  split at h
  all_goals
    try unfold symCopy at h
    try unfold symStore at h
    try unfold symHalt at h
    try unfold symJump at h
    try unfold symCall at h
    try unfold symMake at h
    try dsimp only at h
    repeat' first
      | contradiction
      | (cases h; exact ⟨⟨⟨rfl,rfl,rfl,[],rfl⟩,rfl⟩,by decide,by decide,by decide⟩)
      | (cases h; exact ⟨⟨⟨rfl,rfl,rfl,[_],rfl⟩,rfl⟩,by decide,by decide,by decide⟩)
      | split at h

/-- What an ordinary instruction leaves alone. -/
theorem symStep_go {cost guard : Nat} (h : symStep c s = .go cost guard t) : Same s t ∧ t.fuel = s.fuel := by
  unfold symStep at h
  split at h
  · contradiction
  dsimp only at h
  repeat' first
    | contradiction
    | (cases h; exact ⟨⟨rfl,rfl,rfl,[],rfl⟩,rfl⟩)
    | exact (special_go h).1
    | (unfold symLog at h; dsimp only at h)
    | split at h

theorem symStep_byte (h : ∀ why, symStep c s ≠ .stuck why) : ∃ b, c.bytes[s.pc]? = some b := by
  unfold symStep at h
  split at h
  · exact absurd rfl (h _)
  · next b e => exact ⟨b,e⟩

/-- A call instruction is never executed as anything else. -/
theorem symStep_remote {b : UInt8} (at_ : c.bytes[s.pc]? = some b)
    (op : b.toNat = 0xf1 ∨ b.toNat = 0xf4 ∨ b.toNat = 0xfa) :
    (∃ why, symStep c s = .stuck why) ∨ ∃ cost t, symStep c s = .call cost t := by
  have to : symStep c s = symSpecial c s b.toNat s.stack := by
    unfold symStep
    rw [at_]
    rcases op with op | op | op <;> (dsimp only; rw [op]; rfl)
  rw [to]
  rcases op with op | op | op <;> rw [op] <;> unfold symSpecial <;>
    (split
     all_goals
      try unfold symCall
      try dsimp only
      repeat' first
        | exact .inl ⟨_,rfl⟩
        | exact .inr ⟨_,_,rfl⟩
        | contradiction
        | split)

theorem symStep_hash {b : UInt8} (at_ : c.bytes[s.pc]? = some b) (op : b.toNat = 0x20) {cost : Nat}
    {k : Kind} {data : Mem} : symStep c s ≠ .stop cost k data := by
  have to : symStep c s = symSpecial c s b.toNat s.stack := by
    unfold symStep
    rw [at_]
    dsimp only; rw [op]; rfl
  rw [to,op]
  intro h
  unfold symSpecial at h
  split at h
  all_goals
    try unfold symCopy at h
    try unfold symStore at h
    try unfold symHalt at h
    try unfold symJump at h
    try unfold symCall at h
    try unfold symMake at h
    try dsimp only at h
    repeat' first
      | contradiction
      | split at h

theorem symStep_sha3 {b : UInt8} (at_ : c.bytes[s.pc]? = some b) (op : b.toNat = 0x20) :
    (∃ why, symStep c s = .stuck why) ∨ ∃ off n r o k args t, s.stack = off :: n :: r ∧ off.num? = some o ∧
      n.num? = some k ∧ symStep c s = .go (30+6*words k+grow s o k) 0 t ∧ t.stack = .hash args :: r := by
  have to : symStep c s = symSpecial c s b.toNat s.stack := by
    unfold symStep
    rw [at_]
    dsimp only; rw [op]; rfl
  rw [to,op]
  match s.stack with
  | [] | [_] => exact .inl ⟨_,rfl⟩
  | off :: n :: r =>
    rw [show symSpecial c s 0x20 (off :: n :: r) = match off.num?, n.num? with
      | some o, some k =>
        if dearest < 30+6*words k+grow s o k then .stuck tooDear else
        if longest < k/32 then .stuck "a hash of more than 8192 bytes" else
        match Mem.toArgs (k/32) (s.mem.slice o k) with
        | some args =>
          .go (30+6*words k+grow s o k) 0
            {s.step (.hash args :: r) with mem := s.mem.extend o k, asks := args :: s.asks}
        | none => .stuck "hash of partial words or of too many"
      | _, _ => .stuck "symbolic hash range" from rfl]
    split
    · next o k ho hk =>
      split
      · exact .inl ⟨_,rfl⟩
      split
      · exact .inl ⟨_,rfl⟩
      split
      · next args _ => exact .inr ⟨off,n,r,o,k,args,_,rfl,ho,hk,rfl,rfl⟩
      · exact .inl ⟨_,rfl⟩
    · exact .inl ⟨_,rfl⟩

theorem Same.trans {u : Sym} (a : Same s t) (b : Same t u) : Same s u :=
  ⟨b.sent.trans a.sent,b.outer.trans a.outer,b.epoch.trans a.epoch,
    have ⟨x,h⟩ := a.brief; have ⟨y,k⟩ := b.brief; ⟨y ++ x,by rw [k,h,List.append_assoc]⟩⟩

theorem Same.refl (s : Sym) : Same s s := ⟨rfl,rfl,rfl,[],rfl⟩

theorem tidy_same : Same s s.tidy ∧ s.tidy.fuel = s.fuel := by
  have a : Same s s.settle ∧ s.settle.fuel = s.fuel := by unfold Sym.settle; split <;> exact ⟨⟨rfl,rfl,rfl,[],rfl⟩,rfl⟩
  have b (s : Sym) : Same s s.label ∧ s.label.fuel = s.fuel := by
    unfold Sym.label
    split
    · split <;> exact ⟨⟨rfl,rfl,rfl,[],rfl⟩,rfl⟩
    · exact ⟨⟨rfl,rfl,rfl,[],rfl⟩,rfl⟩
  exact ⟨a.1.trans (b _).1,(b _).2.trans a.2⟩

theorem named_same (is : List Nat) : Same s (s.named is) ∧ (s.named is).fuel = s.fuel := by
  have one (s : Sym) (i : Nat) : Same s (s.nameAt i) ∧ (s.nameAt i).fuel = s.fuel := by
    unfold Sym.nameAt
    split
    · exact ⟨.refl _,rfl⟩
    · exact ⟨.refl _,rfl⟩
    · exact ⟨.refl _,rfl⟩
    · split <;> exact ⟨⟨rfl,rfl,rfl,[],rfl⟩,rfl⟩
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
  at_ : P.At asked (account me ρ.base) φ
  tick : P.Ticks (blockTime ρ.base)

theorem Scene.agree {n : Nat} (h : Scene P asked me φ ρ) (a : Agree n ρ σ) : Scene P asked me φ σ :=
  ⟨by rw [a.frame]; exact h.owner,by rw [a.frame]; exact h.body,by rw [a.base]; exact h.at_,
    by rw [a.base]; exact h.tick⟩

/-- A phase is a matter of the code and of the storage alone. -/
theorem at_same {x y : Sound.Account} (h : P.At asked x φ) (code : y.code = x.code)
    (storage : y.storage = x.storage) (transient : y.transient = x.transient) : P.At asked y φ := by
  have lock : P.lock y = P.lock x := by unfold Package.lock; rw [transient]
  refine ⟨by rw [code]; exact h.code,by rw [storage]; exact h.words,by rw [transient]; exact h.brief,?_⟩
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

/-- The phase during a call when the lock is taken. -/
theorem shut_phase (sc : Scene P asked me φ ρ) (wf : ρ.WF) (at_ : At ρ s p)
    (shut : (Outside.mk P.guard P.windows P.children).shut s = true) : P.At asked (account me p.journal) (.busy none) := by
  have l := at_.links
  have own := sc.owner
  subst own
  have base := sc.at_.code
  have brief : p.journal.ledger.state.transient ρ.frame.owner = _ := l.tstore
  refine ⟨?_,?_,?_,?_⟩
  · have := l.body
    rw [sc.body] at this
    exact this.trans base
  · intro k lt
    change p.journal.ledger.state.current ρ.frame.owner k < _
    rw [l.store]; exact over_lt wf (wf.store s.epoch) _ k lt
  · intro k lt
    change p.journal.ledger.state.transient ρ.frame.owner k < _
    rw [brief]; exact over_lt wf (wf.tstore s.epoch) _ k lt
  · unfold Outside.shut at shut
    dsimp only at shut ⊢
    split at shut
    · next g guard =>
      split at shut
      · next v e =>
        have lock : P.lock (account ρ.frame.owner p.journal) = v := by
          unfold Package.lock
          rw [guard]
          change p.journal.ledger.state.transient ρ.frame.owner g = v
          rw [brief]; exact latest_over e _
        simp only [Bool.and_eq_true,bne_iff_ne,Option.isNone_iff_eq_none] at shut
        rw [lock]; exact shut
      · contradiction
    · contradiction

/-- The phase during a call when the frame has changed nothing. -/
theorem still_phase (sc : Scene P asked me φ ρ) (at_ : At ρ s p) (kept : Kept ρ s)
    (still : s.still = true) : P.At asked (account me p.journal) φ := by
  have l := at_.links
  have own := sc.owner
  subst own
  simp only [Sym.still,Bool.and_eq_true,List.isEmpty_iff] at still
  have first : s.epoch = 0 := kept.resolve_right fun h => h.1 still.2
  refine at_same sc.at_ ?_ ?_ ?_
  · have := l.body
    rwa [sc.body] at this
  · have := l.store
    rw [still.1,first] at this
    exact this
  · have := l.tstore
    rw [still.2,first] at this
    exact this

/-- The phase during a call that leaves methods open. Storage has to make sense. -/
theorem window_phase (sc : Scene P asked me φ ρ) (wf : ρ.WF) (at_ : At ρ s p)
    (some_ : (Outside.mk P.guard P.windows P.children).open_ s ≠ []) {t : Spec.State} (valid : Spec.Valid P.spec t)
    (stands : Storage.Represents P.layout asked (s.writes.over ρ (ρ.store s.epoch)) (P.cells t)) :
    P.At asked (account me p.journal) (.busy (some ⟨t,(Outside.mk P.guard P.windows P.children).open_ s⟩)) := by
  have l := at_.links
  have own := sc.owner
  subst own
  have store : p.journal.ledger.state.current ρ.frame.owner = _ := l.store
  have brief : p.journal.ledger.state.transient ρ.frame.owner = _ := l.tstore
  have body := l.body
  rw [sc.body] at body
  refine ⟨body.trans sc.at_.code,?_,?_,?_⟩
  · intro k lt
    change p.journal.ledger.state.current ρ.frame.owner k < _
    rw [store]; exact over_lt wf (wf.store s.epoch) _ k lt
  · intro k lt
    change p.journal.ledger.state.transient ρ.frame.owner k < _
    rw [brief]; exact over_lt wf (wf.tstore s.epoch) _ k lt
  · unfold Outside.open_ at some_ ⊢
    dsimp only at some_ ⊢
    split at some_ <;> try contradiction
    next g guard =>
    split at some_ <;> try contradiction
    next v e =>
    split at some_ <;> try contradiction
    next pos =>
    have lock : P.lock (account ρ.frame.owner p.journal) = v := by
      unfold Package.lock
      rw [guard]
      change p.journal.ledger.state.transient ρ.frame.owner g = v
      rw [brief]; exact latest_over e _
    rw [lock,ite_eq_right pos]
    refine ⟨pos,?_,?_,valid⟩
    · cases found : P.windows.lookup v with
      | none => rw [found] at some_; exact absurd rfl some_
      | some ms => rfl
    · change Storage.Represents _ _ (p.journal.ledger.state.current ρ.frame.owner) _
      rw [store]; exact stands

/-- The payment changes neither code nor storage. -/
theorem entry_at {m : Message} : P.At asked (account me (ticket p m).entry) χ ↔ P.At asked (account me p.journal) χ := by
  have entry : (ticket p m).entry.ledger.state = p.journal.ledger.state ∧
      (ticket p m).entry.ledger.code = p.journal.ledger.code := by
    change (Ledger.transfer _ _ _ _).state = _ ∧ (Ledger.transfer _ _ _ _).code = _
    unfold Ledger.transfer; split <;> exact ⟨rfl,rfl⟩
  constructor <;> intro x
  · refine at_same x (congrFun entry.2 me).symm ?_ ?_
    · change _ = (ticket p m).entry.ledger.state.current me; rw [entry.1]; rfl
    · change _ = (ticket p m).entry.ledger.state.transient me; rw [entry.1]; rfl
  · refine at_same x (congrFun entry.2 me) ?_ ?_
    · change (ticket p m).entry.ledger.state.current me = _; rw [entry.1]; rfl
    · change (ticket p m).entry.ledger.state.transient me = _; rw [entry.1]; rfl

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
  size : (World.Calls.data b.exit).length < modulus
  calm : Calm me ms p.journal (finishCall T b).journal
  peer : (finishCall T b).journal.warm T.msg.target = true
  sized : Sized (finishCall T b).journal
  ether : Sound.supply (finishCall T b).journal.ledger.balance ≤ Sound.supply p.journal.ledger.balance

omit H in
theorem Answer.failed {ms : List String} {m : Message} {b : Outcome} (sized : Sized p.journal)
    (gas : b.gasLeft ≤ (ticket p m).child.gas)
    (words : ms ≠ [] → ∀ k, k < modulus → p.journal.ledger.state.current me k < modulus)
    (size : (World.Calls.data b.exit).length < modulus) (no : b.exit.success = false) :
    Answer me ms p (ticket p m) b := by
  have j : (finishCall (ticket p m) b).journal = p.journal.touch m.target := by
    rw [finish_journal,no]; rfl
  refine ⟨gas,size,?_,?_,?_,?_⟩ <;> rw [j]
  · exact ⟨rfl,fun _ => rfl,words,rfl,rfl,rfl,fun _ h => h⟩
  · change (m.target == m.target || _) = true; simp
  · exact sized
  · exact Nat.le_refl _

/-- Whoever was called, the answer is one that the certificate covers. -/
theorem Answer.fair {m : Message} {b : Outcome} (sized : Sized p.journal) (tick : P.Ticks (blockTime p.journal))
    (fair : Fair me (P.rules asked me) (ticket p m) b) (at_ : P.At asked (account me (ticket p m).entry) χ)
    (move : step p = .enter (ticket p m)) {ms : List String} (how : ms = [] → χ = .busy none ∨ (ticket p m).child.readOnly = true) :
    Answer me ms p (ticket p m) b := by
  cases ok : b.exit.success with
  | false => exact .failed sized fair.gas (fun _ => (entry_at.mp at_).words) fair.size ok
  | true =>
  have j : (finishCall (ticket p m) b).journal = {b.pending with depth := p.journal.depth} := by
    rw [finish_journal,ok]; rfl
  have entry : (ticket p m).entry.ledger.state = p.journal.ledger.state ∧
      (ticket p m).entry.ledger.code = p.journal.ledger.code := ⟨transfer_state.1,transfer_state.2.1⟩
  have inv : (P.rules asked me).Inv (account me (ticket p m).entry) :=
    ⟨by change P.Ticks (blockTime (ticket p m).entry); unfold blockTime; rw [entry.1]; exact tick,χ,at_⟩
  obtain ⟨⟨_,ψ,after⟩,brief,time,phases⟩ := fair.keeps inv
  obtain ⟨_,_,_,shut⟩ := phases χ at_
  have store (none_ : ms = []) : (account me b.pending).storage = (account me (ticket p m).entry).storage := by
    rcases how none_ with e | ro
    · exact shut e
    · rw [fair.static ro]
  refine ⟨fair.gas,fair.size,?_,?_,?_,?_⟩ <;> rw [j]
  · refine ⟨?_,fun none_ => ?_,fun _ => after.words,?_,?_,rfl,?_⟩
    · exact after.code.trans (at_.code.symm.trans (congrFun entry.2 me))
    · exact (store none_).trans (by change (ticket p m).entry.ledger.state.current me = _; rw [entry.1])
    · exact brief.trans (by change (ticket p m).entry.ledger.state.transient me = _; rw [entry.1])
    · refine Fin.ext (time.trans ?_)
      change (ticket p m).entry.ledger.state.timestamp.val = _; rw [entry.1]
    · exact fair.warm.slots me
  · exact fair.warm.accounts _ (show (m.target == m.target || _) = true by simp)
  · exact fair.sized
  · exact Nat.le_trans fair.ether (Nat.le_of_eq (Sound.supply_enter move).1)

/-- After a call that left methods open, they have changed the tables as the
specification says. -/
theorem window_back {m : Message} {b : Outcome} {w : Spec.Window} (tick : P.Ticks (blockTime p.journal))
    (at_ : P.At asked (account me p.journal) (.busy (some w)))
    (fair : Fair me (P.rules asked me) (ticket p m) b) :
    ∃ u, P.Moves me (blockTime p.journal) (some w.methods) w.state u ∧
      P.At asked (account me (resume (ticket p m) b).journal) (.busy (some {w with state := u})) := by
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
    have entry := entry_at (m := m).mpr at_
    have time : blockTime (ticket p m).entry = blockTime p.journal := by
      unfold blockTime
      rw [show (ticket p m).entry.ledger.state = p.journal.ledger.state from transfer_state.1]
    obtain ⟨_,_,_,phases⟩ := fair.keeps ⟨by change P.Ticks (blockTime (ticket p m).entry); rw [time]; exact tick,_,entry⟩
    obtain ⟨ψ,after,later,_⟩ := phases _ entry
    have later : P.Later me (blockTime (ticket p m).entry) _ ψ := later
    rw [time] at later
    cases later with
    | window moves => exact ⟨_,moves,by rw [j]; exact after⟩

/-! ### One instruction -/

/-- The executor goes on from an arrival. -/
def Resumes (c : Code) (all : List Leaf) (hs : List Loop) (s : Sym) : Prop :=
  ∃ n ls, walk c n true hs s = .ok ls ∧ ∀ l ∈ ls, l ∈ all

/-- Whoever stands at a head owes its invariant. -/
def Pays (all : List Leaf) (ρ : Val) : Prop :=
  ∀ l ∈ all, ∀ g, l.owed = some g → ∀ σ, Agree 1 ρ σ → σ.WF → l.state.holds σ →
    (∀ a ∈ l.state.asks, a.bytes σ ∈ σ.asked) → g.holds σ

/-- Whoever makes a call that leaves methods open shows the tables of the
specification, which has come to this call. -/
def Shown (P : Package) (flow : Spec.Flow) (all : List Leaf) (ρ : Val) : Prop :=
  ∀ l ∈ all, l.owed = some .window → ∀ σ, Agree 1 ρ σ → σ.WF → l.state.holds σ →
    (∀ a ∈ l.state.asks, a.bytes σ ∈ σ.asked) → Past P σ flow l.state.sent.tail → l.Shows P σ flow

theorem Shown.agree {flow : Spec.Flow} {all : List Leaf} {m : Nat} (h : Shown P flow all ρ) (a : Agree m ρ σ) :
    Shown P flow all σ :=
  fun l mem owed τ b => h l mem owed τ ((a.mono a.pos (Nat.succ_pos 0)).trans b (Nat.le_refl _))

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
    refine ⟨ih (fun y m => ok y (List.mem_cons_of_mem _ m)) h.1,fun some_ => ?_⟩
    obtain ⟨stands,valid,g,follows⟩ := h.2 some_
    have lt : x.id < n := by
      have := ok x List.mem_cons_self
      simp only [Sent.within,Bool.and_eq_true,decide_eq_true_eq] at this
      exact Nat.lt_of_succ_lt this.1.1.1.1
    refine ⟨?_,by rw [a.state _ lt]; exact valid,g,?_⟩
    · rw [a.asked,a.state _ lt,Val.store,a.world _ lt,a.frame]; exact stands
    · rw [a.heard_all fun y m => ok y (List.mem_reverse.mp m)]; exact follows

theorem Pays.agree {all : List Leaf} {m : Nat} (h : Pays all ρ) (a : Agree m ρ σ) : Pays all σ :=
  fun l mem g owed τ b => h l mem g owed τ ((a.mono a.pos (Nat.succ_pos 0)).trans b (Nat.le_refl _))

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
  kept : Kept ρ s
  sized : Sized (ρ.world s.outer)
  ether : Sound.supply (ρ.world s.outer).ledger.balance < modulus
  time : (ρ.world s.outer).ledger.state.timestamp = ρ.base.ledger.state.timestamp
  bound : ∀ l ∈ all, l.Void ∨ l.state.need ≤ K
  loops : Loops c (Resumes c all) K ρ s.vars hs
  sents : ∀ x ∈ s.sent, x.within s.vars = true
  pays : Pays all ρ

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

/-- The calls of a path so far are described by the values below `m`. -/
def Sym.told (m : Nat) (s : Sym) : Prop := s.outer < m ∧ ∀ x ∈ s.sent, x.within m = true

/-- If the machine stands at the head of a loop, then the executor goes to the
state of the head. The machine does nothing meanwhile. -/
theorem Stage.land {K U : Nat} {all : List Leaf} {hot : Bool} {hs : List Loop}
    (h : Stage c K U all ρ s p hot hs) :
    ∃ m σ t hot' hs', Agree m ρ σ ∧ s.told m ∧ Same s t ∧ (if hot' then none else c.cutAt t.pc) = none ∧
      Stage c K U all σ t p hot' hs' := by
  obtain ⟨n,ls,run,sub⟩ := h.run
  cases none_ : (if hot then none else c.cutAt s.pc) with
  | none => exact ⟨_,ρ,s,hot,hs,.refl h.pos ρ,⟨h.outer,h.sents⟩,.refl _,none_,h⟩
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
      ∃ m σ t hot' hs', Agree m ρ σ ∧ s.told m ∧ Same s t ∧ (if hot' then none else c.cutAt t.pc) = none ∧
        Stage c K U all σ t p hot' hs' := by
    obtain ⟨here,wf',path',rank⟩ := made.land h.wf h.at_ pos cl alike words path asks law
    have ag := ρ.land_agree pos g.cut.vars p
    simp only [Sym.alike,Bool.and_eq_true,decide_eq_true_eq] at alike
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨pc,ret⟩,ws⟩,ts⟩,lg⟩,ep⟩,out⟩,sent⟩,warm⟩ := alike
    have scope := made.before
    simp only [Sym.within,Bool.and_eq_true,decide_eq_true_eq] at scope
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,inBrief⟩,_⟩,_⟩,_⟩,_⟩,inEpoch⟩,inOuter⟩,_⟩,inSent⟩ := scope
    have more := made.more
    have sent' : g.head.sent = g.from_.sent := by rw [made.head]; rfl
    have outer' : g.head.outer = g.from_.outer := by rw [made.head]; rfl
    have epoch' : g.head.epoch = g.from_.epoch := by rw [made.head]; rfl
    have fuel' : g.head.fuel = none := by rw [made.head]; rfl
    have brief' : g.head.twrites = s.twrites := by rw [made.head,ts]; rfl
    have kept' : Kept ρ g.from_ := h.kept.grow ep.symm ⟨[],ts.symm⟩
    have kept' : Kept (ρ.land g.from_.vars g.cut.vars p) g.from_ := ag.kept made.before kept'
    refine ⟨g.from_.vars,_,g.head,true,g :: outer,ag,⟨by rw [out]; exact inOuter,
      fun x m => List.all_eq_true.mp inSent x (sent ▸ m)⟩,⟨sent'.trans sent.symm,outer'.trans out.symm,epoch'.trans ep.symm,[],brief'⟩,rfl,
      ⟨again,wf',path',Nat.lt_of_lt_of_le pos more,here,?_,h.most,made.cost,by rw [fuel']; nofun,
        by rw [outer']; exact Nat.lt_of_lt_of_le inOuter more,kept'.grow epoch' ⟨[],brief'.trans ts⟩,?_,?_,?_,h.bound,?_,?_,h.pays.agree ag⟩⟩
    · have ⟨_,same⟩ := rest.agree ag
      rw [slack_runs runs,rank,same]; exact gas
    · rw [outer',ag.world _ inOuter,← out]; exact h.sized
    · rw [outer',ag.world _ inOuter,← out]; exact h.ether
    · rw [outer',ag.world _ inOuter,← out,ag.base]; exact h.time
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
    refine ⟨_,σ,u,true,hs,ag,⟨h.outer,h.sents⟩,same,rfl,⟨n,ls,run,sub⟩,wf',path',pos',at_ p h.at_,?_,?_,?_,?_,?_,
      kept h.kept,?_,?_,?_,h.bound,loops.more mono,fun x m => Sent.within_more (h.sents x (same.sent ▸ m)) mono,
      h.pays.agree ag⟩
    · rw [ag.frame,equal,cost]; exact h.gas
    · rw [ag.frame]; exact h.most
    · rw [cost,need]; exact h.need
    · intro i e
      rw [fuel] at e
      have ⟨lt,le⟩ := h.fuel i e
      exact ⟨Nat.lt_of_lt_of_le lt mono,by rw [ag.var i lt]; exact le⟩
    · rw [same.outer]; exact Nat.lt_of_lt_of_le h.outer mono
    · rw [same.outer,ag.world _ h.outer]; exact h.sized
    · rw [same.outer,ag.world _ h.outer]; exact h.ether
    · rw [same.outer,ag.world _ h.outer,ag.base]; exact h.time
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

theorem Stage.ether_here (h : Stage c K U all ρ s p hot hs) : Sound.supply p.journal.ledger.balance < modulus := by
  rw [h.at_.links.balance]; exact h.ether

/-- Nobody can own more than there is. -/
theorem Stage.rich (h : Stage c K U all ρ s p hot hs) {k : Journal} {a : Address}
    (le : Sound.supply k.ledger.balance ≤ Sound.supply p.journal.ledger.balance) : k.ledger.balance a < modulus :=
  Nat.lt_of_le_of_lt (Sound.le_supply _ _) (Nat.lt_of_le_of_lt le h.ether_here)

/-- What may happen next. -/
inductive Turn (P : Package) (asked : List EVM.Bytes) (me : Address) (φ : Phase) (flow : Spec.Flow) (c : Code)
    (K U : Nat) (all : List Leaf) (ρ : Val) (s : Sym) (p : Process) : Prop
  | short (act : LocalCreate.step p = .halt .exception 0) (low : ρ.frame.gas < K + U)
  | stop {l : Leaf} {left : Nat} (mem : l ∈ all) (ends : l.owed = none) (path : l.state.holds ρ) (here : At ρ l.state p)
      (same : Same s l.state) (act : step p = .halt (l.kind.exit (l.data.den ρ)) left)
  | go {σ : Val} {t : Sym} {q : Process} {hot : Bool} {hs : List Loop} (act : step p = .next q)
      (plain : ∀ r, beginCall p ≠ .refused r) (agree : Agree s.vars ρ σ)
      (same : Same s t) (stage : Stage c K U all σ t q hot hs)
  | call {t : Sym} {x : Sent} {m : Message} {hot : Bool} {hs : List Loop}
      (act : step p = .enter (ticket p m) ∨ ∃ b, b = ⟨(ticket p m).suspended.journal,.refused,(ticket p m).child.gas,[]⟩ ∧
        step p = .next (finishCall (ticket p m) b) ∧ beginCall p = .refused (finishCall (ticket p m) b))
      (sent : t.sent = x :: s.sent) (made : x.made = none) (scope : x.within t.vars = true) (id : x.id = s.vars) (vars : t.vars = s.vars+2)
      (outer : t.outer = s.vars)
      (plain : m.kind ≠ .delegateCall)
      (kind : (ticket p m).child.owner = (ticket p m).child.codeAt)
      (target : (ticket p m).child.codeAt = m.target)
      (asks : ∀ e, (Talk.mk p e).asks = some (x.asks ρ))
      (keep : ∀ σ, Agree s.vars ρ σ → x.asks σ = x.asks ρ ∧
        x.logs.reverse.map (SLog.den σ) = x.logs.reverse.map (SLog.den ρ))
      (phase : x.during = [] ∧ (P.At asked (account me p.journal) (.busy none) ∨
          ((ticket p m).child.readOnly = true ∧ P.At asked (account me p.journal) φ)) ∨
        x.during ≠ [] ∧ ∃ q u k, Follows flow (s.sent.reverse.map (·.heard ρ)) (.call q (some ⟨u,x.during⟩) k) ∧
          Abi.sent q = some (x.asks ρ) ∧ P.At asked (account me p.journal) (.busy (some ⟨u,x.during⟩)))
      (share : ρ.frame.gas - U - K - (ρ.frame.gas - U - K)/64 ≤ (ticket p m).child.gas)
      (logs : Alone me (ρ.world s.outer) p.journal (x.logs.reverse.map (SLog.den ρ)))
      (after : ∀ b u, Answer me x.during p (ticket p m) b → ∃ σ, Agree s.vars ρ σ ∧ σ.state x.id = u ∧
        Stage c K (U + ((ticket p m).child.gas - b.gasLeft)) all σ t (finishCall (ticket p m) b) hot hs ∧
        σ.var x.id = (if b.exit.success then 1 else 0) ∧ σ.reply x.id = World.Calls.data b.exit ∧
        σ.var (x.id+1) = ((finishCall (ticket p m) b).journal.ledger.code m.target).length ∧
        σ.world s.vars = (finishCall (ticket p m) b).journal) :
      Turn P asked me φ flow c K U all ρ s p
  /-- The creation of a contract of the package. -/
  | make {σ : Val} {t : Sym} {x : Sent} {q : Process} {name : String} {hot : Bool} {hs : List Loop}
      (act : LocalCreate.step p = .next q) (creates : Creates p)
      (sent : t.sent = x :: s.sent) (scope : x.within t.vars = true)
      (outer : t.outer = s.vars) (made : x.made = some name) (alone : x.during = [])
      (makes : ∃ init, P.children.lookup name = some init ∧
        (Talk.mk p (.created q)).makes = some (x.value.den ρ,init ++ x.data.den ρ))
      (keep : x.value.den σ = x.value.den ρ ∧ x.data.den σ = x.data.den ρ ∧
        x.logs.reverse.map (SLog.den σ) = x.logs.reverse.map (SLog.den ρ))
      (share : ρ.frame.gas - U - K - (ρ.frame.gas - U - K)/64 ≤ (Talk.mk p (.created q)).given)
      (logs : Alone me (ρ.world s.outer) p.journal (x.logs.reverse.map (SLog.den ρ)))
      (agree : Agree s.vars ρ σ) (stage : Stage c K (U + (Talk.mk p (.created q)).used) all σ t q hot hs)
      (word : ∃ rest, q.cpu.stack = σ.var x.id :: rest) (world : σ.world s.vars = q.journal) :
      Turn P asked me φ flow c K U all ρ s p

variable {flow : Spec.Flow}

theorem Turn.back {f : Fact} (h : Turn P asked me φ flow c K U all ρ (s.assume f) p) :
    Turn P asked me φ flow c K U all ρ s p := by
  cases h with
  | short a b => exact .short a b
  | stop b x e f g h => exact .stop b x e f ⟨g.sent,g.outer,g.epoch,g.brief⟩ h
  | go a b d g h => exact .go a b d ⟨g.sent,g.outer,g.epoch,g.brief⟩ h
  | call a b r d e f g i j k l m n o p' q =>
    exact .call a b r d e f g i j k l m n o p' q
  | make a b c d e f g' g h i j k l m n => exact .make a b c d e f g' g h i j k l m n

/-- An ordinary instruction is not a call. -/
theorem no_call (img : c.For (image p)) (at_ : At ρ s p) {b : UInt8} (here : c.bytes[s.pc]? = some b)
    (op : b.toNat ≠ 0xf1 ∧ b.toNat ≠ 0xf4 ∧ b.toNat ≠ 0xfa) (r : Process) : beginCall p ≠ .refused r := by
  have byte : (image p)[p.cpu.pc]? = some b := by rw [at_.pc]; exact img.at_ here
  intro h
  unfold beginCall at h
  change (match parse ((image p)[p.cpu.pc]?.getD 0) p.cpu.stack with
    | .unsupported => _ | .underflow => _ | .call m => _) = _ at h
  rw [byte,Option.getD_some] at h
  split at h
  · contradiction
  · contradiction
  next m e =>
  unfold parse at e
  split at e
  all_goals first
    | contradiction
    | (next x _ => exact op.1 (by assumption))
    | (next x _ => exact op.2.1 (by assumption))
    | (next x _ => exact op.2.2 (by assumption))

omit H in
theorem fee_lt (m : Message) : stipend m + 100 ≤ overhead p m := by
  unfold stipend overhead
  dsimp only
  split <;> split <;> omega

/-- The ordinary machine stops here in the same way. -/
theorem fails (h : step p = .halt .exception 0) : LocalCreate.step p = .halt .exception 0 := by
  rw [Sound.step_known (by rw [h]; nofun),h]

set_option maxHeartbeats 1600000 in
/-- Every instruction of the machine is a turn of the executor, which does not
stand at a new head. -/
theorem Stage.turn (sc : Scene P asked me φ ρ)
    (known : c.outside = some ⟨P.guard,P.windows,P.children⟩) (kids : ∀ x ∈ P.children, Quiet x.2)
    (img : c.For (image p))
    (asks : ∀ b, Storage.question p = some b → b ∈ ρ.asked) (h : Stage c K U all ρ s p hot hs)
    (same_ : ρ.asked = asked) (shown : Shown P flow all ρ) (past : Past P ρ flow s.sent)
    (none_ : (if hot then none else c.cutAt s.pc) = none) :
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
    have sound := step_sound h.at_ wf path asks img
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
      have ends (left : Nat) (e : step p = .halt (k.exit (data.den ρ)) left) :
          Turn P asked me φ flow c K U all ρ s p :=
        .stop mem rfl path
          (h.at_.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ⟨rfl,rfl,rfl,[],rfl⟩ e
      by_cases ne : k = .fault
      · subst ne; exact ends 0 sound
      have ⟨paid,le,stop⟩ : ∃ d, d ≤ cost ∧ step p = if p.env.gas < d then .halt .exception 0
          else .halt (k.exit (data.den ρ)) (p.env.gas-d) := by
        cases k
        · exact sound
        · exact sound
        · exact absurd rfl ne
      split at stop
      · exact .short (fails stop) (by omega)
      · exact ends _ stop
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
            h.at_.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,gas,most,h.need,h.fuel,h.outer,h.kept,h.sized,h.ether,h.time,
            h.bound,loops,h.sents,h.pays⟩ rfl _ ha fun l m => into (.inl m)).back
        · exact (ih (s := s.assume (q.fact false)) (past := past) ⟨⟨n,_,hb,fun l m => into (.inr (.inl m))⟩,wf,assume_holds wf path f,pos,
            h.at_.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,gas,most,h.need,h.fuel,h.outer,h.kept,h.sized,h.ether,h.time,
            h.bound,loops,h.sents,h.pays⟩ rfl _ hb fun l m => into (.inr (.inl m))).back
      split at run <;> cases run
      next a b ha hb =>
      rcases q.total ρ with f | f
      · exact (ih (s := s.assume (q.fact true)) (past := past) ⟨⟨n,_,ha,fun l m => sub l (List.mem_append_left _ m)⟩,wf,assume_holds wf path f,pos,
          h.at_.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,gas,most,h.need,h.fuel,h.outer,h.kept,h.sized,h.ether,h.time,
          h.bound,h.loops,h.sents,h.pays⟩ rfl _ ha fun l m => sub l (List.mem_append_left _ m)).back
      · exact (ih (s := s.assume (q.fact false)) (past := past) ⟨⟨n,_,hb,fun l m => sub l (List.mem_append_right _ m)⟩,wf,assume_holds wf path f,pos,
          h.at_.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,gas,most,h.need,h.fuel,h.outer,h.kept,h.sized,h.ether,h.time,
          h.bound,h.loops,h.sents,h.pays⟩ rfl _ hb fun l m => sub l (List.mem_append_right _ m)).back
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
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt most wf.gas)
        rw [advance,ite_eq_right (by simp only [List.length_cons,size]; omega)] at sound
        have sound : step p = .next (next p 2
          ⟨p.cpu.pc+1,(p.env.gas-2) :: p.cpu.stack,p.cpu.memory⟩ p.journal) := sound
        have agree := ρ.with_agree pos (p.env.gas-2)
        have at' := agree.at_ ok.2 h.at_
        obtain ⟨b,byte⟩ := symStep_byte (by rw [act]; nofun)
        refine .go sound (no_call img h.at_ byte ?_) agree (t := s.reading) (hot := false) (hs := hs) ⟨rfl,rfl,rfl,[],rfl⟩ ?_
        · refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩ <;>
            rcases symStep_remote byte (by simp [e]) with ⟨_,x⟩ | ⟨_,_,x⟩ <;> rw [act] at x <;> contradiction
        · have ⟨loops,same⟩ := loops_ (u := s.reading) agree (Nat.le_succ _)
          refine ⟨⟨n,_,run,sub⟩,wf.with small,(have h := agree.holds ok.2 path; h),Nat.succ_pos _,
            ⟨regas at'.env _,congrArg (·+1) h.at_.pc,?_,at'.mem,at'.ret,
            at'.links.same rfl rfl rfl rfl rfl rfl⟩,?_,?_,?_,?_,?_,(agree.kept (s := s) ok.2 h.kept :),?_,h.ether,h.time,h.bound,loops,
            fun x m => Sent.within_more (h.sents x m) (Nat.le_succ _),h.pays.agree agree⟩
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
      obtain ⟨pl,price,after⟩ := Operands.placed ran
      have here : (image p)[p.cpu.pc]? = some b := by rw [h.at_.pc]; exact img.at_ byte
      have own : p.env.owner = me := by
        rw [h.at_.env]; exact sc.owner
      have rich : p.env.gas ≤ o.gas.den ρ := by
        obtain ⟨x,e,f⟩ := pl.fuel
        rw [f]; exact (h.fuel x e).2
      have fee := pl.overhead_le h.at_
      rw [← price] at fee
      have cap : max s.need (s.cost+cost) ≤ K + slack ρ hs := by
        obtain ⟨σ,ag,wf',path',le⟩ := answer_some act ok.1 wf path pos
        have ⟨loops,same⟩ := loops_ (u := s.pay cost t) ag le
        exact same ▸ reach run sub wf' path' (Nat.lt_of_lt_of_le pos le) h.bound loops (h.pays.agree ag)
      have begins := pl.dials h.at_ path op here stack rich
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
      have gas_ : (ticket p (pl.message ρ)).child.gas = (p.env.gas - overhead p (pl.message ρ)) -
          (p.env.gas - overhead p (pl.message ρ))/64 + stipend (pl.message ρ) := rfl
      have used : s.cost + cost ≤ K + slack ρ hs := by omega
      refine .call (t := s.pay cost t) (x := pl.sent) (m := pl.message ρ) (hot := false) (hs := hs) ?_ ?_ rfl scope rfl vars ?_
        (by unfold Placed.message; cases o.static <;> nofun) rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
      · by_cases no : p.journal.depth + 1 > 1024 ∨ p.journal.ledger.balance p.env.owner < (pl.message ρ).transfer
        · rw [ite_eq_left no] at begins
          rw [begins] at steps
          exact .inr ⟨_,rfl,steps,begins⟩
        · rw [ite_eq_right no] at begins
          rw [begins] at steps
          exact .inl steps
      · exact sent
      · change t.outer = _; rw [after]; rfl
      · intro e
        have ⟨form,data⟩ := pl.asks h.at_ op here stack
        unfold Talk.asks
        dsimp only
        rw [form]
        change some (_,_,EVM.slice (EVM.slice p.cpu.memory 0 _) pl.i pl.n) = _
        rw [data]
        unfold Sent.asks Placed.message Placed.sent
        cases o.static <;> rfl
      · intro σ ag
        have all := ok.1
        simp only [Sym.within,Bool.and_eq_true] at all
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨st,mem⟩,_⟩,_⟩,_⟩,logs⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := all
        rw [stack] at st
        constructor
        · unfold Sent.asks
          have target : o.target.within s.vars = true :=
            List.all_eq_true.mp st _ (by unfold Operands.stack; split <;> simp)
          have data : pl.sent.data.den σ = pl.sent.data.den ρ := by
            change ((s.mem.slice 0 _).slice _ _).den σ = ((s.mem.slice 0 _).slice _ _).den ρ
            simp only [Mem.slice_den,ag.mem mem]
          have value : o.static = false → o.value.den σ = o.value.den ρ := fun no =>
            ag.den (List.all_eq_true.mp st _ (by unfold Operands.stack; rw [no]; simp))
          rw [data,show pl.sent.target = o.target from rfl,ag.den target]
          unfold Placed.sent
          dsimp only
          cases no : o.static
          · simp only [Bool.false_eq_true,↓reduceIte]; rw [value no]
          · rfl
        · exact List.map_congr_left fun l m => ag.log (List.all_eq_true.mp logs l (List.mem_reverse.mp m))
      · have out := Option.some.inj out
        by_cases none_ : pl.sent.during = []
        · refine .inl ⟨none_,?_⟩
          rcases pl.closed with shut | ⟨static,still⟩ | some_
          · exact .inl (shut_phase sc wf h.at_ (out ▸ shut))
          · refine .inr ⟨?_,still_phase sc h.at_ h.kept still⟩
            change (match (if o.static then World.Kind.staticCall else .call (o.value.den ρ)) with
              | .staticCall => true | _ => p.env.readOnly) = true
            rw [static]; rfl
          · exact absurd none_ some_
        · refine .inr ⟨none_,?_⟩
          have opens : t.opens = true := by
            unfold Sym.opens; rw [sent]; simpa using none_
          have shows := shown _ (offers opens) rfl ρ (.refl (Nat.succ_pos 0) ρ) wf path links.asks
            (by change Past P ρ flow t.sent.tail; rw [sent]; exact past)
          unfold Leaf.Shows at shows
          rw [show (s.offers cost t).state.sent = pl.sent :: s.sent from sent] at shows
          obtain ⟨q,u,k,follows,sends,valid,stands⟩ := shows
          refine ⟨q,u,k,follows,sends,?_⟩
          have during : pl.sent.during = (Outside.mk P.guard P.windows P.children).open_ s := by rw [out]; rfl
          rw [during] at none_ ⊢
          exact window_phase sc wf h.at_ none_ valid (same_ ▸ stands)
      · rw [gas_]; omega
      · change Alone me (ρ.world s.outer) p.journal (s.logs.reverse.map _)
        refine ⟨links.code,links.balance,links.nonce,links.time.trans h.time.symm,fun a ne => ?_,links.logs⟩
        exact links.others a (by rw [sc.owner]; exact ne)
      · intro b u ans
        have ownd : ρ.frame.codeAt = ρ.frame.owner := sc.body.trans sc.owner.symm
        obtain ⟨ag,wf',path',at'⟩ := pl.returns h.at_ wf path pos stack ok.1 ownd rfl
          (by rw [sc.owner]; exact ans.calm) u ans.peer (ans.sized _) ans.size (h.rich ans.ether)
        rw [← after] at path' at'
        have outer : t.outer = s.vars := by rw [after]; rfl
        have world : (pl.answer ρ (finishCall (ticket p (pl.message ρ)) b) b.exit.success u).world s.vars =
          (finishCall (ticket p (pl.message ρ)) b).journal := ite_eq_left rfl
        have ⟨loops,same⟩ := loops_ (u := s.pay cost t) ag (by change s.vars ≤ t.vars; omega)
        refine ⟨_,ag,ite_eq_left rfl,⟨⟨n,_,run,sub⟩,wf',path',?_,at'.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,
          h.bound,loops,?_,h.pays.agree ag⟩,ite_eq_left rfl,ite_eq_left rfl,?_,world⟩
        · change 0 < t.vars; omega
        · rw [ag.frame,same]
          change _ ≤ (p.env.gas - overhead p (pl.message ρ)) - ((p.env.gas - overhead p (pl.message ρ)) -
            (p.env.gas - overhead p (pl.message ρ))/64) + b.gasLeft + (s.cost+cost) + _
          have := ans.gas
          omega
        · rw [ag.frame]
          change (p.env.gas - overhead p (pl.message ρ)) - ((p.env.gas - overhead p (pl.message ρ)) -
            (p.env.gas - overhead p (pl.message ρ))/64) + b.gasLeft ≤ _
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
          by_cases none_ : o.outside.open_ s = []
          · refine kept.grow ?_ ⟨[],twrites⟩
            change t.epoch = _
            rw [after]; unfold Placed.after; rw [none_]; rfl
          · have epoch : t.epoch = s.vars := by
              rw [after]; unfold Placed.after
              have : (o.outside.open_ s).isEmpty = false := by simpa using none_
              simp only [this]; rfl
            refine .inr ⟨?_,?_⟩
            · change t.twrites ≠ []
              rw [twrites]
              intro e
              refine none_ ?_
              unfold Outside.open_
              rw [e]
              split <;> rfl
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
        · change Sound.supply (Val.world _ t.outer).ledger.balance < _
          rw [outer,world]; exact Nat.lt_of_le_of_lt ans.ether h.ether_here
        · change (Val.world _ t.outer).ledger.state.timestamp = _
          rw [outer,world,ag.base,ans.calm.time]; exact links.time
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
        rw [h.at_.grow]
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
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨st,mem⟩,_⟩,_⟩,_⟩,logs⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := before
      rw [stack] at st
      have links := h.at_.links
      have word : (Crafted.answer ρ s q w).var s.vars = w := ite_eq_left rfl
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
      refine .make (t := s.pay cost (k.after v r)) (x := k.sent v) (hot := false) (hs := hs) top creates rfl
        (List.all_eq_true.mp within.2 _ List.mem_cons_self) rfl rfl rfl ⟨k.init,k.known,?_⟩ ⟨?_,?_,?_⟩ ?_ ?_ ag ?_
        ⟨_,by rw [done.cpu]; exact congrArg (· :: _) word.symm⟩ world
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
          at'.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,?_,?_,?_,nofun,?_,
          (ag.kept ok.1 h.kept).grow rfl ⟨[],rfl⟩,?_,?_,?_,h.bound,loops,?_,h.pays.agree ag⟩
        · rw [ag.frame,same,used]
          change ρ.frame.gas + _ ≤ q.env.gas + (s.cost+cost) + _
          omega
        · rw [ag.frame]; omega
        · change s.cost+cost ≤ max s.need (s.cost+cost); omega
        · change s.vars < s.vars+2; omega
        · change Sized ((Crafted.answer ρ s q w).world s.vars)
          rw [world]; exact Open.top_sized top h.sized_here
        · change Sound.supply ((Crafted.answer ρ s q w).world s.vars).ledger.balance < _
          rw [world,spent]; exact h.ether_here
        · change ((Crafted.answer ρ s q w).world s.vars).ledger.state.timestamp = _
          rw [world,ag.base,done.calm.time]; exact links.time
        · exact List.all_eq_true.mp within.2
    · -- an ordinary instruction
      rename_i cost guard t
      split at run <;> try contradiction
      next wide =>
      obtain ⟨paid,floor,cpu,k,go,pos',le,leg,at'⟩ := sound
      obtain ⟨σ,ag,wf',path',pos'',mono,cost_,need_,same,kept⟩ :=
        tidy_step (s := s.charge cost guard t) wf path pos
      have more := (symStep_go act).1
      have kept := kept (h.kept.grow (t := s.charge cost guard t) more.epoch more.brief)
      have keeps := tidy_same (s := s.charge cost guard t)
      have ⟨first,fuel⟩ := symStep_go act
      have first : Same s (s.charge cost guard t).tidy :=
        Same.trans (t := s.charge cost guard t) ⟨first.sent,first.outer,first.epoch,first.brief⟩ keeps.1
      have fuel : (s.charge cost guard t).tidy.fuel = s.fuel := keeps.2.trans fuel
      generalize (s.charge cost guard t).tidy = u at run path' pos'' mono cost_ need_ same first fuel kept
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
            rcases symStep_remote byte (by simp [e]) with ⟨_,x⟩ | ⟨_,_,x⟩ <;> rw [act] at x <;> contradiction
        · refine ⟨⟨n,_,run,sub⟩,wf',path',pos'',same _ at',?_,?_,?_,?_,?_,?_,?_,?_,?_,h.bound,loops,
            fun x m => Sent.within_more (h.sents x (first.sent ▸ m)) mono,h.pays.agree ag⟩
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
          · rw [first.outer,ag.world _ h.outer]; exact h.ether
          · rw [first.outer,ag.world _ h.outer,ag.base]; exact h.time

omit H in
theorem hash_byte {b : EVM.Bytes} (h : Storage.question p = some b) :
    ((image p)[p.cpu.pc]?.getD 0).toNat = 0x20 := by
  unfold Storage.question at h
  split at h
  · assumption
  · contradiction

/-- A hash that the frame cannot pay for need not be known. -/
theorem Stage.hashes (img : c.For (image p)) {b : EVM.Bytes} (q : Storage.question p = some b)
    (h : Stage c K U all ρ s p hot hs) (none_ : (if hot then none else c.cutAt s.pc) = none) :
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
    rcases symStep_sha3 byte tag with ⟨_,e⟩ | ⟨off,k,r,o,w,args,t,st,ho,hk,e,top⟩ <;> rw [e] at run
    · contradiction
    dsimp only at run
    split at run <;> try contradiction
    next wide =>
    have stk : p.cpu.stack = off.den ρ :: k.den ρ :: r.map (W.den ρ) := by rw [h.at_.stack,st]; rfl
    have act := step_sha3 (by unfold opcode; rw [here]; exact tag) stk
    rw [num_den (ρ := ρ) ho,num_den (ρ := ρ) hk,h.at_.grow,advance] at act
    split at act
    · next low =>
      refine .inl ⟨act,?_⟩
      obtain ⟨σ,ag,wf',path',pos',mono,_,need_,_⟩ :=
        tidy_step (s := s.charge (30+6*words w+grow s o w) 0 t) wf path pos
      have ⟨loops,equal⟩ := h.loops.agree ag
      have cap := equal ▸ reach run sub wf' path' pos' h.bound (loops.more mono) (h.pays.agree ag)
      have need_ : (s.charge (30+6*words w+grow s o w) 0 t).tidy.need = max s.need (s.cost+max _ 0) := need_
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
    | none => (v.result = .refused ∧ σ.var x.id = 0) ∨ ∃ t b, v.result = .called t b ∧
      σ.var x.id = (if b.exit.success then 1 else 0) ∧ σ.reply x.id = World.Calls.data b.exit ∧
      σ.var (x.id+1) = ((resume t b).journal.ledger.code t.child.codeAt).length
    | some _ => ∃ q rest, v.result = .created q ∧ q.cpu.stack = σ.var x.id :: rest
  shut : x.during = [] → ∀ t b, v.result = .called t b → P.At asked (account me t.entry) (.busy none) ∨
    (t.child.readOnly = true ∧ P.At asked (account me t.entry) φ)
  /-- Others see the tables `u` and leave those that the valuation gives. -/
  window : x.during ≠ [] → ∃ q u k, Follows flow (pre.map (·.heard σ)) (.call q (some ⟨u,x.during⟩) k) ∧
    (∀ t b, v.result = .called t b → P.At asked (account me t.entry) (.busy (some ⟨u,x.during⟩))) ∧
    P.Moves me (blockTime σ.base) (some x.during) u (σ.state x.id) ∧
    P.At asked (account me v.after) (.busy (some ⟨σ.state x.id,x.during⟩))

inductive Tells (P : Package) (asked : List EVM.Bytes) (me : Address) (φ : Phase) (flow : Spec.Flow) (σ : Val) :
    List Sent → List Sent → List Talk → Prop
  | nil {pre : List Sent} : Tells P asked me φ flow σ pre [] []
  | cons {pre : List Sent} {x : Sent} {v : Talk} {xs : List Sent} {vs : List Talk}
      (head : Told P asked me φ flow σ pre x v) (tail : Tells P asked me φ flow σ (pre ++ [x]) xs vs) :
      Tells P asked me φ flow σ pre (x :: xs) (v :: vs)

theorem Agree.told {n : Nat} (a : Agree n ρ σ) {pre : List Sent} {x : Sent} {v : Talk}
    (before : ∀ y ∈ pre, y.within n = true) (ok : x.within n = true)
    (h : Told P asked me φ flow ρ pre x v) : Told P asked me φ flow σ pre x v := by
  simp only [Sent.within,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨lt,target⟩,value⟩,data⟩,_⟩ := ok
  refine ⟨?_,?_,h.shut,?_⟩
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
  | cons head _ ih =>
    refine .cons (a.told before (ok _ List.mem_cons_self) head) (ih (fun y m => ?_) fun x m => ok x (List.mem_cons_of_mem _ m))
    rcases List.mem_append.mp m with m | m
    · exact before y m
    · rw [List.mem_singleton.mp m]; exact ok _ List.mem_cons_self

/-- One more call that the specification knows. -/
theorem Past.next {x : Sent} (ag : Agree s.vars ρ σ) (sents : ∀ y ∈ s.sent, y.within s.vars = true)
    (past : Past P ρ flow s.sent) (same : σ.asked = asked) (owner : σ.frame.owner = me)
    (window : x.during ≠ [] → ∃ q u k, Follows flow (s.sent.reverse.map (·.heard ρ)) (.call q (some ⟨u,x.during⟩) k) ∧
      Abi.sent q = some (x.asks σ))
    (made : x.during ≠ [] → x.made = none)
    (back : x.during ≠ [] → P.At asked (account me (σ.world x.id)) (.busy (some ⟨σ.state x.id,x.during⟩))) :
    Past P σ flow (x :: s.sent) := by
  refine ⟨ag.past sents past,fun some_ => ?_⟩
  obtain ⟨_,_,stands,valid⟩ := (back some_).phase
  obtain ⟨q,u,k,follows,sends⟩ := window some_
  refine ⟨?_,valid,k (σ.state x.id) ((x.heard σ).reply q),?_⟩
  · rw [same]; unfold Val.store; rw [owner]; exact stands
  · rw [List.reverse_cons,List.map_append,ag.heard_all fun y m => sents y (List.mem_reverse.mp m)]
    exact follows.append (.window (x := x.heard σ) some_ rfl (Heard.meets (made some_) sends) (.nil _))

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

/-- Where the executor is after a part of a path. -/
structure Arrives (P : Package) (asked : List EVM.Bytes) (me : Address) (φ : Phase) (flow : Spec.Flow) (c : Code)
    (K U : Nat) (all : List Leaf) (ρ : Val) (s : Sym) (vs : List Talk) (r : Process) : Prop where
  now : ∃ m σ t hot hs new, Agree m ρ σ ∧ s.told m ∧
    Stage c K (U + (vs.map Talk.used).sum) all σ t r hot hs ∧ t.sent = new.reverse ++ s.sent ∧
    Tells P asked me φ flow σ s.sent.reverse new vs ∧ Past P σ flow t.sent ∧ ∀ own k, Alone me (σ.world t.outer) k own →
      Threads me (ρ.world s.outer) vs (logged σ new ++ own) k
  fed : Fed (ρ.frame.gas - U) K vs

omit H in
theorem Sym.told.both {m n : Nat} (a : s.told m) (b : s.told n) : s.told (min m n) := by
  rcases Nat.le_total m n with h | h
  · rwa [Nat.min_eq_left h]
  · rwa [Nat.min_eq_right h]

omit H in
theorem Same.told {m : Nat} (same : Same s t) (h : t.told m) : s.told m :=
  ⟨same.outer ▸ h.1,fun x mem => h.2 x (same.sent ▸ mem)⟩

/-- A step without a talk in front of a path. -/
theorem Arrives.first {m : Nat} {vs : List Talk} {r : Process} (ag : Agree m ρ σ) (told : s.told m) (same : Same s t)
    (h : Arrives P asked me φ flow c K U all σ t vs r) : Arrives P asked me φ flow c K U all ρ s vs r := by
  obtain ⟨⟨n,τ,u,hot,hs,new,ag',told',stage,sent,tells,past,threads⟩,fed⟩ := h
  refine ⟨⟨min m n,τ,u,hot,hs,new,(ag.mono (Nat.min_le_left _ _) (Nat.lt_min.mpr ⟨ag.pos,ag'.pos⟩)).trans ag' (Nat.min_le_right _ _),
    told.both (same.told told'),stage,by rw [sent,same.sent],same.sent ▸ tells,past,?_⟩,by rw [← ag.frame]; exact fed⟩
  rw [← ag.world _ told.1,← same.outer]
  exact threads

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
theorem Arrives.talk {x : Sent} {v : Talk} {vs : List Talk} {r : Process}
    (told : Told P asked me φ flow σ s.sent.reverse x v) (sent : t.sent = x :: s.sent)
    (agree : Agree s.vars ρ σ) (known : s.told s.vars) (outer : t.outer = s.vars)
    (alone : Alone me (ρ.world s.outer) v.parent.journal (x.logs.reverse.map (SLog.den σ)))
    (after : v.after.ledger = (σ.world t.outer).ledger)
    (share : match v.result with
      | .refused => True
      | _ => ρ.frame.gas - U - K - (ρ.frame.gas - U - K)/64 ≤ v.given)
    (h : Arrives P asked me φ flow c K (U + v.used) all σ t vs r) : Arrives P asked me φ flow c K U all ρ s (v :: vs) r := by
  obtain ⟨⟨n,τ,u,hot,hs,new,ag,told',stage,sent',tells,past,threads⟩,fed⟩ := h
  have scope : x.within n = true := told'.2 x (by rw [sent]; exact List.mem_cons_self)
  have more : s.vars ≤ n := Nat.le_of_lt (outer ▸ told'.1)
  refine ⟨⟨s.vars,τ,u,hot,hs,x :: new,agree.trans ag more,known,?_,?_,
    .cons (ag.told (fun y m => Sent.within_more (known.2 y (List.mem_reverse.mp m)) more) scope told)
      (by rw [sent,List.reverse_cons] at tells; exact tells),past,?_⟩,share,?_⟩
  · rw [List.map_cons,List.sum_cons,← Nat.add_assoc]; exact stage
  · rw [sent',sent,List.reverse_cons,List.append_assoc]; rfl
  · intro own k a
    unfold logged
    rw [List.flatMap_cons,ag.logged scope,List.append_assoc]
    exact .call alone (Threads.same after (threads own k a))
  · rw [Nat.sub_sub,← agree.frame]; exact fed

/-- The code and the scene of a frame. -/
structure Setting (P : Package) (asked : List EVM.Bytes) (me : Address) (φ : Phase) (c : Code) (ρ : Val) : Prop
    extends Scene P asked me φ ρ where
  asks : ρ.asked = asked
  img : c.For P.runtime
  known : c.outside = some ⟨P.guard,P.windows,P.children⟩
  kids : ∀ x ∈ P.children, Quiet x.2

theorem Setting.agree {n : Nat} (h : Setting P asked me φ c ρ) (a : Agree n ρ σ) : Setting P asked me φ c σ :=
  ⟨h.toScene.agree a,a.asked.trans h.asks,h.img,h.known,h.kids⟩

theorem Setting.image (h : Setting P asked me φ c ρ) (at_ : At ρ s p) : c.For (Execution.image p) := by
  have e : Execution.image p = P.runtime := by
    have body := at_.links.body
    unfold Execution.image
    have own : p.env.codeAt = ρ.frame.codeAt := by rw [at_.env]
    rw [own,body,h.body]
    exact h.at_.code
  rw [e]; exact h.img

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
    Answer me ms p T {b with observed := o} := ⟨h.gas,h.size,h.calm,h.peer,h.sized,h.ether⟩

/-- The executor follows every path of the frame. -/
theorem follow {vs : List Talk} {r : Process} (path : Open.Path asked p vs r) (h : Stage c K U all ρ s p hot hs)
    (at_ : Setting P asked me φ c ρ) (shown : Shown P flow all ρ) (past : Past P ρ flow s.sent)
    (fair : Fairly me (P.rules asked me) vs) : Arrives P asked me φ flow c K U all ρ s vs r := by
  induction path generalizing ρ s U hot hs with
  | here p => exact ⟨⟨_,ρ,s,hot,hs,[],.refl h.pos ρ,⟨h.outer,h.sents⟩,h,rfl,.nil,past,fun _ _ a => .last a⟩,trivial⟩
  | @next p q r vs act asks rest ih =>
    obtain ⟨m,ρ',s',hot,hs,ag₀,told₀,same₀,none_,h⟩ := h.land
    refine .first ag₀ told₀ same₀ ?_
    have at_ := at_.agree ag₀
    have shown := shown.agree ag₀
    have past : Past P ρ' flow s'.sent := same₀.sent ▸ ag₀.past told₀.2 past
    clear ag₀ told₀ same₀
    generalize ρ' = ρ at *
    generalize s' = s at *
    have turn := h.turn at_.toScene at_.known at_.kids (at_.image h.at_) (by rw [at_.asks]; exact asked_here asks) at_.asks
      shown past none_
    cases turn with
    | short e => rw [e] at act; contradiction
    | @make σ t x q' name _ _ e creates sent scope outer made alone makes keep share logs ag stage word world =>
      rw [e] at act
      cases act
      have note : Open.note p q = [⟨p,.created q⟩] := by unfold Open.note; rw [ite_eq_left creates]
      rw [note] at fair ⊢
      have at' := at_.agree ag
      have past' : Past P σ flow t.sent := by
        rw [sent]
        exact .next ag h.sents past at'.asks at'.owner (fun some_ => absurd alone some_) (fun some_ => absurd alone some_)
          fun some_ => absurd alone some_
      have arr := ih (U := U + (Talk.mk p (.created q)).used) stage at' (shown.agree ag) past'
        fun v mem => fair v (List.mem_cons_of_mem _ mem)
      refine .talk ⟨?_,?_,nofun,fun some_ => absurd alone some_⟩ sent ag ⟨h.outer,h.sents⟩ outer (by rw [keep.2.2]; exact logs) ?_ share arr
      · rw [made]; dsimp only; rw [keep.1,keep.2.1]; exact makes
      · obtain ⟨rest,top⟩ := word
        rw [made]; exact ⟨q,rest,rfl,top⟩
      · rw [outer,world]; rfl
    | stop _ _ _ _ _ e => rw [Sound.step_known (by rw [e]; nofun),e] at act; contradiction
    | @go σ t q' _ _ e plain ag same stage =>
      rw [Sound.step_known (by rw [e]; nofun),e] at act
      cases act
      have note : Open.note p q = [] := by
        unfold Open.note
        rw [ite_eq_right (fun c => by rw [Sound.step_create c] at e; contradiction)]
        split
        · next r e => exact absurd e (plain r)
        · rfl
      rw [note] at fair ⊢
      exact (ih stage (at_.agree ag) (shown.agree ag) (by rw [same.sent]; exact ag.past h.sents past) fair).first ag ⟨h.outer,h.sents⟩ same
    | @call t x m _ _ e sent made scope id vars outer plain owner target asks' keep phase share logs after =>
      rcases e with e | ⟨b,eb,e,refused⟩
      · rw [Sound.step_known (by rw [e]; nofun),e] at act; contradiction
      rw [Sound.step_known (by rw [e]; nofun),e] at act
      cases act
      have note : Open.note p (finishCall (ticket p m) b) = [⟨p,.refused⟩] := by
        unfold Open.note
        rw [ite_eq_right (fun c => by rw [Sound.step_create c] at e; contradiction),refused]
      rw [note] at fair ⊢
      have ans : Answer me x.during p (ticket p m) b := by
        subst eb
        refine .failed h.sized_here (Nat.le_refl _) (fun some_ => ?_) (Nat.two_pow_pos 256) rfl
        rcases phase with ⟨none_,_⟩ | ⟨_,_,_,_,_,_,here⟩
        · exact absurd none_ some_
        · exact here.words
      obtain ⟨u,back⟩ : ∃ u, x.during ≠ [] → ∃ q k, Follows flow (s.sent.reverse.map (·.heard ρ))
          (.call q (some ⟨u,x.during⟩) k) ∧ Abi.sent q = some (x.asks ρ) ∧
          P.At asked (account me p.journal) (.busy (some ⟨u,x.during⟩)) := by
        rcases phase with ⟨none_,_⟩ | ⟨_,q,u,k,rest⟩
        · exact ⟨fun _ _ => 0,fun some_ => absurd none_ some_⟩
        · exact ⟨u,fun _ => ⟨q,k,rest⟩⟩
      obtain ⟨σ,ag,state,stage,ok,reply,size,world⟩ := after b u ans
      have at' := at_.agree ag
      have past' : Past P σ flow t.sent := by
        rw [sent]
        refine .next ag h.sents past at'.asks at'.owner (fun some_ => ?_) (fun _ => made) fun some_ => ?_
        · obtain ⟨q,k,follows,sends,_⟩ := back some_
          exact ⟨q,u,k,follows,by rw [(keep σ ag).1]; exact sends⟩
        · obtain ⟨_,_,_,_,here⟩ := back some_
          rw [state,id,world,eb]; exact here
      have arr := ih (U := U + ((ticket p m).child.gas - b.gasLeft)) stage at' (shown.agree ag) past'
        fun v mem => fair v (List.mem_cons_of_mem _ mem)
      refine .talk ⟨by rw [made,(keep σ ag).1]; exact asks' _,by rw [made]; exact .inl ⟨rfl,by rw [ok,eb]; rfl⟩,nofun,fun some_ => ?_⟩ sent ag ⟨h.outer,h.sents⟩ outer
        (by rw [(keep σ ag).2]; exact logs) ?_ trivial ?_
      · obtain ⟨q,k,follows,sends,here⟩ := back some_
        refine ⟨q,u,k,?_,nofun,by rw [state]; exact .refl _ _,by rw [state]; exact here⟩
        rw [ag.heard_all fun y m => h.sents y (List.mem_reverse.mp m)]; exact follows
      · rw [outer,world,eb]; rfl
      · have : U + ((ticket p m).child.gas - b.gasLeft) = U + (Talk.mk p .refused).used := by
          rw [eb]
          change _ + ((ticket p m).child.gas - (ticket p m).child.gas) = U + 0
          rw [Nat.sub_self]
        rw [← this]; exact arr
  | @call p r T b vs act rest ih =>
    have e := Sound.top_enter act
    obtain ⟨m,ρ',s',hot,hs,ag₀,told₀,same₀,none_,h⟩ := h.land
    refine .first ag₀ told₀ same₀ ?_
    have at_ := at_.agree ag₀
    have shown := shown.agree ag₀
    have past : Past P ρ' flow s'.sent := same₀.sent ▸ ag₀.past told₀.2 past
    clear ag₀ told₀ same₀
    generalize ρ' = ρ at *
    generalize s' = s at *
    have turn := h.turn at_.toScene at_.known at_.kids (at_.image h.at_) (by rw [question_enter e]; nofun) at_.asks shown
      past none_
    cases turn with
    | short x => rw [act] at x; contradiction
    | make x => rw [act] at x; contradiction
    | stop _ _ _ _ _ x => rw [e] at x; contradiction
    | go x => rw [e] at x; contradiction
    | @call t x m _ _ e' sent made scope id vars outer plain owner target asks' keep phase share logs after =>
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
      have ans : Answer me x.during p (ticket p m) b := by
        rcases phase with ⟨none_,x | ⟨ro,x⟩⟩ | ⟨some_,_,_,_,_,_,x⟩
        · exact .fair h.sized_here tick fair₁ (entry_at.mpr x) e fun _ => .inl rfl
        · exact .fair h.sized_here tick fair₁ (entry_at.mpr x) e fun _ => .inr ro
        · exact .fair h.sized_here tick fair₁ (entry_at.mpr x) e fun none_ => absurd none_ some_
      obtain ⟨u,back⟩ : ∃ u, x.during ≠ [] → ∃ q w k, Follows flow (s.sent.reverse.map (·.heard ρ))
          (.call q (some ⟨w,x.during⟩) k) ∧ Abi.sent q = some (x.asks ρ) ∧
          P.At asked (account me p.journal) (.busy (some ⟨w,x.during⟩)) ∧
          P.Moves me (blockTime p.journal) (some x.during) w u ∧
          P.At asked (account me (resume (ticket p m) b).journal) (.busy (some ⟨u,x.during⟩)) := by
        rcases phase with ⟨none_,_⟩ | ⟨_,q,w,k,follows,sends,here⟩
        · exact ⟨fun _ _ => 0,fun some_ => absurd none_ some_⟩
        · obtain ⟨u,moves,back⟩ := window_back tick here fair₁
          exact ⟨u,fun _ => ⟨q,w,k,follows,sends,here,moves,back⟩⟩
      obtain ⟨σ,ag,state,stage,ok,reply,size,world⟩ := after _ u (ans.observed
        (⟨m.kind,(ticket p m).child,b.exit,b.gasLeft⟩ :: b.observed))
      have at' := at_.agree ag
      have past' : Past P σ flow t.sent := by
        rw [sent]
        refine .next ag h.sents past at'.asks at'.owner (fun some_ => ?_) (fun _ => made) fun some_ => ?_
        · obtain ⟨q,w,k,follows,sends,_⟩ := back some_
          exact ⟨q,w,k,follows,by rw [(keep σ ag).1]; exact sends⟩
        · obtain ⟨_,_,_,_,_,_,_,here⟩ := back some_
          rw [state,id,world]; exact here
      have arr := ih (U := U + ((ticket p m).child.gas - b.gasLeft)) stage at' (shown.agree ag) past'
        fun v mem => fair v (List.mem_cons_of_mem _ mem)
      refine .talk ⟨by rw [made,(keep σ ag).1]; exact asks' _,by rw [made]; exact .inr ⟨_,_,rfl,ok,reply,by rw [size,target]; rfl⟩,?_,fun some_ => ?_⟩ sent ag
        ⟨h.outer,h.sents⟩ outer (by rw [(keep σ ag).2]; exact logs) ?_ share arr
      · intro none_ t b e
        cases e
        rcases phase with ⟨_,x | ⟨ro,x⟩⟩ | ⟨some_,_⟩
        · exact .inl (entry_at.mpr x)
        · exact .inr ⟨ro,entry_at.mpr x⟩
        · exact absurd none_ some_
      · obtain ⟨q,w,k,follows,sends,here,moves,later⟩ := back some_
        refine ⟨q,w,k,?_,fun t b e => ?_,by rw [state,ag.base,← time]; exact moves,by rw [state]; exact later⟩
        · rw [ag.heard_all fun y m => h.sents y (List.mem_reverse.mp m)]; exact follows
        · cases e; exact entry_at.mpr here
      · rw [outer,world]; rfl

end

end Hence.Core.Exec
