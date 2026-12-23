import Hence.Core.Exec.Entry
import Hence.Core.Sound.Open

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
    try dsimp only at h
    repeat' first
      | contradiction
      | (cases h; exact ⟨⟨⟨rfl,rfl,rfl⟩,rfl⟩,by decide,by decide,by decide⟩)
      | split at h

/-- What an ordinary instruction leaves alone. -/
theorem symStep_go {cost guard : Nat} (h : symStep c s = .go cost guard t) : Same s t ∧ t.fuel = s.fuel := by
  unfold symStep at h
  split at h
  · contradiction
  dsimp only at h
  repeat' first
    | contradiction
    | (cases h; exact ⟨⟨rfl,rfl,rfl⟩,rfl⟩)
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
        match Mem.toArgs (k/32) (s.mem.slice o k) with
        | some args =>
          .go (30+6*words k+grow s o k) 0
            {s.step (.hash args :: r) with mem := s.mem.extend o k, asks := args :: s.asks}
        | none => .stuck "hash of partial words"
      | _, _ => .stuck "symbolic hash range" from rfl]
    split
    · next o k ho hk =>
      split
      · next args _ => exact .inr ⟨off,n,r,o,k,args,_,rfl,ho,hk,rfl,rfl⟩
      · exact .inl ⟨_,rfl⟩
    · exact .inl ⟨_,rfl⟩

theorem Same.trans {u : Sym} (a : Same s t) (b : Same t u) : Same s u :=
  ⟨b.sent.trans a.sent,b.outer.trans a.outer,b.epoch.trans a.epoch⟩

theorem tidy_same : Same s s.tidy ∧ s.tidy.fuel = s.fuel := by
  have a : Same s s.settle ∧ s.settle.fuel = s.fuel := by unfold Sym.settle; split <;> exact ⟨⟨rfl,rfl,rfl⟩,rfl⟩
  have b (s : Sym) : Same s s.label ∧ s.label.fuel = s.fuel := by
    unfold Sym.label
    split
    · split <;> exact ⟨⟨rfl,rfl,rfl⟩,rfl⟩
    · exact ⟨⟨rfl,rfl,rfl⟩,rfl⟩
  exact ⟨a.1.trans (b _).1,(b _).2.trans a.2⟩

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
    (shut : (Outside.mk P.guard P.windows).shut s = true) : P.At asked (account me p.journal) (.busy none) := by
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
theorem still_phase (sc : Scene P asked me φ ρ) (at_ : At ρ s p) (first : s.epoch = 0)
    (still : s.still = true) : P.At asked (account me p.journal) φ := by
  have l := at_.links
  have own := sc.owner
  subst own
  simp only [Sym.still,Bool.and_eq_true,List.isEmpty_iff] at still
  refine at_same sc.at_ ?_ ?_ ?_
  · have := l.body
    rwa [sc.body] at this
  · have := l.store
    rw [still.1,first] at this
    exact this
  · have := l.tstore
    rw [still.2,first] at this
    exact this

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
structure Answer (me : Address) (p : Process) (T : Call) (b : Outcome) : Prop where
  gas : b.gasLeft ≤ T.child.gas
  size : (World.Calls.data b.exit).length < modulus
  calm : Calm me p.journal (finishCall T b).journal
  peer : (finishCall T b).journal.warm T.msg.target = true
  sized : Sized (finishCall T b).journal

omit H in
theorem Answer.failed {m : Message} {b : Outcome} (sized : Sized p.journal) (gas : b.gasLeft ≤ (ticket p m).child.gas)
    (size : (World.Calls.data b.exit).length < modulus) (no : b.exit.success = false) :
    Answer me p (ticket p m) b := by
  have j : (finishCall (ticket p m) b).journal = p.journal.touch m.target := by
    rw [finish_journal,no]; rfl
  refine ⟨gas,size,?_,?_,?_⟩ <;> rw [j]
  · exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ h => h⟩
  · change (m.target == m.target || _) = true; simp
  · exact sized

/-- Whoever was called, the answer is one that the certificate covers. -/
theorem Answer.fair {m : Message} {b : Outcome} (sized : Sized p.journal) (tick : P.Ticks (blockTime p.journal))
    (fair : Fair me (P.rules asked me) (ticket p m) b) (at_ : P.At asked (account me (ticket p m).entry) χ)
    (how : χ = .busy none ∨ (ticket p m).child.readOnly = true) : Answer me p (ticket p m) b := by
  cases ok : b.exit.success with
  | false => exact .failed sized fair.gas fair.size ok
  | true =>
  have j : (finishCall (ticket p m) b).journal = {b.pending with depth := p.journal.depth} := by
    rw [finish_journal,ok]; rfl
  have entry : (ticket p m).entry.ledger.state = p.journal.ledger.state ∧
      (ticket p m).entry.ledger.code = p.journal.ledger.code := ⟨transfer_state.1,transfer_state.2.1⟩
  have inv : (P.rules asked me).Inv (account me (ticket p m).entry) :=
    ⟨by change P.Ticks (blockTime (ticket p m).entry); unfold blockTime; rw [entry.1]; exact tick,χ,at_⟩
  obtain ⟨⟨_,ψ,after⟩,brief,time,phases⟩ := fair.keeps inv
  obtain ⟨_,_,_,shut⟩ := phases χ at_
  have store : (account me b.pending).storage = (account me (ticket p m).entry).storage := by
    rcases how with e | ro
    · exact shut e
    · rw [fair.static ro]
  refine ⟨fair.gas,fair.size,?_,?_,?_⟩ <;> rw [j]
  · refine ⟨?_,?_,?_,?_,rfl,?_⟩
    · exact after.code.trans (at_.code.symm.trans (congrFun entry.2 me))
    · exact store.trans (by change (ticket p m).entry.ledger.state.current me = _; rw [entry.1])
    · exact brief.trans (by change (ticket p m).entry.ledger.state.transient me = _; rw [entry.1])
    · refine Fin.ext (time.trans ?_)
      change (ticket p m).entry.ledger.state.timestamp.val = _; rw [entry.1]
    · exact fair.warm.slots me
  · exact fair.warm.accounts _ (show (m.target == m.target || _) = true by simp)
  · exact fair.sized

/-! ### One instruction -/

/-- The executor stands at `s` and the machine at `p`. `K` is the claimed gas
and `U` what other contracts have used so far. -/
structure Stage (c : Code) (K U : Nat) (ρ : Val) (s : Sym) (p : Process) (ls : List Leaf) : Prop where
  run : ∃ n, exec c n s = .ok ls
  wf : ρ.WF
  path : s.holds ρ
  pos : 0 < s.vars
  at_ : At ρ s p
  gas : ρ.frame.gas ≤ p.env.gas + s.cost + U
  most : p.env.gas ≤ ρ.frame.gas
  need : s.cost ≤ s.need
  fuel : ∀ i, s.fuel = some i → i < s.vars ∧ p.env.gas ≤ ρ.var i
  outer : s.outer < s.vars
  first : s.epoch = 0
  sized : Sized (ρ.world s.outer)
  time : (ρ.world s.outer).ledger.state.timestamp = ρ.base.ledger.state.timestamp
  bound : ∀ l ∈ ls, l.Void ∨ l.state.need ≤ K

/-- Every state on the way is as cheap as the claim says. -/
theorem reach {n K : Nat} (run : exec c n s = .ok ls) (wf : ρ.WF) (path : s.holds ρ) (pos : 0 < s.vars)
    (bound : ∀ l ∈ ls, l.Void ∨ l.state.need ≤ K) : s.need ≤ K := by
  obtain ⟨σ,_,wf,l,mem,ok,le⟩ := exec_leaf run wf path pos
  exact Nat.le_trans le ((bound l mem).resolve_left fun v => v σ wf ok)

variable {K U : Nat}

theorem Stage.sized_here (h : Stage c K U ρ s p ls) : Sized p.journal := by
  intro a; rw [h.at_.links.code]; exact h.sized a

/-- What the talk with the entry `x` was about. -/
def Sent.asks (σ : Val) (x : Sent) : World.Kind × Nat × EVM.Bytes :=
  (if x.static then .staticCall else .call (x.value.den σ),x.target.den σ % 2^160,x.data.den σ)

/-- What may happen next. -/
inductive Turn (P : Package) (asked : List EVM.Bytes) (me : Address) (φ : Phase) (c : Code) (K U : Nat)
    (ρ : Val) (s : Sym) (p : Process) (ls : List Leaf) : Prop
  | short (act : step p = .halt .exception 0) (low : ρ.frame.gas < K + U)
  | stop {σ : Val} {l : Leaf} {left : Nat} (agree : Agree s.vars ρ σ) (mem : l ∈ ls) (wf : σ.WF)
      (path : l.state.holds σ) (here : At σ l.state p) (same : Same s l.state)
      (act : step p = .halt (l.kind.exit (l.data.den σ)) left)
  | go {σ : Val} {t : Sym} {q : Process} {ls' : List Leaf} (act : step p = .next q)
      (plain : ∀ r, beginCall p ≠ .refused r) (agree : Agree s.vars ρ σ) (more : s.vars ≤ t.vars)
      (sub : ∀ l ∈ ls', l ∈ ls) (same : Same s t) (stage : Stage c K U σ t q ls')
  | call {t : Sym} {x : Sent} {m : Message} {ls' : List Leaf}
      (act : step p = .enter (ticket p m) ∨ ∃ b, b = ⟨(ticket p m).suspended.journal,.refused,(ticket p m).child.gas,[]⟩ ∧
        step p = .next (finishCall (ticket p m) b) ∧ beginCall p = .refused (finishCall (ticket p m) b))
      (sent : t.sent = x :: s.sent) (scope : x.within t.vars = true) (id : x.id = s.vars) (vars : t.vars = s.vars+2)
      (outer : t.outer = s.vars) (sub : ∀ l ∈ ls', l ∈ ls)
      (kind : (ticket p m).child.owner = (ticket p m).child.codeAt)
      (target : (ticket p m).child.codeAt = m.target)
      (asks : ∀ e, (Talk.mk p e).asks = some (x.asks ρ))
      (keep : ∀ σ, Agree s.vars ρ σ → x.asks σ = x.asks ρ ∧
        x.logs.reverse.map (SLog.den σ) = x.logs.reverse.map (SLog.den ρ))
      (phase : P.At asked (account me (ticket p m).entry) (.busy none) ∨
        ((ticket p m).child.readOnly = true ∧ P.At asked (account me (ticket p m).entry) φ))
      (share : ρ.frame.gas - U - K - (ρ.frame.gas - U - K)/64 ≤ (ticket p m).child.gas)
      (logs : Alone me (ρ.world s.outer) p.journal (x.logs.reverse.map (SLog.den ρ)))
      (after : ∀ b, Answer me p (ticket p m) b → ∃ σ, Agree s.vars ρ σ ∧
        Stage c K (U + ((ticket p m).child.gas - b.gasLeft)) σ t (finishCall (ticket p m) b) ls' ∧
        σ.var x.id = (if b.exit.success then 1 else 0) ∧ σ.reply x.id = World.Calls.data b.exit ∧
        σ.var (x.id+1) = ((finishCall (ticket p m) b).journal.ledger.code m.target).length ∧
        σ.world s.vars = (finishCall (ticket p m) b).journal) :
      Turn P asked me φ c K U ρ s p ls

theorem Turn.back {f : Fact} (h : Turn P asked me φ c K U ρ (s.assume f) p ls) {ls' : List Leaf}
    (sub : ∀ l ∈ ls, l ∈ ls') : Turn P asked me φ c K U ρ s p ls' := by
  cases h with
  | short a b => exact .short a b
  | stop a b d e f g h => exact .stop a (sub _ b) d e f ⟨g.sent,g.outer,g.epoch⟩ h
  | go a b d e f g h => exact .go a b d e (fun l m => sub l (f l m)) ⟨g.sent,g.outer,g.epoch⟩ h
  | call a b d e f g h i j k l m n o q =>
    exact .call a b d e f g (fun l m => sub l (h l m)) i j k l m n o q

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

set_option maxHeartbeats 1600000 in
/-- Every instruction of the machine is a turn of the executor. -/
theorem Stage.turn (sc : Scene P asked me φ ρ)
    (known : c.outside = some ⟨P.guard,P.windows⟩) (img : c.For (image p))
    (asks : ∀ b, Storage.question p = some b → b ∈ ρ.asked) (h : Stage c K U ρ s p ls) :
    Turn P asked me φ c K U ρ s p ls := by
  obtain ⟨n,run⟩ := h.run
  induction n generalizing s ls with
  | zero => contradiction
  | succ n ih =>
    have wf := h.wf
    have path := h.path
    have pos := h.pos
    have gas := h.gas
    have most := h.most
    have cap := reach run wf path pos h.bound
    have sound := step_sound h.at_ wf path asks img
    rw [exec] at run
    split at run <;> rename_i act <;> rw [act] at sound
    · contradiction
    · -- the end
      rename_i cost k data
      cases run
      have cap : max s.need (s.cost+cost) ≤ K := (h.bound _ (List.mem_singleton_self _)).resolve_left
        fun v => v ρ wf path
      have ends (left : Nat) (e : step p = .halt (k.exit (data.den ρ)) left) :
          Turn P asked me φ c K U ρ s p
            [⟨{s with cost := s.cost+cost, need := max s.need (s.cost+cost)},k,data⟩] :=
        .stop (.refl pos ρ) (List.mem_singleton_self _) wf path
          (h.at_.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ⟨rfl,rfl,rfl⟩ e
      by_cases ne : k = .fault
      · subst ne; exact ends 0 sound
      have ⟨paid,le,stop⟩ : ∃ d, d ≤ cost ∧ step p = if p.env.gas < d then .halt .exception 0
          else .halt (k.exit (data.den ρ)) (p.env.gas-d) := by
        cases k
        · exact sound
        · exact sound
        · exact absurd rfl ne
      split at stop
      · exact .short stop (by omega)
      · exact ends _ stop
    · -- a question
      rename_i q
      split at run <;> cases run
      next a b ha hb =>
      rcases q.total ρ with f | f
      · exact (ih (s := s.assume (q.fact true)) ⟨⟨n,ha⟩,wf,assume_holds wf path f,pos,
          h.at_.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,gas,most,h.need,h.fuel,h.outer,h.first,h.sized,h.time,
          fun l m => h.bound l (List.mem_append_left _ m)⟩ ha).back fun l => List.mem_append_left _
      · exact (ih (s := s.assume (q.fact false)) ⟨⟨n,hb⟩,wf,assume_holds wf path f,pos,
          h.at_.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,gas,most,h.need,h.fuel,h.outer,h.first,h.sized,h.time,
          fun l m => h.bound l (List.mem_append_right _ m)⟩ hb).back fun l => List.mem_append_right _
    · -- GAS
      split at run <;> try contradiction
      next ok =>
      have sound : step p = advance p 2 0
        ⟨p.cpu.pc+1,(p.env.gas-2) :: p.cpu.stack,p.cpu.memory⟩ p.journal := sound
      have size : p.cpu.stack.length = s.stack.length := by rw [h.at_.stack,List.length_map]
      by_cases low : p.env.gas < 2
      · rw [advance,ite_eq_left (.inl low)] at sound
        have agree := ρ.with_agree pos 0
        have : max s.need (s.cost+2) ≤ K := reach run (wf.with (n := s.vars) (v := 0) (by decide))
          (have h := agree.holds ok.2 path; h) (Nat.succ_pos s.vars) h.bound
        exact .short sound (by omega)
      · have small : p.env.gas-2 < modulus :=
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt most wf.gas)
        rw [advance,ite_eq_right (by simp only [List.length_cons,size]; omega)] at sound
        have sound : step p = .next (next p 2
          ⟨p.cpu.pc+1,(p.env.gas-2) :: p.cpu.stack,p.cpu.memory⟩ p.journal) := sound
        have agree := ρ.with_agree pos (p.env.gas-2)
        have at' := agree.at_ ok.2 h.at_
        obtain ⟨b,byte⟩ := symStep_byte (by rw [act]; nofun)
        refine .go sound (no_call img h.at_ byte ?_) agree (Nat.le_succ s.vars) (fun _ m => m) (t := s.reading) ⟨rfl,rfl,rfl⟩ ?_
        · refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩ <;>
            rcases symStep_remote byte (by simp [e]) with ⟨_,x⟩ | ⟨_,_,x⟩ <;> rw [act] at x <;> contradiction
        · refine ⟨⟨n,run⟩,wf.with small,(have h := agree.holds ok.2 path; h),Nat.succ_pos _,
            ⟨regas at'.env _,congrArg (·+1) h.at_.pc,?_,at'.mem,at'.ret,
            at'.links.same rfl rfl rfl rfl rfl rfl⟩,?_,?_,?_,?_,?_,h.first,?_,h.time,h.bound⟩
          · change _ :: p.cpu.stack = _ :: _
            rw [at'.stack]
            exact congrArg (· :: _) (ite_eq_left rfl).symm
          · change ρ.frame.gas ≤ p.env.gas-2 + (s.cost+2) + U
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
      have cap : max s.need (s.cost+cost) ≤ K := by
        obtain ⟨σ,_,wf',path',le⟩ := answer_some act ok.1 wf path pos
        exact reach run wf' path' (Nat.lt_of_lt_of_le pos le) h.bound
      have begins := pl.dials h.at_ path op here stack rich
      have steps := Placed.steps op here
      have rest := fee_lt (p := p) (pl.message ρ)
      dsimp only at begins
      by_cases low : p.env.gas < overhead p (pl.message ρ)
      · rw [ite_eq_left low] at begins
        rw [begins] at steps
        exact .short steps (by omega)
      rw [ite_eq_right low] at begins
      have links := h.at_.links
      have entry : (ticket p (pl.message ρ)).entry.ledger.state = p.journal.ledger.state ∧
          (ticket p (pl.message ρ)).entry.ledger.code = p.journal.ledger.code :=
        ⟨transfer_state.1,transfer_state.2.1⟩
      have later {χ : Phase} (x : P.At asked (account me p.journal) χ) :
          P.At asked (account me (ticket p (pl.message ρ)).entry) χ := by
        refine at_same x (congrFun entry.2 me) ?_ ?_
        · change (ticket p (pl.message ρ)).entry.ledger.state.current me = _; rw [entry.1]; rfl
        · change (ticket p (pl.message ρ)).entry.ledger.state.transient me = _; rw [entry.1]; rfl
      have vars : t.vars = s.vars+2 := by rw [after]; rfl
      have sent : t.sent = pl.sent :: s.sent := congrArg Sym.sent after
      have scope : pl.sent.within t.vars = true := by
        have all := ok.2
        simp only [Sym.within,Bool.and_eq_true] at all
        exact List.all_eq_true.mp all.2 _ (sent ▸ List.mem_cons_self)
      have gas_ : (ticket p (pl.message ρ)).child.gas = (p.env.gas - overhead p (pl.message ρ)) -
          (p.env.gas - overhead p (pl.message ρ))/64 + stipend (pl.message ρ) := rfl
      have used : s.cost + cost ≤ K := by omega
      refine .call (t := s.pay cost t) (x := pl.sent) (m := pl.message ρ) ?_ ?_ scope rfl vars ?_ (fun _ m => m)
        rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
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
      · rcases pl.closed with shut | ⟨static,still⟩
        · exact .inl (later (shut_phase sc wf h.at_ (Option.some.inj out ▸ shut)))
        · refine .inr ⟨?_,later (still_phase sc h.at_ h.first still)⟩
          change (match (if o.static then World.Kind.staticCall else .call (o.value.den ρ)) with
            | .staticCall => true | _ => p.env.readOnly) = true
          rw [static]; rfl
      · rw [gas_]; omega
      · change Alone me (ρ.world s.outer) p.journal (s.logs.reverse.map _)
        refine ⟨links.code,links.balance,links.nonce,links.time.trans h.time.symm,fun a ne => ?_,links.logs⟩
        exact links.others a (by rw [sc.owner]; exact ne)
      · intro b ans
        have ownd : ρ.frame.codeAt = ρ.frame.owner := sc.body.trans sc.owner.symm
        obtain ⟨ag,wf',path',at'⟩ := pl.returns h.at_ wf path pos stack ok.1 ownd rfl
          (by rw [sc.owner]; exact ans.calm) ans.peer (ans.sized _) ans.size
        rw [← after] at path' at'
        have outer : t.outer = s.vars := by rw [after]; rfl
        have world : (pl.answer ρ (finishCall (ticket p (pl.message ρ)) b) b.exit.success).world s.vars =
          (finishCall (ticket p (pl.message ρ)) b).journal := ite_eq_left rfl
        refine ⟨_,ag,⟨⟨n,run⟩,wf',path',?_,at'.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,?_,?_,?_,?_,?_,?_,?_,?_,
          h.bound⟩,ite_eq_left rfl,ite_eq_left rfl,?_,world⟩
        · change 0 < t.vars; omega
        · rw [ag.frame]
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
        · change t.epoch = 0; rw [after]; exact h.first
        · change Sized (Val.world _ t.outer)
          rw [outer,world]; exact ans.sized
        · change (Val.world _ t.outer).ledger.state.timestamp = _
          rw [outer,world,ag.base,ans.calm.time]; exact links.time
        · exact (ite_eq_right (by change s.vars + 1 ≠ s.vars; omega)).trans (ite_eq_left rfl)
    · -- an ordinary instruction
      rename_i cost guard t
      split at run <;> try contradiction
      next wide =>
      obtain ⟨paid,floor,cpu,k,go,pos',le,leg,at'⟩ := sound
      obtain ⟨σ,ag,wf',path',pos'',mono,cost_,need_,same⟩ :=
        tidy_step (s := s.charge cost guard t) wf path pos
      have keeps := tidy_same (s := s.charge cost guard t)
      have ⟨first,fuel⟩ := symStep_go act
      have first : Same s (s.charge cost guard t).tidy :=
        Same.trans (t := s.charge cost guard t) ⟨first.sent,first.outer,first.epoch⟩ keeps.1
      have fuel : (s.charge cost guard t).tidy.fuel = s.fuel := keeps.2.trans fuel
      generalize (s.charge cost guard t).tidy = u at run path' pos'' mono cost_ need_ same first fuel
      have cost_ : u.cost = s.cost+cost := cost_
      have need_ : u.need = max s.need (s.cost+max cost guard) := need_
      have cap := reach run wf' path' pos'' h.bound
      by_cases low : p.env.gas < paid ∨ p.env.gas < floor
      · rw [advance,ite_eq_left (by omega)] at go
        exact .short go (by omega)
      · have width : cpu.stack.length ≤ 1024 := by
          have e := congrArg List.length at'.stack
          rw [List.length_map] at e
          exact e ▸ wide
        rw [advance,ite_eq_right (by omega)] at go
        have go : step p = .next (next p paid cpu k) := go
        have at' : At ρ (s.charge cost guard t) (next p paid cpu k) :=
          at'.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        obtain ⟨b,byte⟩ := symStep_byte (by rw [act]; nofun)
        have mono : s.vars ≤ u.vars := mono
        have ag : Agree s.vars ρ σ := ag
        refine .go go (no_call img h.at_ byte ?_) ag mono (fun _ m => m) first ?_
        · refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩ <;>
            rcases symStep_remote byte (by simp [e]) with ⟨_,x⟩ | ⟨_,_,x⟩ <;> rw [act] at x <;> contradiction
        · refine ⟨⟨n,run⟩,wf',path',pos'',same _ at',?_,?_,?_,?_,?_,?_,?_,?_,h.bound⟩
          · rw [ag.frame,cost_]
            change ρ.frame.gas ≤ p.env.gas-paid + (s.cost+cost) + U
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
          · rw [first.epoch]; exact h.first
          · rw [first.outer,ag.world _ h.outer]; exact h.sized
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
    (h : Stage c K U ρ s p ls) :
    (step p = .halt .exception 0 ∧ ρ.frame.gas < K + U) ∨ ∃ r, step p = .next r := by
  obtain ⟨n,run⟩ := h.run
  have tag := hash_byte q
  induction n generalizing s ls with
  | zero => contradiction
  | succ n ih =>
    have wf := h.wf
    have path := h.path
    have pos := h.pos
    have gas := h.gas
    rw [exec] at run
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
      obtain ⟨σ,_,wf',path',pos',_,_,need_,_⟩ :=
        tidy_step (s := s.charge (30+6*words w+grow s o w) 0 t) wf path pos
      have cap := reach run wf' path' pos' h.bound
      have need_ : (s.charge (30+6*words w+grow s o w) 0 t).tidy.need = max s.need (s.cost+max _ 0) := need_
      rw [top,List.length_cons] at wide
      simp only [List.length_cons,List.length_map] at low
      omega
    · exact .inr ⟨_,act⟩

/-! ### The whole path -/

/-- A talk and the entry that the executor made for it. -/
structure Told (P : Package) (asked : List EVM.Bytes) (me : Address) (φ : Phase) (σ : Val) (x : Sent)
    (v : Talk) : Prop where
  asks : v.asks = some (x.asks σ)
  /-- The flag, the returned data and the code of the target. -/
  answer : (v.result = .refused ∧ σ.var x.id = 0) ∨ ∃ t b, v.result = .called t b ∧
    σ.var x.id = (if b.exit.success then 1 else 0) ∧ σ.reply x.id = World.Calls.data b.exit ∧
    σ.var (x.id+1) = ((resume t b).journal.ledger.code t.child.codeAt).length
  phase : ∀ t b, v.result = .called t b → P.At asked (account me t.entry) (.busy none) ∨
    (t.child.readOnly = true ∧ P.At asked (account me t.entry) φ)

inductive Tells (P : Package) (asked : List EVM.Bytes) (me : Address) (φ : Phase) (σ : Val) :
    List Sent → List Talk → Prop
  | nil : Tells P asked me φ σ [] []
  | cons {x : Sent} {v : Talk} {xs : List Sent} {vs : List Talk} (head : Told P asked me φ σ x v)
      (tail : Tells P asked me φ σ xs vs) : Tells P asked me φ σ (x :: xs) (v :: vs)

/-- The logs that the frame wrote before the last of these calls. -/
def logged (σ : Val) (xs : List Sent) : List EVM.Storage.Log :=
  xs.flatMap fun x => x.logs.reverse.map (SLog.den σ)

theorem Agree.told {n : Nat} (a : Agree n ρ σ) {x : Sent} {v : Talk} (ok : x.within n = true)
    (h : Told P asked me φ ρ x v) : Told P asked me φ σ x v := by
  simp only [Sent.within,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨lt,target⟩,value⟩,data⟩,_⟩ := ok
  refine ⟨?_,?_,h.phase⟩
  · rw [h.asks]; unfold Sent.asks; rw [a.den target,a.den value,a.mem data]
  · rw [a.var _ (Nat.lt_of_succ_lt lt),a.var _ lt,a.reply _ (Nat.lt_of_succ_lt lt)]; exact h.answer

theorem Agree.logged {n : Nat} (a : Agree n ρ σ) {x : Sent} (ok : x.within n = true) :
    x.logs.reverse.map (SLog.den σ) = x.logs.reverse.map (SLog.den ρ) := by
  simp only [Sent.within,Bool.and_eq_true] at ok
  refine List.map_congr_left fun l m => a.log (List.all_eq_true.mp ok.2 l (List.mem_reverse.mp m))

omit H in
theorem Alone.after {j k l : State} {a b : List EVM.Storage.Log} (x : Alone me j k a) (y : Alone me k l b) :
    Alone me j l (a ++ b) :=
  ⟨y.code.trans x.code,y.balance.trans x.balance,y.nonce.trans x.nonce,y.time.trans x.time,
    fun c ne => ⟨(y.others c ne).1.trans (x.others c ne).1,(y.others c ne).2.trans (x.others c ne).2⟩,
    by rw [y.logs,x.logs,List.append_assoc]⟩

/-- Where the executor is after a part of a path. -/
structure Arrives (P : Package) (asked : List EVM.Bytes) (me : Address) (φ : Phase) (c : Code) (K U : Nat)
    (ρ : Val) (s : Sym) (ls : List Leaf) (vs : List Talk) (r : Process) : Prop where
  now : ∃ σ t ls' new, Agree s.vars ρ σ ∧ s.vars ≤ t.vars ∧ (∀ l ∈ ls', l ∈ ls) ∧
    Stage c K (U + (vs.map Talk.used).sum) σ t r ls' ∧ t.sent = new.reverse ++ s.sent ∧
    Tells P asked me φ σ new vs ∧ ∀ own k, Alone me (σ.world t.outer) k own →
      Threads me (ρ.world s.outer) vs (logged σ new ++ own) k
  fed : Fed (ρ.frame.gas - U) K vs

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
theorem Arrives.talk {x : Sent} {v : Talk} {vs : List Talk} {r : Process} {ls' : List Leaf}
    (told : Told P asked me φ σ x v) (scope : x.within t.vars = true) (sent : t.sent = x :: s.sent)
    (agree : Agree s.vars ρ σ) (more : s.vars ≤ t.vars) (sub : ∀ l ∈ ls', l ∈ ls)
    (alone : Alone me (ρ.world s.outer) v.parent.journal (x.logs.reverse.map (SLog.den σ)))
    (after : v.after.ledger = (σ.world t.outer).ledger)
    (share : match v.result with
      | .refused => True
      | _ => ρ.frame.gas - U - K - (ρ.frame.gas - U - K)/64 ≤ v.given)
    (h : Arrives P asked me φ c K (U + v.used) σ t ls' vs r) : Arrives P asked me φ c K U ρ s ls (v :: vs) r := by
  obtain ⟨⟨τ,u,ls₂,new,ag,le,sub',stage,sent',tells,threads⟩,fed⟩ := h
  refine ⟨⟨τ,u,ls₂,x :: new,agree.trans ag more,Nat.le_trans more le,fun l m => sub l (sub' l m),?_,?_,
    .cons (ag.told scope told) tells,?_⟩,share,?_⟩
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
  known : c.outside = some ⟨P.guard,P.windows⟩

theorem Setting.agree {n : Nat} (h : Setting P asked me φ c ρ) (a : Agree n ρ σ) : Setting P asked me φ c σ :=
  ⟨h.toScene.agree a,a.asked.trans h.asks,h.img,h.known⟩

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
theorem Answer.observed {T : Call} {b : Outcome} (h : Answer me p T b) (o : List Observation) :
    Answer me p T {b with observed := o} := ⟨h.gas,h.size,h.calm,h.peer,h.sized⟩

/-- The executor follows every path of the frame. -/
theorem follow {vs : List Talk} {r : Process} (path : Open.Path asked p vs r) (h : Stage c K U ρ s p ls)
    (at_ : Setting P asked me φ c ρ) (fair : Fairly me (P.rules asked me) vs) :
    Arrives P asked me φ c K U ρ s ls vs r := by
  induction path generalizing ρ s ls U with
  | here p => exact ⟨⟨ρ,s,ls,[],.refl h.pos ρ,Nat.le_refl _,fun _ m => m,h,rfl,.nil,fun _ _ a => .last a⟩,trivial⟩
  | @next p q r vs act asks rest ih =>
    have turn := h.turn at_.toScene at_.known (at_.image h.at_) (by rw [at_.asks]; exact asked_here asks)
    cases turn with
    | short e => rw [Sound.step_known (by rw [e]; nofun),e] at act; contradiction
    | stop _ _ _ _ _ _ e => rw [Sound.step_known (by rw [e]; nofun),e] at act; contradiction
    | @go σ t q' ls' e plain ag more sub same stage =>
      rw [Sound.step_known (by rw [e]; nofun),e] at act
      cases act
      have note : Open.note p q = [] := by
        unfold Open.note
        rw [ite_eq_right (fun c => by rw [Sound.step_create c] at e; contradiction)]
        split
        · next r e => exact absurd e (plain r)
        · rfl
      rw [note] at fair ⊢
      obtain ⟨⟨τ,u,ls₂,new,ag',le,sub',stage',sent,tells,threads⟩,fed⟩ := ih stage (at_.agree ag) fair
      refine ⟨⟨τ,u,ls₂,new,ag.trans ag' more,Nat.le_trans more le,fun l m => sub l (sub' l m),stage',
        by rw [sent,same.sent],tells,?_⟩,by rw [← ag.frame]; exact fed⟩
      rw [← ag.world _ h.outer,← same.outer]
      exact threads
    | @call t x m ls' e sent scope id vars outer sub owner target asks' keep phase share logs after =>
      rcases e with e | ⟨b,eb,e,refused⟩
      · rw [Sound.step_known (by rw [e]; nofun),e] at act; contradiction
      rw [Sound.step_known (by rw [e]; nofun),e] at act
      cases act
      have note : Open.note p (finishCall (ticket p m) b) = [⟨p,.refused⟩] := by
        unfold Open.note
        rw [ite_eq_right (fun c => by rw [Sound.step_create c] at e; contradiction),refused]
      rw [note] at fair ⊢
      have ans : Answer me p (ticket p m) b := by
        subst eb
        exact .failed h.sized_here (Nat.le_refl _) (Nat.two_pow_pos 256) rfl
      obtain ⟨σ,ag,stage,ok,reply,size,world⟩ := after b ans
      have arr := ih (U := U + ((ticket p m).child.gas - b.gasLeft)) stage (at_.agree ag)
        fun v mem => fair v (List.mem_cons_of_mem _ mem)
      refine .talk ⟨by rw [(keep σ ag).1]; exact asks' _,.inl ⟨rfl,?_⟩,nofun⟩ scope sent ag (by omega) sub
        (by rw [(keep σ ag).2]; exact logs) ?_ trivial ?_
      · rw [ok,eb]; rfl
      · rw [outer,world,eb]; rfl
      · have : U + ((ticket p m).child.gas - b.gasLeft) = U + (Talk.mk p .refused).used := by
          rw [eb]
          change _ + ((ticket p m).child.gas - (ticket p m).child.gas) = U + 0
          rw [Nat.sub_self]
        rw [← this]; exact arr
  | @call p r T b vs act rest ih =>
    have e := Sound.top_enter act
    have turn := h.turn at_.toScene at_.known (at_.image h.at_) (by rw [question_enter e]; nofun)
    cases turn with
    | short x => rw [e] at x; contradiction
    | stop _ _ _ _ _ _ x => rw [e] at x; contradiction
    | go x => rw [e] at x; contradiction
    | @call t x m ls' e' sent scope id vars outer sub owner target asks' keep phase share logs after =>
      have e' : Action.enter T = .enter (ticket p m) := by
        rcases e' with e' | ⟨b,_,e',_⟩
        · exact e.symm.trans e'
        · rw [e] at e'; contradiction
      cases e'
      have fair₁ := fair _ List.mem_cons_self _ _ rfl
      have tick : P.Ticks (blockTime p.journal) := by
        have : p.journal.ledger.state.timestamp = ρ.base.ledger.state.timestamp := h.at_.links.time
        unfold blockTime; rw [this]; exact at_.tick
      have ans : Answer me p (ticket p m) b := by
        rcases phase with x | ⟨ro,x⟩
        · exact .fair h.sized_here tick fair₁ x (.inl rfl)
        · exact .fair h.sized_here tick fair₁ x (.inr ro)
      obtain ⟨σ,ag,stage,ok,reply,size,world⟩ := after _ (ans.observed
        (⟨m.kind,(ticket p m).child,b.exit,b.gasLeft⟩ :: b.observed))
      have arr := ih (U := U + ((ticket p m).child.gas - b.gasLeft)) stage (at_.agree ag)
        fun v mem => fair v (List.mem_cons_of_mem _ mem)
      refine .talk ⟨by rw [(keep σ ag).1]; exact asks' _,.inr ⟨_,_,rfl,ok,reply,?_⟩,?_⟩ scope sent ag (by omega) sub
        (by rw [(keep σ ag).2]; exact logs) ?_ share arr
      · rw [size,target]; rfl
      · intro t b e; cases e; exact phase
      · rw [outer,world]; rfl

end

end Hence.Core.Exec
