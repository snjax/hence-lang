import Hence.Core.Exec.Memory
import Hence.Core.Exec.Law

/-! Symbolic machine states and the processes they describe. -/
namespace Hence.Core.Exec
open EVM World World.Execution

inductive Fact where
  /-- A branch condition that is nonzero, or zero if the flag is false. -/
  | test (w : W) (taken : Bool)
  /-- The definition of a named intermediate value. -/
  | name (i : Nat) (w : W)
  | readOnly (b : Bool)
  /-- The invariant of a loop at its head. -/
  | law (l : Law) (args : List W)
  /-- Nothing stood in the storage at entry, as in a new account. -/
  | blank
  deriving DecidableEq, Repr, Hashable

structure SLog where
  topics : List W
  data : Mem
  deriving DecidableEq, Repr, Hashable

abbrev Writes := List (W × W)

/-- A call to another contract. Everything that comes back is numbered by `id`:
the variable is the success flag, the reply is the returned data and the world
is the one after the call. The variable `id+1` is the length of the target's
code afterwards, and the reply `id+1` is what then stands in the output range. -/
structure Sent where
  id : Nat
  static : Bool
  target : W
  value : W
  data : Mem
  /-- The logs since the call before. -/
  logs : List SLog
  /-- The methods that stay open meanwhile. -/
  during : List String := []
  /-- The name of the contract that a CREATE makes. Then the variable is its
  address or zero, `data` are the encoded arguments, and there is no target. -/
  made : Option String := none
  /-- The gas that a CALL names if the code names a constant. Then the other contract gets at most this and the stipend.
  Without it the CALL passes on all gas. -/
  gas : Option Nat := none
  deriving DecidableEq, Repr, Hashable

/-- `epoch` and `outer` name the journals that own storage and everything else
are relative to. All lists have the newest entry first. `cost` bounds the gas
spent since the frame was entered. `need` bounds the gas at entry that any
prefix of this path requires, including the SSTORE stipend check. -/
structure Sym where
  pc : Nat := 0
  stack : List W := []
  mem : Mem := []
  /-- The parts of the memory behind `mem`, at places that are not literals. The newest comes first. -/
  high : List Room := []
  /-- Something unknown follows the memory. -/
  loose : Bool := false
  writes : Writes := []
  twrites : Writes := []
  warm : List W := []
  logs : List SLog := []
  ret : Option Nat := none
  epoch : Nat := 0
  outer : Nat := 0
  cost : Nat := 0
  need : Nat := 0
  vars : Nat := 1
  path : List Fact := []
  /-- The preimages hashed so far. -/
  asks : List W := []
  /-- The last reading of the gas counter, if no call was made since. -/
  fuel : Option Nat := none
  /-- The calls so far, without those of libraries. `logs` contains only what was logged after the last one. -/
  sent : List Sent := []
  /-- The success flags of the calls of libraries. -/
  aids : List Nat := []
  deriving DecidableEq, Repr, Inhabited

variable [H : Hash]

def Fact.holds (ρ : Val) : Fact → Prop
  | .test w true => w.den ρ ≠ 0
  | .test w false => w.den ρ = 0
  | .name i w => ρ.var i = w.den ρ
  | .readOnly b => ρ.frame.readOnly = b
  | .law l args => l.holds (args.map (W.den ρ)) 0
  | .blank => ∀ k, ρ.store 0 k = 0

def SLog.den (ρ : Val) (l : SLog) : Storage.Log :=
  ⟨ρ.frame.owner.val, l.topics.map (W.den ρ), l.data.den ρ⟩

/-- The store after a list of writes, newest first. -/
def Writes.over (ρ : Val) : Writes → (Nat → Nat) → Nat → Nat
  | [], f => f
  | (k,v) :: r, f => fun x => if x = k.den ρ then v.den ρ else over ρ r f x

def Sym.returned (ρ : Val) (s : Sym) : EVM.Bytes :=
  match s.ret with
  | none => []
  | some i => ρ.reply i

def W.address (ρ : Val) (w : W) : Address := Fin.ofNat _ (w.den ρ)

/-- The refund counter and other accounts' warmth are left open: they change
the price but never the behavior. -/
structure Links (ρ : Val) (s : Sym) (j : Journal) : Prop where
  code : j.ledger.code = (ρ.world s.outer).ledger.code
  body : j.ledger.code ρ.frame.codeAt = ρ.base.ledger.code ρ.frame.codeAt
  time : j.ledger.state.timestamp = ρ.base.ledger.state.timestamp
  depth : j.depth = ρ.base.depth
  balance : j.ledger.balance = (ρ.world s.outer).ledger.balance
  nonce : j.ledger.nonce = (ρ.world s.outer).ledger.nonce
  others : ∀ a, a ≠ ρ.frame.owner →
    j.ledger.state.current a = (ρ.world s.outer).ledger.state.current a ∧
    j.ledger.state.transient a = (ρ.world s.outer).ledger.state.transient a
  store : j.ledger.state.current ρ.frame.owner = s.writes.over ρ (ρ.store s.epoch)
  tstore : j.ledger.state.transient ρ.frame.owner = s.twrites.over ρ (ρ.tstore s.epoch)
  logs : j.ledger.state.logs =
    (ρ.world s.outer).ledger.state.logs ++ (s.logs.reverse.map (SLog.den ρ))
  warm : ∀ k ∈ s.warm, j.warmSlot ρ.frame.owner (k.den ρ) = true
  asks : ∀ a ∈ s.asks, a.bytes ρ ∈ ρ.asked
  /-- What is known about the target of the last call. -/
  peer : ∀ x ∈ s.sent.head?, x.made = none → j.warm (x.target.address ρ) = true ∧
    ρ.var (x.id+1) = (j.ledger.code (x.target.address ρ)).length

/-- Everything but the gas. -/
structure At (ρ : Val) (s : Sym) (p : Process) : Prop where
  env : p.env = {ρ.frame with gas := p.env.gas}
  pc : p.cpu.pc = s.pc
  stack : p.cpu.stack = s.stack.map (W.den ρ)
  mem : Lay ρ s.mem s.high s.loose p.cpu.memory
  ret : p.returnData = s.returned ρ
  links : Links ρ s p.journal

structure Rep (ρ : Val) (s : Sym) (p : Process) : Prop extends At ρ s p where
  gas : ρ.frame.gas ≤ p.env.gas + s.cost
  most : p.env.gas ≤ ρ.frame.gas
  need : s.cost ≤ s.need

def Sym.holds (ρ : Val) (s : Sym) : Prop := ∀ f ∈ s.path, f.holds ρ

/-! ### Scope of a state -/

def Src.within (n : Nat) : Src → Bool
  | .word w => w.within n
  | .buf b => b.within n
  | .zero => true

def Mem.within (n : Nat) (m : Mem) : Bool := m.all (·.src.within n)

def Room.within (n : Nat) (r : Room) : Bool :=
  r.root.all (W.within n) && r.buf.within n && r.off.within n && r.len.within n && r.mem.within n

def Writes.within (n : Nat) (ws : Writes) : Bool :=
  ws.all fun (k,v) => k.within n && v.within n

def SLog.within (n : Nat) (l : SLog) : Bool := l.topics.all (W.within n) && l.data.within n

def Sent.within (n : Nat) (x : Sent) : Bool :=
  decide (x.id+1 < n) && x.target.within n && x.value.within n && x.data.within n && x.logs.all (SLog.within n)

def Fact.within (n : Nat) : Fact → Bool
  | .test w _ => w.within n
  | .name i w => i < n && w.within n
  | .readOnly _ => true
  | .law _ args => args.all (W.within n)
  | .blank => true

def Sym.within (n : Nat) (s : Sym) : Bool :=
  (s.high.all (Room.within n) && s.aids.all (· < n)) && s.stack.all (W.within n) && s.mem.within n && s.writes.within n && s.twrites.within n &&
  s.warm.all (W.within n) && s.logs.all (SLog.within n) && s.path.all (Fact.within n) &&
  (match s.ret with | none => true | some i => i < n) && s.epoch < n && s.outer < n && s.asks.all (W.within n) &&
  s.sent.all (Sent.within n)

variable {n : Nat} {ρ σ : Val} {s : Sym} {p : Process}

omit H in
theorem Sent.within_more {x : Sent} {m n : Nat} (h : x.within m = true) (le : m ≤ n) : x.within n = true := by
  have word {w : W} (h : w.within m = true) : w.within n = true := W.within_more h le
  have mem {b : Mem} (h : b.within m = true) : b.within n = true := by
    refine List.all_eq_true.mpr fun c hc => ?_
    have := List.all_eq_true.mp h c hc
    cases e : c.src with
    | word w => rw [e] at this; exact word this
    | buf b => rw [e] at this; exact Buf.within_more this le
    | zero => rfl
  simp only [Sent.within,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := h
  refine ⟨⟨⟨⟨by omega,word b⟩,word c⟩,mem d⟩,List.all_eq_true.mpr fun l hl => ?_⟩
  have := List.all_eq_true.mp e l hl
  simp only [SLog.within,Bool.and_eq_true] at this ⊢
  exact ⟨List.all_eq_true.mpr fun w hw => word (List.all_eq_true.mp this.1 w hw),mem this.2⟩

theorem Agree.mem (h : Agree n ρ σ) {m : Mem} (ok : m.within n = true) :
    m.den σ = m.den ρ := by
  induction m with
  | nil => rfl
  | cons c m ih =>
    simp only [Mem.within,List.all_cons,Bool.and_eq_true] at ok
    simp only [Mem.den,List.flatMap_cons] at ih ⊢
    rw [ih ok.2]
    congr 1
    unfold Chunk.den
    congr 1
    cases e : c.src with
    | word w => rw [e] at ok; exact congrArg (write 32) (h.den ok.1)
    | buf b => rw [e] at ok; exact h.buf ok.1
    | zero => rfl

theorem Agree.lay (h : Agree n ρ σ) {m : Mem} {hs : List Room} {loose : Bool} {b : EVM.Bytes}
    (ok : m.within n = true) (all : hs.all (Room.within n) = true) (l : Lay ρ m hs loose b) : Lay σ m hs loose b := by
  have root {r : Room} (ok : r.within n = true) (k : Nat) : placeDen σ (r.root,k) = placeDen ρ (r.root,k) := by
    simp only [Room.within,Bool.and_eq_true] at ok
    unfold placeDen rootDen
    cases e : r.root with
    | none => rfl
    | some w => have := ok.1.1.1.1; rw [e] at this; dsimp only; rw [h.den this]
  have last {hs : List Room} (all : hs.all (Room.within n) = true) :
      placeDen σ (lastPos m hs) = placeDen ρ (lastPos m hs) := by
    cases hs with
    | nil => rfl
    | cons r rs => exact root (List.all_eq_true.mp all r List.mem_cons_self) _
  have rooms {hs : List Room} (all : hs.all (Room.within n) = true) (l : Rooms ρ m b hs) : Rooms σ m b hs := by
    induction hs with
    | nil => change BytesAt b 0 _; rw [h.mem ok]; exact l
    | cons r rs ih =>
      simp only [List.all_cons,Bool.and_eq_true] at all
      have own := all.1
      simp only [Room.within,Bool.and_eq_true] at own
      obtain ⟨⟨⟨⟨_,b_⟩,o_⟩,l_⟩,m_⟩ := own
      obtain ⟨a,b,c,d,e⟩ := l
      refine ⟨ih all.2 a,?_,?_,?_,?_⟩
      · rw [last all.2,root all.1,h.den l_]; exact b
      · rw [last all.2,h.buf b_,h.den o_,h.den l_]; exact c
      · rw [last all.2,root all.1,h.den l_]; exact d
      · rw [root all.1,h.mem m_]; exact e
  exact ⟨rooms all l.rooms,by rw [last all]; exact l.size,by rw [last all]; exact l.whole⟩

theorem Agree.words (h : Agree n ρ σ) {ws : List W} (ok : ws.all (W.within n) = true) :
    ws.map (W.den σ) = ws.map (W.den ρ) :=
  List.map_congr_left fun w mem => h.den (List.all_eq_true.mp ok w mem)

theorem Agree.over (h : Agree n ρ σ) {ws : Writes} (ok : ws.within n = true) (f : Nat → Nat) :
    ws.over σ f = ws.over ρ f := by
  induction ws with
  | nil => rfl
  | cons w r ih =>
    simp only [Writes.within,List.all_cons,Bool.and_eq_true] at ok
    funext x
    simp only [Writes.over,h.den ok.1.1,h.den ok.1.2,ih ok.2]

omit H in
theorem over_append [Hash] {ρ : Val} (us ws : Writes) (f : Nat → Nat) :
    Writes.over ρ (us ++ ws) f = us.over ρ (ws.over ρ f) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    funext x
    change (if x = u.1.den ρ then u.2.den ρ else Writes.over ρ (us ++ ws) f x) = _
    rw [ih]; rfl

/-- Transient storage is what the frame made of that at entry, because others
never change it. After a call that left methods open storage starts anew. -/
def Kept (ρ : Val) (s : Sym) : Prop :=
  s.epoch = 0 ∨ s.twrites.over ρ (ρ.tstore s.epoch) = s.twrites.over ρ (ρ.tstore 0)

omit H in
theorem Kept.eq [Hash] {ρ : Val} {s : Sym} (h : Kept ρ s) :
    s.twrites.over ρ (ρ.tstore s.epoch) = s.twrites.over ρ (ρ.tstore 0) := by
  rcases h with e | h
  · rw [e]
  · exact h

omit H in
theorem Kept.grow [Hash] {ρ : Val} {s t : Sym} (h : Kept ρ s) (e : t.epoch = s.epoch)
    (more : ∃ us, t.twrites = us ++ s.twrites) : Kept ρ t := by
  obtain ⟨us,more⟩ := more
  rcases h with h | h
  · exact .inl (e.trans h)
  · refine .inr ?_
    rw [more,e,over_append,over_append,h]

theorem Agree.kept (h : Agree n ρ σ) (ok : s.within n = true) (k : Kept ρ s) : Kept σ s := by
  simp only [Sym.within,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,ts⟩,_⟩,_⟩,_⟩,_⟩,ep⟩,_⟩,_⟩,_⟩ := ok
  refine k.imp_right fun k => ?_
  rw [h.over ts,h.over ts,Val.tstore,Val.tstore,h.world _ ep,h.world _ h.pos,h.frame]
  exact k

theorem Agree.log (h : Agree n ρ σ) {l : SLog} (ok : l.within n = true) :
    l.den σ = l.den ρ := by
  simp only [SLog.within,Bool.and_eq_true] at ok
  simp only [SLog.den,h.frame,h.words ok.1,h.mem ok.2]

theorem Agree.fact (h : Agree n ρ σ) {f : Fact} (ok : f.within n = true) :
    f.holds σ ↔ f.holds ρ := by
  cases f with
  | test w b => cases b <;> simp only [Fact.holds,h.den ok]
  | name i w =>
    simp only [Fact.within,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [Fact.holds,h.den ok.2,h.var i ok.1]
  | readOnly b => simp only [Fact.holds,h.frame]
  | law l args => simp only [Fact.holds,h.words ok]
  | blank =>
    change (∀ k, σ.base.ledger.state.current σ.frame.owner k = 0) ↔ ∀ k, ρ.base.ledger.state.current ρ.frame.owner k = 0
    rw [h.base,h.frame]

theorem Agree.holds (h : Agree n ρ σ) (ok : s.within n = true) (all : s.holds ρ) :
    s.holds σ := by
  simp only [Sym.within,Bool.and_eq_true] at ok
  intro f mem
  exact (h.fact (List.all_eq_true.mp ok.1.1.1.1.1.2 f mem)).mpr (all f mem)

theorem Agree.links (h : Agree n ρ σ) (ok : s.within n = true) {j : Journal}
    (l : Links ρ s j) : Links σ s j := by
  simp only [Sym.within,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,ws⟩,ts⟩,wm⟩,ls⟩,_⟩,_⟩,ep⟩,out⟩,as⟩,cs⟩ := ok
  constructor
  · rw [h.world _ out]; exact l.code
  · rw [h.base,h.frame]; exact l.body
  · rw [h.base]; exact l.time
  · rw [h.base]; exact l.depth
  · rw [h.world _ out]; exact l.balance
  · rw [h.world _ out]; exact l.nonce
  · rw [h.world _ out,h.frame]; exact l.others
  · rw [h.over ws,h.frame,Val.store,h.world _ ep,h.frame]; exact l.store
  · rw [h.over ts,h.frame,Val.tstore,h.world _ ep,h.frame]; exact l.tstore
  · rw [h.world _ out,l.logs]
    congr 1
    refine List.map_congr_left fun x mem => ?_
    exact (h.log (List.all_eq_true.mp ls x (List.mem_reverse.mp mem))).symm
  · intro k mem
    rw [h.den (List.all_eq_true.mp wm k mem),h.frame]
    exact l.warm k mem
  · intro a mem
    rw [h.bytes (List.all_eq_true.mp as a mem),h.asked]
    exact l.asks a mem
  · intro x mem none_
    have ok := List.all_eq_true.mp cs x (List.mem_of_mem_head? mem)
    simp only [Sent.within,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [W.address,h.den ok.1.1.1.2,h.var _ ok.1.1.1.1]
    exact l.peer x mem none_

theorem Agree.at_ (h : Agree n ρ σ) (ok : s.within n = true) (r : At ρ s p) : At σ s p := by
  have all := ok
  simp only [Sym.within,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨st,mm⟩,_⟩,_⟩,_⟩,_⟩,_⟩,rt⟩,_⟩,_⟩,_⟩,_⟩ := ok
  constructor
  · rw [h.frame]; exact r.env
  · exact r.pc
  · rw [h.words st.2]; exact r.stack
  · exact h.lay mm st.1.1 r.mem
  · rw [r.ret]
    unfold Sym.returned
    split
    · rfl
    · next i e => rw [e] at rt; exact (h.reply i (of_decide_eq_true rt)).symm
  · exact h.links all r.links

theorem Agree.rep (h : Agree n ρ σ) (ok : s.within n = true) (r : Rep ρ s p) : Rep σ s p :=
  ⟨h.at_ ok r.toAt,by rw [h.frame]; exact r.gas,by rw [h.frame]; exact r.most,r.need⟩

end Hence.Core.Exec
