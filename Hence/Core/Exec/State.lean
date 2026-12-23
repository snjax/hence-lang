import Hence.Core.Exec.Memory

/-! Symbolic machine states and the processes they describe. -/
namespace Hence.Core.Exec
open EVM World World.Execution

inductive Fact where
  /-- A branch condition that is nonzero, or zero if the flag is false. -/
  | test (w : W) (taken : Bool)
  /-- The definition of a named intermediate value. -/
  | name (i : Nat) (w : W)
  | readOnly (b : Bool)
  deriving DecidableEq, Repr, Hashable

structure SLog where
  topics : List W
  data : Mem
  deriving DecidableEq, Repr, Hashable

abbrev Writes := List (W × W)

/-- `epoch` and `outer` name the journals that own storage and everything else
are relative to. All lists have the newest entry first. `cost` bounds the gas
spent since the frame was entered. `need` bounds the gas at entry that any
prefix of this path requires, including the SSTORE stipend check. -/
structure Sym where
  pc : Nat := 0
  stack : List W := []
  mem : Mem := []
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
  deriving DecidableEq, Repr, Inhabited

variable [H : Hash]

def Fact.holds (ρ : Val) : Fact → Prop
  | .test w true => w.den ρ ≠ 0
  | .test w false => w.den ρ = 0
  | .name i w => ρ.var i = w.den ρ
  | .readOnly b => ρ.frame.readOnly = b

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

/-- The refund counter and other accounts' warmth are left open: they change
the price but never the behavior. -/
structure Links (ρ : Val) (s : Sym) (j : Journal) : Prop where
  code : j.ledger.code = ρ.base.ledger.code
  time : j.ledger.state.timestamp = ρ.base.ledger.state.timestamp
  original : j.ledger.state.original = ρ.base.ledger.state.original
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

/-- Everything but the gas. -/
structure At (ρ : Val) (s : Sym) (p : Process) : Prop where
  env : p.env = {ρ.frame with gas := p.env.gas}
  pc : p.cpu.pc = s.pc
  stack : p.cpu.stack = s.stack.map (W.den ρ)
  mem : p.cpu.memory = s.mem.den ρ
  ret : p.returnData = s.returned ρ
  links : Links ρ s p.journal

structure Rep (ρ : Val) (s : Sym) (p : Process) : Prop extends At ρ s p where
  gas : ρ.frame.gas ≤ p.env.gas + s.cost
  most : p.env.gas ≤ ρ.frame.gas
  need : s.cost ≤ s.need

def Sym.holds (ρ : Val) (s : Sym) : Prop := ∀ f ∈ s.path, f.holds ρ

/-! ### Reading through pending writes -/

/-- Decidable disequality of storage keys. Never assumes anything about a hash:
the forced bit alone separates a hashed key from a small slot. -/
def W.apart (a b : W) : Bool :=
  match a, b with
  | .lit x, .lit y => x % modulus ≠ y % modulus
  | .lit x, b => x % modulus < b.lo
  | a, .lit y => y % modulus < a.lo
  | _, _ => false

theorem W.apart_ne (ρ : Val) {a b : W} (h : a.apart b = true) : a.den ρ ≠ b.den ρ := by
  unfold apart at h
  split at h
  · simpa [den] using h
  · have := b.lo_le ρ
    have h := of_decide_eq_true h
    rw [den]
    omega
  · have := a.lo_le ρ
    have h := of_decide_eq_true h
    rw [den]
    omega
  · contradiction

/-- `base` reads the store below the listed writes. An undecided key
comparison becomes an explicit choice in the resulting term. -/
def Writes.load (base : W → W) (k : W) : Writes → W
  | [] => base k
  | (key,v) :: r =>
    if k = key then v else
    if k.apart key then load base k r
    else .mkIte (.mkBin .eq k key) v (load base k r)

theorem Writes.load_den (ρ : Val) (base : W → W) (f : Nat → Nat)
    (h : ∀ k, (base k).den ρ = f (k.den ρ)) (k : W) (ws : Writes) :
    (ws.load base k).den ρ = ws.over ρ f (k.den ρ) := by
  induction ws with
  | nil => exact h k
  | cons w r ih =>
    obtain ⟨key,v⟩ := w
    simp only [load,over]
    split
    · next e => subst e; rw [ite_eq_left rfl]
    split
    · next ne => rw [ih,ite_eq_right (W.apart_ne ρ ne)]
    · rw [W.mkIte_den,W.mkBin_den,ih]
      simp only [Bin.eval,flag]
      by_cases e : k.den ρ = key.den ρ <;> simp [e]

/-! ### Scope of a state -/

def Src.within (n : Nat) : Src → Bool
  | .word w => w.within n
  | .buf b => b.within n
  | .zero => true

def Mem.within (n : Nat) (m : Mem) : Bool := m.all (·.src.within n)

def Writes.within (n : Nat) (ws : Writes) : Bool :=
  ws.all fun (k,v) => k.within n && v.within n

def SLog.within (n : Nat) (l : SLog) : Bool := l.topics.all (W.within n) && l.data.within n

def Fact.within (n : Nat) : Fact → Bool
  | .test w _ => w.within n
  | .name i w => i < n && w.within n
  | .readOnly _ => true

def Sym.within (n : Nat) (s : Sym) : Bool :=
  s.stack.all (W.within n) && s.mem.within n && s.writes.within n && s.twrites.within n &&
  s.warm.all (W.within n) && s.logs.all (SLog.within n) && s.path.all (Fact.within n) &&
  (match s.ret with | none => true | some i => i < n) && s.epoch < n && s.outer < n && s.asks.all (W.within n)

variable {n : Nat} {ρ σ : Val} {s : Sym} {p : Process}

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

theorem Agree.holds (h : Agree n ρ σ) (ok : s.within n = true) (all : s.holds ρ) :
    s.holds σ := by
  simp only [Sym.within,Bool.and_eq_true] at ok
  intro f mem
  exact (h.fact (List.all_eq_true.mp ok.1.1.1.1.2 f mem)).mpr (all f mem)

theorem Agree.links (h : Agree n ρ σ) (ok : s.within n = true) {j : Journal}
    (l : Links ρ s j) : Links σ s j := by
  simp only [Sym.within,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,ws⟩,ts⟩,wm⟩,ls⟩,_⟩,_⟩,ep⟩,out⟩,as⟩ := ok
  constructor
  · rw [h.base]; exact l.code
  · rw [h.base]; exact l.time
  · rw [h.base]; exact l.original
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

theorem Agree.at_ (h : Agree n ρ σ) (ok : s.within n = true) (r : At ρ s p) : At σ s p := by
  have all := ok
  simp only [Sym.within,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨st,mm⟩,_⟩,_⟩,_⟩,_⟩,_⟩,rt⟩,_⟩,_⟩,_⟩ := ok
  constructor
  · rw [h.frame]; exact r.env
  · exact r.pc
  · rw [h.words st]; exact r.stack
  · rw [h.mem mm]; exact r.mem
  · rw [r.ret]
    unfold Sym.returned
    split
    · rfl
    · next i e => rw [e] at rt; exact (h.reply i (of_decide_eq_true rt)).symm
  · exact h.links all r.links

theorem Agree.rep (h : Agree n ρ σ) (ok : s.within n = true) (r : Rep ρ s p) : Rep σ s p :=
  ⟨h.at_ ok r.toAt,by rw [h.frame]; exact r.gas,by rw [h.frame]; exact r.most,r.need⟩

end Hence.Core.Exec
