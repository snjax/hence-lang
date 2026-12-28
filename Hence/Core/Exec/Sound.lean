import Hence.Core.Exec.Step
import Hence.Core.Storage.Run

/-! Every symbolic instruction describes the real one, for every hash. -/
namespace Hence.Core.Exec
open EVM World World.Execution
set_option maxRecDepth 4000

variable [H : Hash]

def Goes (ρ : Val) (p : Process) (cost guard : Nat) (s : Sym) : Prop :=
  ∃ c g cpu j, step p = advance p c g cpu j ∧ 0 < c ∧ c ≤ cost ∧ g ≤ guard ∧
    At ρ s (next p c cpu j)

def Halts (ρ : Val) (p : Process) (cost : Nat) (k : Kind) (data : Out) : Prop :=
  match k with
  | .fault => step p = .halt .exception 0
  | k => ∃ c, c ≤ cost ∧ step p =
      if p.env.gas < c then .halt .exception 0
      else .halt (k.exit (data.den ρ)) (p.env.gas-c)

def Move.Sound (ρ : Val) (p : Process) : Move → Prop
  | .go cost guard s => Goes ρ p cost guard s
  | .ask _ => True
  | .gas => step p = advance p 2 0
      ⟨p.cpu.pc+1,(p.env.gas-2) :: p.cpu.stack,p.cpu.memory⟩ p.journal
  | .stop cost k data => Halts ρ p cost k data
  -- see `Exec.Call` and `Exec.Make`
  | .call .. => True
  | .make .. => True
  | .aid .. => True
  | .copy .. => True
  | .stuck _ => True

variable {ρ : Val} {s : Sym} {p : Process} {c : Code}

omit H in
theorem num_den [H : Hash] {w : W} {n : Nat} (h : w.num? = some n) : w.den ρ = n := by
  unfold W.num? at h
  split at h <;> cases h
  rfl

theorem At.owner (h : At ρ s p) : p.env.owner = ρ.frame.owner := by rw [h.env]
theorem At.sender (h : At ρ s p) : p.env.sender = ρ.frame.sender := by rw [h.env]
theorem At.readOnly (h : At ρ s p) : p.env.readOnly = ρ.frame.readOnly := by rw [h.env]

theorem At.image (h : At ρ s p) : image p = ρ.buf .code := by
  have e : p.env.codeAt = ρ.frame.codeAt := by rw [h.env]
  rw [Execution.image,e]
  exact h.links.body

omit H in
theorem regas {e f : World.Frame} (h : e = {f with gas := e.gas}) (g : Nat) :
    {e with gas := g} = {f with gas := g} := by
  cases e; cases f; simp_all

omit H in
theorem width_push {n : Nat} (lo : 0x60 ≤ n) (hi : n ≤ 0x7f) : width n = n-0x5f := by
  unfold width; rw [ite_eq_left ⟨lo,hi⟩]

omit H in
theorem width_other {n : Nat} (hi : 0x7f < n) : width n = 0 := by
  unfold width; rw [ite_eq_right (by omega)]

/-- A pure instruction leaves the journal alone. -/
theorem goes_pure (h : At ρ s p) {g : Nat} {b : EVM.Frame} {t : Sym}
    (act : EVM.step (Execution.image p) (Pure.input p.env) p.cpu = .next g b) (pos : 0 < g)
    (pc : b.pc = t.pc) (stack : b.stack = t.stack.map (W.den ρ))
    (mem : Lay ρ t.mem t.high t.loose b.memory)
    (ret : t.ret = s.ret) (links : Links ρ s p.journal → Links ρ t p.journal)
    {cost : Nat} (le : g ≤ cost) : Goes ρ p cost 0 t :=
  ⟨g,0,b,p.journal,step_pure act,pos,le,Nat.le_refl _,
    ⟨regas h.env _,pc,stack,mem,by simp only [Sym.returned,ret]; exact h.ret,links h.links⟩⟩

theorem Links.same {t : Sym} {j : Journal} (h : Links ρ s j) (a : t.writes = s.writes)
    (b : t.twrites = s.twrites) (d : t.warm = s.warm) (e : t.logs = s.logs)
    (f : t.epoch = s.epoch) (g : t.outer = s.outer) (k : t.asks = s.asks := by rfl)
    (l : t.sent = s.sent := by rfl) : Links ρ t j := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := h
  exact ⟨by rw [g]; exact h1,h2,h3,h4,by rw [g]; exact h5,by rw [g]; exact h6,by rw [g]; exact h7,
    by rw [a,f]; exact h8,by rw [b,f]; exact h9,by rw [e,g]; exact h10,by rw [d]; exact h11,by rw [k]; exact h12,
    by rw [l]; exact h13⟩

theorem At.step_ (h : At ρ s p) {g : Nat} {stack : List W} {m : EVM.Bytes}
    {vals : List Nat} (act : EVM.step (Execution.image p) (Pure.input p.env) p.cpu =
      .next g ⟨p.cpu.pc+1,vals,m⟩) (pos : 0 < g) (same : vals = stack.map (W.den ρ))
    (bytes : m = p.cpu.memory) {cost : Nat} (le : g ≤ cost) : Goes ρ p cost 0 (s.step stack) :=
  goes_pure (s := s) (t := s.step stack) h act pos (congrArg (·+1) h.pc) same (bytes ▸ h.mem) rfl
    (fun l => l.same rfl rfl rfl rfl rfl rfl) le

/-- The same for an instruction that reads or writes memory. -/
theorem At.laid (h : At ρ s p) {g : Nat} {stack : List W} {m : EVM.Bytes} {sp : Space}
    {vals : List Nat} (act : EVM.step (Execution.image p) (Pure.input p.env) p.cpu =
      .next g ⟨p.cpu.pc+1,vals,m⟩) (pos : 0 < g) (same : vals = stack.map (W.den ρ))
    (bytes : sp.Is ρ m) {cost : Nat} (le : g ≤ cost) : Goes ρ p cost 0 ((s.step stack).laid sp) :=
  goes_pure (s := s) (t := (s.step stack).laid sp) h act pos (congrArg (·+1) h.pc) same bytes rfl
    (fun l => l.same rfl rfl rfl rfl rfl rfl) le

theorem At.flat_mem (h : At ρ s p) (flat : s.flat = true) : p.cpu.memory = s.mem.den ρ := by
  have ⟨a,b⟩ := Sym.flat_eq flat
  have := h.mem
  rw [a,b] at this
  exact this.flat

/-! ### Concrete instructions -/

section Concrete
variable {code : EVM.Bytes} {i : Input} {f : EVM.Frame} {n : Nat}

omit H in
theorem pure_bin {b : Bin} {g x y : Nat} {r : List Nat}
    (op : binOp (code[f.pc]?.getD 0).toNat = some (b,g)) (st : f.stack = x :: y :: r) :
    EVM.step code i f = .next g ⟨f.pc+1,b.eval x y :: r,f.memory⟩ := by
  unfold EVM.step
  dsimp only
  generalize (code[f.pc]?.getD 0).toNat = k at op ⊢
  rw [st]
  unfold binOp at op
  split at op <;> cases op <;> rfl

omit H in
theorem pure_push {n : Nat} (op : (code[f.pc]?.getD 0).toNat = n) (lo : 0x60 ≤ n) (hi : n ≤ 0x7f) :
    EVM.step code i f = .next 3 ⟨f.pc+1+(n-0x5f),
      read (n-0x5f) (code.drop (f.pc+1)) :: f.stack,f.memory⟩ := by
  unfold EVM.step
  dsimp only
  rw [op]
  split <;> first | omega | skip
  rw [width_push lo hi,ite_eq_left (by omega)]

omit H in
theorem pure_dup {n x : Nat} (op : (code[f.pc]?.getD 0).toNat = n) (lo : 0x80 ≤ n) (hi : n ≤ 0x8f)
    (st : f.stack[n-0x80]? = some x) :
    EVM.step code i f = .next 3 ⟨f.pc+1,x :: f.stack,f.memory⟩ := by
  unfold EVM.step
  dsimp only
  rw [op]
  split <;> first | omega | skip
  rw [width_other (by omega),ite_eq_right (by decide),ite_eq_left ⟨lo,hi⟩,st]

omit H in
theorem pure_swap {n x y : Nat} {r : List Nat} (op : (code[f.pc]?.getD 0).toNat = n)
    (lo : 0x90 ≤ n) (hi : n ≤ 0x9f)
    (st : f.stack = x :: r) (at_ : (x :: r)[n-0x8f]? = some y) :
    EVM.step code i f = .next 3 ⟨f.pc+1,((x :: r).set 0 y).set (n-0x8f) x,f.memory⟩ := by
  unfold EVM.step
  dsimp only
  rw [op,st]
  split <;> first | omega | skip
  rw [width_other (by omega),ite_eq_right (by decide),ite_eq_right (by omega),ite_eq_left ⟨lo,hi⟩]
  simp only [at_]

theorem storage_extra {n : Nat} (op : opcode p = n)
    (un : ∀ code i f, (code[f.pc]?.getD 0).toNat = n → EVM.step code i f = .unsupported) :
    EVM.Storage.step (Execution.image p) (Pure.input p.env) (context p.journal p.env) p.cpu
      (project p.journal p.env.owner) =
    EVM.Storage.extra n (context p.journal p.env) p.cpu (project p.journal p.env.owner) := by
  unfold opcode at op
  rw [EVM.Storage.step,un _ _ _ op,op]

omit H in
theorem unsupported_op {n : Nat} (ok : n = 0x33 ∨ n = 0x54 ∨ n = 0x55 ∨ n = 0x20 ∨
      n = 0xa0 ∨ n = 0xa1 ∨ n = 0xa2 ∨ n = 0xa3 ∨ n = 0xa4)
    (code : EVM.Bytes) (i : Input) (f : EVM.Frame) (op : (code[f.pc]?.getD 0).toNat = n) :
    EVM.step code i f = .unsupported := by
  unfold EVM.step
  dsimp only
  rw [op]
  rcases ok with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem step_caller (op : opcode p = 0x33) :
    step p = advance p 2 0 ⟨p.cpu.pc+1,p.env.sender.val :: p.cpu.stack,p.cpu.memory⟩
      p.journal := by
  have h := storage_extra op (unsupported_op (by simp))
  unfold EVM.Storage.extra at h
  rw [step_local rfl h,patch_project]
  rfl

theorem step_sload {k : Nat} {r : List Nat} (op : opcode p = 0x54) (st : p.cpu.stack = k :: r) :
    step p = advance p (Storage.sloadCost (p.journal.warmSlot p.env.owner k)) 0
      ⟨p.cpu.pc+1,p.journal.ledger.state.current p.env.owner k :: r,p.cpu.memory⟩
      (patch p.journal p.env.owner ((project p.journal p.env.owner).touch k)) := by
  have h := storage_extra op (unsupported_op (by simp))
  unfold EVM.Storage.extra at h
  rw [st] at h
  exact step_local rfl h

theorem step_sstore {k v : Nat} {r : List Nat} (op : opcode p = 0x55)
    (st : p.cpu.stack = k :: v :: r) (rw_ : p.env.readOnly = false) :
    step p = advance p (Storage.sstoreCost (p.journal.warmSlot p.env.owner k)
        (p.journal.ledger.state.original p.env.owner k)
        (p.journal.ledger.state.current p.env.owner k) v) 2301
      ⟨p.cpu.pc+1,r,p.cpu.memory⟩
      (patch p.journal p.env.owner ((project p.journal p.env.owner).store
        (context p.journal p.env) k v)) := by
  have h := storage_extra op (unsupported_op (by simp))
  unfold EVM.Storage.extra at h
  rw [st] at h
  have ro : (context p.journal p.env).static = false := rw_
  simp only [ro] at h
  exact step_local rfl h

theorem step_sstore_static {k v : Nat} {r : List Nat} (op : opcode p = 0x55)
    (st : p.cpu.stack = k :: v :: r) (ro : p.env.readOnly = true) :
    step p = .halt .exception 0 := by
  have h := storage_extra op (unsupported_op (by simp))
  unfold EVM.Storage.extra at h
  rw [st] at h
  have ro : (context p.journal p.env).static = true := ro
  simp only [ro,↓reduceIte] at h
  rw [Execution.step,h]

theorem step_sha3 {off k : Nat} {r : List Nat} (op : opcode p = 0x20)
    (st : p.cpu.stack = off :: k :: r) :
    step p = advance p (30+6*words k+expand p.cpu.memory off k) 0
      ⟨p.cpu.pc+1,H.word (slice p.cpu.memory off k) :: r,Storage.extend p.cpu.memory off k⟩
      p.journal := by
  have h := storage_extra op (unsupported_op (by simp))
  unfold EVM.Storage.extra at h
  rw [st] at h
  rw [step_local rfl h,patch_project]

theorem step_log {n off k : Nat} {r : List Nat} (op : opcode p = n) (lo : 0xa0 ≤ n) (hi : n ≤ 0xa4)
    (st : p.cpu.stack = off :: k :: r) (enough : n-0xa0 ≤ r.length) :
    step p = if p.env.readOnly then .halt .exception 0 else
      advance p (375+375*(n-0xa0)+8*k+expand p.cpu.memory off k) 0
        ⟨p.cpu.pc+1,r.drop (n-0xa0),Storage.extend p.cpu.memory off k⟩
        (patch p.journal p.env.owner {project p.journal p.env.owner with
          logs := p.journal.ledger.state.logs ++
            [⟨p.env.owner.val,r.take (n-0xa0),slice p.cpu.memory off k⟩]}) := by
  have h := storage_extra op (unsupported_op (by omega))
  have kinds : n = 0xa0 ∨ n = 0xa1 ∨ n = 0xa2 ∨ n = 0xa3 ∨ n = 0xa4 := by omega
  have shape : EVM.Storage.extra n (context p.journal p.env) p.cpu (project p.journal p.env.owner) =
      if (p.env.readOnly || decide (r.length < n-0xa0)) = true then .exception else
        .next (375+375*(n-0xa0)+8*k+expand p.cpu.memory off k) 0
          ⟨p.cpu.pc+1,r.drop (n-0xa0),Storage.extend p.cpu.memory off k⟩
          {project p.journal p.env.owner with logs := p.journal.ledger.state.logs ++
            [⟨p.env.owner.val,r.take (n-0xa0),slice p.cpu.memory off k⟩]} := by
    unfold EVM.Storage.extra
    rw [st]
    rcases kinds with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [shape,decide_eq_false (Nat.not_lt.mpr enough),Bool.or_false] at h
  rw [Execution.step,h]
  by_cases ro : p.env.readOnly = true
  · rw [ite_eq_left ro,ite_eq_left ro]
  · rw [ite_eq_right ro,ite_eq_right ro]

omit H in
theorem copy_eq (p : Process) (src : EVM.Bytes) (dst off k : Nat) (r : List Nat) :
    copy p src dst off k r = advance p (3+3*words k+expand p.cpu.memory dst k) 0
      ⟨p.cpu.pc+1,r,put p.cpu.memory dst (slice src off k)⟩ p.journal := by
  unfold copy
  dsimp only
  split
  · next low => rw [advance,ite_eq_left (.inl low)]
  · rfl

/-- MCOPY reads the memory before it grows, but the growth is over both ranges. -/
theorem step_mcopy {dst off k : Nat} {r : List Nat} (op : opcode p = 0x5e)
    (st : p.cpu.stack = dst :: off :: k :: r) :
    step p = advance p (3+3*words k+expand p.cpu.memory (max dst off) k) 0
      ⟨p.cpu.pc+1,r,put (Storage.extend p.cpu.memory off k) dst (slice p.cpu.memory off k)⟩ p.journal := by
  refine step_pure ?_
  unfold EVM.step; dsimp only
  rw [show (((Execution.image p)[p.cpu.pc]?.getD 0).toNat) = 0x5e from op,st] <;> rfl

omit H in
theorem pure_further {n g : Nat} {t : List Nat} (op : (code[f.pc]?.getD 0).toNat = n) (is : further n f.stack = some (g,t)) :
    EVM.step code i f = .next g ⟨f.pc+1,t,f.memory⟩ := by
  have kinds := (further_some is).2
  unfold EVM.step
  dsimp only
  rw [op]
  rcases kinds with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (split <;> first | omega | skip
     rw [show width _ = 0 from rfl]
     simp only [Nat.lt_irrefl,↓reduceIte,is,Nat.reduceLeDiff,false_and])

theorem step_returndatacopy {dst off k : Nat} {r : List Nat} (op : opcode p = 0x3e)
    (st : p.cpu.stack = dst :: off :: k :: r) :
    step p = if p.returnData.length < off + k then .halt .exception 0 else
      advance p (3+3*words k+expand p.cpu.memory dst k) 0
        ⟨p.cpu.pc+1,r,put p.cpu.memory dst (slice p.returnData off k)⟩ p.journal := by
  rw [← copy_eq]
  unfold opcode at op
  rw [Execution.step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [op]
  change extra p = _
  rw [extra]
  dsimp only
  rw [op,st]
  rfl

theorem step_calldatacopy {dst off k : Nat} {r : List Nat} (op : opcode p = 0x37)
    (st : p.cpu.stack = dst :: off :: k :: r) :
    step p = advance p (3+3*words k+expand p.cpu.memory dst k) 0
      ⟨p.cpu.pc+1,r,put p.cpu.memory dst (slice p.env.data off k)⟩ p.journal := by
  rw [← copy_eq]
  unfold opcode at op
  rw [Execution.step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [op]
  change extra p = _
  rw [extra]
  dsimp only
  rw [op,st] <;> rfl

end Concrete

theorem step_extcodesize {a : Nat} {r : List Nat} (op : opcode p = 0x3b) (st : p.cpu.stack = a :: r) :
    step p = advance p (if p.journal.warm (Fin.ofNat _ a) then 100 else 2600) 0
      ⟨p.cpu.pc+1,(p.journal.ledger.code (Fin.ofNat _ a)).length :: r,p.cpu.memory⟩
      (p.journal.touch (Fin.ofNat _ a)) := by
  unfold opcode at op
  rw [Execution.step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [op]
  change extra p = _
  rw [extra]
  dsimp only
  rw [op,st] <;> rfl

theorem step_balance {a : Nat} {r : List Nat} (op : opcode p = 0x31) (st : p.cpu.stack = a :: r) :
    step p = advance p (if p.journal.warm (Fin.ofNat _ a) then 100 else 2600) 0
      ⟨p.cpu.pc+1,p.journal.ledger.balance (Fin.ofNat _ a) :: r,p.cpu.memory⟩
      (p.journal.touch (Fin.ofNat _ a)) := by
  unfold opcode at op
  rw [Execution.step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [op]
  change extra p = _
  rw [extra]
  dsimp only
  rw [op,st] <;> rfl

/-! ### Symbolic instructions -/

theorem At.op (h : At ρ s p) (img : c.For (Execution.image p)) {b : UInt8}
    (at_ : c.byte s.pc = some b) : opcode p = b.toNat := by
  unfold opcode
  rw [h.pc,img.at_ at_]
  rfl

theorem At.grow (h : At ρ s p) (flat : s.flat = true) (off n : Nat) : expand p.cpu.memory off n = grow s off n := by
  unfold expand Exec.grow
  rw [h.flat_mem flat,Mem.den_length]

theorem bin_sound (h : At ρ s p) {b : Bin} {g : Nat} {x y : W} {r : List W}
    (op : binOp (opcode p) = some (b,g)) (st : s.stack = x :: y :: r) :
    Goes ρ p g 0 (s.step (.mkBin b x y :: r)) := by
  have stk : p.cpu.stack = x.den ρ :: y.den ρ :: r.map (W.den ρ) := by rw [h.stack,st]; rfl
  refine h.step_ (pure_bin op stk) ?_ ?_ rfl (Nat.le_refl _)
  · unfold binOp at op
    split at op <;> cases op <;> decide
  · simp only [List.map_cons,W.mkBin_den]

/-- Code without calls reads the ether that it had at the start. -/
theorem At.purse (h : At ρ s p) (closed : c.outside = none) : p.journal.ledger.balance p.env.owner = ρ.balance (c.purse s) := by
  rw [Code.purse,ite_eq_left closed,h.links.balance,h.owner]; rfl

theorem nullary_sound (h : At ρ s p) {w : W} {g e : Nat} (ether : p.journal.ledger.balance p.env.owner = ρ.balance e)
    (op : nullary s e (opcode p) = some (w,g)) : Goes ρ p g 0 (s.step (w :: s.stack)) := by
  have made {g v : Nat} {w : W} (act : step p = advance p g 0
        ⟨p.cpu.pc+1,v :: p.cpu.stack,p.cpu.memory⟩ p.journal) (pos : 0 < g)
        (same : v = w.den ρ) : Goes ρ p g 0 (s.step (w :: s.stack)) :=
    ⟨g,0,_,_,act,pos,Nat.le_refl _,Nat.le_refl _,
      ⟨regas h.env _,congrArg (·+1) h.pc,by
        change v :: p.cpu.stack = _
        rw [same,h.stack]; rfl,h.mem,h.ret,h.links.same rfl rfl rfl rfl rfl rfl⟩⟩
  have pure {n g v : Nat} (op : opcode p = n) (act : ∀ code (i : Input) (f : EVM.Frame),
      (code[f.pc]?.getD 0).toNat = n → code = Execution.image p → i = Pure.input p.env →
      f = p.cpu → EVM.step code i f = .next g ⟨f.pc+1,v :: f.stack,f.memory⟩) :
      step p = advance p g 0 ⟨p.cpu.pc+1,v :: p.cpu.stack,p.cpu.memory⟩ p.journal :=
    step_pure (act _ _ _ op rfl rfl rfl)
  generalize e : opcode p = n at op
  unfold nullary at op
  split at op <;> try cases op
  · exact made (step_address e) (by decide) (by rw [h.owner]; rfl)
  · exact made (step_caller e) (by decide) (by rw [h.sender]; rfl)
  · refine made (pure e (v := p.env.value) fun code i f o _ hi _ => ?_) (by decide) ?_
    · subst hi; unfold EVM.step; dsimp only; rw [o] <;> rfl
    · rw [h.env]; rfl
  · refine made (pure e (v := p.env.data.length) fun code i f o _ hi _ => ?_) (by decide) ?_
    · subst hi; unfold EVM.step; dsimp only; rw [o] <;> rfl
    · rw [h.env]; rfl
  · refine made (pure e (v := (Execution.image p).length) fun code i f o hc _ _ => ?_) (by decide) ?_
    · subst hc; unfold EVM.step; dsimp only; rw [o] <;> rfl
    · rw [h.image]; rfl
  · refine made (step_returndatasize e) (by decide) ?_
    rw [h.ret]
    unfold Sym.returned Sym.sizeOf
    cases s.ret <;> rfl
  · refine made (step_timestamp e) (by decide) ?_
    rw [h.links.time]; rfl
  · refine made (step_selfbalance e) (by decide) ?_
    rw [ether,W.den]
  · split at op <;> cases op
    next small =>
    refine made (pure e (v := p.cpu.pc) fun code i f o _ _ hf => ?_) (by decide) ?_
    · subst hf; unfold EVM.step; dsimp only; rw [o] <;> rfl
    · rw [W.den,Nat.mod_eq_of_lt small,h.pc]
  · split at op <;> cases op
    next small =>
    obtain ⟨flat,small⟩ := small
    refine made (pure e (v := 32*words p.cpu.memory.length) fun code i f o _ _ hf => ?_) (by decide) ?_
    · subst hf; unfold EVM.step; dsimp only; rw [o] <;> rfl
    · rw [W.den,Nat.mod_eq_of_lt small,h.flat_mem flat,Mem.den_length]
  · refine made (pure e (v := 0) fun code i f o _ _ _ => ?_) (by decide) rfl
    unfold EVM.step; dsimp only; rw [o] <;> rfl



/-- Own storage of a patched journal. Everything else is copied. -/
theorem Links.patch {t : Sym} {j : Journal} (h : Links ρ s j) (u : Storage.State)
    (cur : u.current = t.writes.over ρ (ρ.store t.epoch))
    (logs : u.logs = (ρ.world t.outer).ledger.state.logs ++ t.logs.reverse.map (SLog.den ρ))
    (warm : ∀ k ∈ t.warm, u.warm (k.den ρ) = true)
    (tw : t.twrites = s.twrites) (ep : t.epoch = s.epoch) (out : t.outer = s.outer)
    (ask : t.asks = s.asks := by rfl) (sent : t.sent = s.sent := by rfl) :
    Links ρ t (Execution.patch j ρ.frame.owner u) := by
  constructor
  · rw [out]; exact h.code
  · exact h.body
  · exact h.time
  · exact h.depth
  · rw [out]; exact h.balance
  · rw [out]; exact h.nonce
  · intro a ne
    rw [out]
    have := h.others a ne
    refine ⟨?_,this.2⟩
    rw [← this.1]
    exact ite_eq_right ne
  · exact (ite_eq_left rfl).trans cur
  · rw [tw,ep]; exact h.tstore
  · exact logs
  · intro k mem
    exact (congrFun (ite_eq_left rfl) _).trans (warm k mem)
  · rw [ask]; exact h.asks
  · rw [sent]; exact h.peer

omit H in
theorem sload_le {warm b : Bool} (h : b = true → warm = true) :
    Storage.sloadCost warm ≤ if b then 100 else 2100 := by
  unfold Storage.sloadCost
  cases b
  · split <;> decide
  · rw [h rfl]; decide

omit H in
theorem sstore_le {warm b : Bool} (h : b = true → warm = true) (o cur v : Nat) :
    Storage.sstoreCost warm o cur v ≤ (if b then 0 else 2100) + 20000 := by
  unfold Storage.sstoreCost
  cases b
  · split <;> split <;> (try split) <;> simp
  · rw [h rfl]
    simp only [↓reduceIte]
    split <;> (try split) <;> simp

omit H in
theorem sstore_pos (warm : Bool) (o cur v : Nat) : 0 < Storage.sstoreCost warm o cur v := by
  unfold Storage.sstoreCost
  split <;> split <;> (try split) <;> decide

theorem At.warmSlot (h : At ρ s p) {k : W} (mem : k ∈ s.warm) :
    p.journal.warmSlot p.env.owner (k.den ρ) = true := by
  rw [h.owner]; exact h.links.warm k mem

theorem sload_sound (h : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) (op : opcode p = 0x54) {k : W} {r : List W}
    (st : s.stack = k :: r) : Goes ρ p (if k ∈ s.warm then 100 else 2100) 0
      {s.step (s.writes.load s.path (fun k => (W.sel s.epoch k).settled s.path) k :: r) with warm := k :: s.warm} := by
  have stk : p.cpu.stack = k.den ρ :: r.map (W.den ρ) := by rw [h.stack,st]; rfl
  refine ⟨_,_,_,_,step_sload op stk,?_,?_,Nat.le_refl _,regas h.env _,congrArg (·+1) h.pc,?_,
    h.mem,h.ret,?_⟩
  · unfold Storage.sloadCost; split <;> decide
  · have := sload_le (warm := p.journal.warmSlot p.env.owner (k.den ρ))
      (b := decide (k ∈ s.warm)) (fun m => h.warmSlot (of_decide_eq_true m))
    simpa using this
  · change _ :: _ = _ :: _
    congr 1
    rw [Writes.load_den wf path _ (ρ.store s.epoch) (fun _ => by rw [W.settled_den path,W.den]),h.owner,h.links.store]
  · change Links ρ _ (Execution.patch p.journal p.env.owner _)
    rw [h.owner]
    refine h.links.patch _ h.links.store h.links.logs ?_ rfl rfl rfl
    intro a mem
    change (if a.den ρ = k.den ρ then true else p.journal.warmSlot ρ.frame.owner (a.den ρ)) = true
    split
    · rfl
    · next ne =>
      rcases List.mem_cons.mp mem with rfl | m
      · exact absurd rfl ne
      · exact h.links.warm a m

theorem readOnly_of {b : Bool} (h : At ρ s p) (path : s.holds ρ) (m : Fact.readOnly b ∈ s.path) :
    p.env.readOnly = b := h.readOnly.trans (path _ m)

theorem store_sound (h : At ρ s p) (path : s.holds ρ) (op : opcode p = 0x55) {k v : W}
    {r : List W} (st : s.stack = k :: v :: r) : (symStore s k v r).Sound ρ p := by
  have stk : p.cpu.stack = k.den ρ :: v.den ρ :: r.map (W.den ρ) := by rw [h.stack,st]; rfl
  unfold symStore
  split
  · next m => exact step_sstore_static op stk (readOnly_of h path m)
  split
  · next m =>
    refine ⟨_,_,_,_,step_sstore op stk (readOnly_of h path m),sstore_pos _ _ _ _,?_,
      Nat.le_refl _,regas h.env _,congrArg (·+1) h.pc,rfl,h.mem,h.ret,?_⟩
    · have := sstore_le (warm := p.journal.warmSlot p.env.owner (k.den ρ))
        (b := decide (k ∈ s.warm)) (fun m => h.warmSlot (of_decide_eq_true m))
        (p.journal.ledger.state.original p.env.owner (k.den ρ))
        (p.journal.ledger.state.current p.env.owner (k.den ρ)) (v.den ρ)
      simpa using this
    · change Links ρ _ (Execution.patch p.journal p.env.owner _)
      rw [h.owner]
      refine h.links.patch _ ?_ h.links.logs ?_ rfl rfl rfl
      · funext x
        change (if x = k.den ρ then v.den ρ else p.journal.ledger.state.current ρ.frame.owner x) = _
        rw [h.links.store]
        rfl
      intro a mem
      change (if a.den ρ = k.den ρ then true else p.journal.warmSlot ρ.frame.owner (a.den ρ)) = true
      split
      · rfl
      · next ne =>
        rcases List.mem_cons.mp mem with rfl | m
        · exact absurd rfl ne
        · exact h.links.warm a m
  · trivial

theorem log_sound (h : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) {n : Nat} (op : opcode p = n)
    (lo : 0xa0 ≤ n) (hi : n ≤ 0xa4) {off k : W} {r : List W} (st : s.stack = off :: k :: r) :
    (symLog s (n-0xa0) off k r).Sound ρ p := by
  have stk : p.cpu.stack = off.den ρ :: k.den ρ :: r.map (W.den ρ) := by rw [h.stack,st]; rfl
  unfold symLog
  split
  · trivial
  next enough =>
  have act := step_log op lo hi stk (by rw [List.length_map]; omega)
  split
  · next m =>
    rw [readOnly_of h path m] at act
    exact act
  split
  · next m =>
    rw [readOnly_of h path m] at act
    split
    · next l hl =>
      split
      · next d t g e =>
        obtain ⟨data,memory,price⟩ := Sym.view_den wf path (s := s) h.mem e
        rw [W.count_den wf path hl] at act
        refine ⟨_,_,_,_,act,by omega,by omega,Nat.le_refl _,regas h.env _,
          congrArg (·+1) h.pc,List.map_drop.symm,memory,h.ret,?_⟩
        change Links ρ _ (Execution.patch p.journal p.env.owner _)
        rw [h.owner]
        refine h.links.patch _ h.links.store ?_ h.links.warm rfl rfl rfl
        change p.journal.ledger.state.logs ++ _ = _
        rw [h.links.logs,List.append_assoc]
        congr 1
        simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
        congr 2
        simp only [SLog.den,data,List.map_take]
      · trivial
    · trivial
  · trivial

/-! ### Memory, control and the remaining instructions -/

theorem mem_one (ρ : Val) (b : Buf) (o k : Nat) :
    Mem.den ρ [⟨.buf b,o,k⟩] = slice (ρ.buf b) o k := by
  simp [Mem.den,Chunk.den,Src.den]

omit H in
theorem slice_slice (xs : EVM.Bytes) (o k : Nat) : slice (slice xs o k) 0 k = slice xs o k := by
  have := slice_all (slice xs o k)
  rwa [slice_length] at this

theorem pin_sound {w : W} {why : String} : (s.pin w why).Sound ρ p := by
  unfold Sym.pin; split <;> trivial

theorem copied_den (wf : ρ.WF) (path : s.holds ρ) {b : Buf} {src : W} {k : Nat} {m : Mem}
    (h : copied s.path b src k = some m) : m.den ρ = slice (ρ.buf b) (src.den ρ) k := by
  unfold copied at h
  split at h
  · next o e => cases h; rw [Mem.slice_den,mem_one,slice_slice,W.count_den wf path e]
  split at h
  · next r x e =>
    split at h <;> cases h
    next size =>
    rw [W.seat_den wf path e,size]
    simp only [placeDen,rootDen,W.den]
    rw [Mem.zeros_den,slice_pad,List.drop_eq_nil_of_le (Nat.le_add_right _ _)]
    simp
  · contradiction

/-- An instruction that writes `d` to memory and does nothing else. -/
theorem lay_sound (h : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) {cost : Nat} {dst : W} {d : Mem} {rest : List W}
    {xs : EVM.Bytes} (pos : 0 < cost)
    (act : step p = advance p (cost+expand p.cpu.memory (dst.den ρ) d.size) 0
      ⟨p.cpu.pc+1,rest.map (W.den ρ),put p.cpu.memory (dst.den ρ) xs⟩ p.journal)
    (same : xs = d.den ρ) : (s.lay cost dst d rest).Sound ρ p := by
  unfold Sym.lay
  split
  · next t g e =>
    obtain ⟨memory,price⟩ := Sym.fill_den wf path (s := s) h.mem e
    rw [← same] at memory
    exact ⟨_,_,_,_,act,by omega,by omega,Nat.le_refl _,regas h.env _,
      congrArg (·+1) h.pc,rfl,memory,h.ret,h.links.same rfl rfl rfl rfl rfl rfl⟩
  · exact pin_sound

omit H in
theorem memCost_max (a b : Nat) : memCost (max a b) ≤ max (memCost a) (memCost b) := by
  rcases Nat.le_total a b with le | le
  · rw [Nat.max_eq_right le]; exact Nat.le_max_right _ _
  · rw [Nat.max_eq_left le]; exact Nat.le_max_left _ _

omit H in
/-- To make memory longer in two steps costs at least as much as at once. -/
theorem expand_max (m : EVM.Bytes) (a b n : Nat) :
    expand m (max a b) n ≤ expand m b n + expand (Storage.extend m b n) a n := by
  by_cases zero : n = 0
  · unfold expand; rw [ite_eq_left zero]; exact Nat.zero_le _
  have grown : memCost (Storage.extend m b n).length ≤ max (memCost m.length) (memCost (b+n)) := by
    rw [extend_eq zero,List.length_append,List.length_replicate,
      show m.length + (b+n-m.length) = max m.length (b+n) by omega]
    exact memCost_max _ _
  unfold expand
  rw [ite_eq_right zero,ite_eq_right zero,ite_eq_right zero]
  have := memCost_mono (show max a b + n ≤ max (a+n) (b+n) by omega)
  have := memCost_max (a+n) (b+n)
  omega


theorem copy_sound (h : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) {b : Buf} {src : EVM.Bytes} (same : src = ρ.buf b)
    {d o k : W} {r : List W} (st : s.stack = d :: o :: k :: r)
    (act : ∀ {a b c : Nat} {r : List Nat}, p.cpu.stack = a :: b :: c :: r →
      step p = advance p (3+3*words c+expand p.cpu.memory a c) 0
        ⟨p.cpu.pc+1,r,put p.cpu.memory a (slice src b c)⟩ p.journal) :
    (symCopy s b d o k r).Sound ρ p := by
  have stk : p.cpu.stack = d.den ρ :: o.den ρ :: k.den ρ :: r.map (W.den ρ) := by
    rw [h.stack,st]; rfl
  have act := act stk
  unfold symCopy
  split
  · trivial
  split
  · next z hz =>
    have hz := W.count_den wf path hz
    have lay {m : Mem} (what : m.den ρ = slice src (o.den ρ) z) : (s.lay (3+3*words z) d m r).Sound ρ p :=
      lay_sound h wf path (by omega) (by rw [Mem.size_den ρ,what,slice_length,← hz]; exact act) (by rw [what,hz])
    split
    · next zero =>
      rw [hz,zero] at act
      refine ⟨_,_,_,_,act,by omega,?_,Nat.le_refl _,regas h.env _,congrArg (·+1) h.pc,rfl,?_,h.ret,
        h.links.same rfl rfl rfl rfl rfl rfl⟩
      · unfold expand; rw [ite_eq_left rfl]; decide
      · have : slice src (o.den ρ) 0 = [] := by simp [slice]
        rw [this]; exact h.mem
    split
    · next m data => exact lay (by rw [copied_den wf path data,same])
    split
    · trivial
    split
    · next z' =>
      refine lay ?_
      subst z'
      rw [Mem.toWord_den wf (w := .fetch b o) rfl,W.den,← read_slice,write_read _ _ (slice_length _ _ _),same]
    · trivial
  · split
    · trivial
    split
    · next x seat =>
      split
      · next t e =>
        have memory := Space.pour_den wf path (sp := s.space) h.mem e
        rw [← same,← W.seat_den wf path seat] at memory
        have top := peak_le wf path (some k)
        simp only [rootDen] at top
        have price := Space.rise_le wf path (sp := s.space) h.mem x top
        rw [← W.seat_den wf path seat] at price
        have := words_le top
        exact ⟨_,_,_,_,act,by omega,by omega,Nat.le_refl _,regas h.env _,
          congrArg (·+1) h.pc,rfl,memory,h.ret,h.links.same rfl rfl rfl rfl rfl rfl⟩
      · exact pin_sound
    · exact pin_sound

theorem etch_den (c : Code) (o k : Nat) : (c.etch o k).den ρ = slice (ρ.buf .code) o k := by
  have inside : ∀ h ∈ (c.holes.filter fun h => h.2 = 32 ∧ o ≤ h.1 ∧ h.1+32 ≤ o+k).map (·.1), o ≤ h ∧ h+32 ≤ o+k := fun h m => by
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    have := (List.mem_filter.mp mx).2
    exact (of_decide_eq_true this).2
  unfold Code.etch
  generalize ((c.holes.filter fun h => h.2 = 32 ∧ o ≤ h.1 ∧ h.1+32 ≤ o+k).map (·.1)) = hs at inside
  induction hs with
  | nil => exact mem_one _ _ _ _
  | cons h hs ih =>
    have ⟨low,high⟩ := inside h List.mem_cons_self
    have there : Mem.den ρ [⟨.word (.word .code h),0,32⟩] = slice (slice (ρ.buf .code) o k) (h-o) 32 := by
      have whole : Mem.den ρ [⟨.word (.word .code h),0,32⟩] = write 32 (W.den ρ (.word .code h)) := by
        simp only [Mem.den,List.flatMap_cons,List.flatMap_nil,List.append_nil,Chunk.den,Src.den]
        rw [write_part _ (by decide)]; simp
      rw [whole,W.den,← read_slice,write_read _ _ (slice_length _ _ _)]
      refine slice_ext (slice_length _ _ _) (slice_length _ _ _) fun i lt => ?_
      rw [slice_get,slice_get,slice_get,ite_eq_left lt,ite_eq_left lt,ite_eq_left (by omega),show o+(h-o+i) = h+i by omega]
      cases (ρ.buf .code)[h+i]? <;> rfl
    rw [List.foldr_cons,Mem.put_den,ih fun h m => inside h (List.mem_cons_of_mem _ m),there,put_same _ _ _ (by decide),
      extend_eq (by decide),slice_length,show h-o+32-k = 0 by omega]
    simp

theorem fetch_den {code : EVM.Bytes} (img : c.For code) {o k : Nat} (small : k ≤ 32) (fit : o+k ≤ c.bytes.size) (free : c.clear o k = true) :
    Chunk.den ρ ⟨.word (.lit (c.fetch o k)),32-k,k⟩ = slice code o k := by
  simp only [Chunk.den,Src.den,W.den]
  rw [write_part _ (by omega),show 32-(32-k)-k = 0 by omega,Nat.pow_zero,Nat.div_one,← img.push fit free]
  have lt : read k (code.drop o) < modulus := Nat.lt_of_lt_of_le (read_lt _ _)
    (Nat.pow_le_pow_right (by decide) small : 256^k ≤ 256^32)
  rw [Nat.mod_eq_of_lt lt,← read_slice,write_read _ _ (slice_length _ _ _)]

theorem known_den (img : c.For (ρ.buf .code)) (m : Mem) : (c.known m).den ρ = m.den ρ := by
  unfold Code.known Mem.den
  rw [List.flatMap_map]
  refine congrArg (List.flatMap · m) (funext fun x => ?_)
  split
  · next is =>
    split
    · next fit =>
      rw [fetch_den img fit.2.1 fit.2.2.1 fit.2.2.2]
      obtain ⟨src,off,len⟩ := x
      cases is; rfl
    · rfl
  · rfl
theorem code_sound (h : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) (img : c.For (Execution.image p))
    {d o k : W} {r : List W} (st : s.stack = d :: o :: k :: r)
    (act : ∀ {a b c : Nat} {r : List Nat}, p.cpu.stack = a :: b :: c :: r →
      step p = advance p (3+3*words c+expand p.cpu.memory a c) 0
        ⟨p.cpu.pc+1,r,put p.cpu.memory a (slice (Execution.image p) b c)⟩ p.journal) :
    (symCode c s d o k r).Sound ρ p := by
  have stk : p.cpu.stack = d.den ρ :: o.den ρ :: k.den ρ :: r.map (W.den ρ) := by
    rw [h.stack,st]; rfl
  unfold symCode
  split
  · next y z hy hz =>
    split
    · next fit =>
      obtain ⟨pos,small,fit,free⟩ := fit
      have act := act stk
      rw [W.count_den wf path hy,W.count_den wf path hz] at act
      have what : Mem.den ρ [⟨.word (.lit (c.fetch y z)),32-z,z⟩] = slice (Execution.image p) y z := by
        simp only [Mem.den,List.flatMap_cons,List.flatMap_nil,List.append_nil,Chunk.den,Src.den,W.den]
        rw [write_part _ (by omega),show 32-(32-z)-z = 0 by omega,Nat.pow_zero,Nat.div_one,← img.push fit free]
        have lt : read z ((Execution.image p).drop y) < modulus := Nat.lt_of_lt_of_le (read_lt _ _)
          (Nat.pow_le_pow_right (by decide) small : 256^z ≤ 256^32)
        rw [Nat.mod_eq_of_lt lt,← read_slice,write_read _ _ (slice_length _ _ _)]
      exact lay_sound h wf path (by omega) (by rw [Mem.size_den ρ,what,slice_length]; exact act) (by rw [what])
    split
    · have act := act stk
      rw [W.count_den wf path hy,W.count_den wf path hz] at act
      have what := (etch_den (ρ := ρ) c y z).trans (congrArg (slice · y z) h.image.symm)
      exact lay_sound h wf path (by omega) (by rw [Mem.size_den ρ,what,slice_length]; exact act) (by rw [what])
    · exact copy_sound h wf path h.image st act
  · next hz =>
    split
    · have act := act stk
      rw [W.count_den wf path hz] at act
      have what : Mem.den ρ [⟨.word (.fetch .code o),0,32⟩] = slice (Execution.image p) (o.den ρ) 32 := by
        rw [Mem.toWord_den wf (w := .fetch .code o) rfl,W.den,← read_slice,write_read _ _ (slice_length _ _ _),h.image]
      exact lay_sound h wf path (by omega) (by rw [Mem.size_den ρ,what,slice_length]; exact act) (by rw [what])
    · exact copy_sound h wf path h.image st act
  · exact copy_sound h wf path h.image st act

theorem move_sound (h : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) (op : opcode p = 0x5e)
    {d o k : W} {r : List W} (st : s.stack = d :: o :: k :: r) : (symMove s d o k r).Sound ρ p := by
  have stk : p.cpu.stack = d.den ρ :: o.den ρ :: k.den ρ :: r.map (W.den ρ) := by
    rw [h.stack,st]; rfl
  unfold symMove
  split
  · trivial
  split
  · next z hz =>
    have act := step_mcopy op stk
    rw [W.count_den wf path hz] at act
    split
    · next m t g e =>
      obtain ⟨data,memory,price⟩ := Sym.view_den wf path (s := s) h.mem e
      split
      · next u g' e' =>
        obtain ⟨memory',price'⟩ := Sym.fill_den wf path (s := s.laid t) memory e'
        rw [data] at memory'
        rw [Mem.size_den ρ,data,slice_length] at price'
        have := expand_max p.cpu.memory (d.den ρ) (o.den ρ) z
        exact ⟨_,_,_,_,act,by omega,by omega,Nat.le_refl _,regas h.env _,
          congrArg (·+1) h.pc,rfl,memory',h.ret,h.links.same rfl rfl rfl rfl rfl rfl⟩
      · exact pin_sound
    · exact pin_sound
  · exact pin_sound

omit H in
theorem byteLength_mono {x y : Nat} (h : x ≤ y) : byteLength x ≤ byteLength y := by
  unfold byteLength
  split
  · exact Nat.zero_le _
  next nz =>
  rw [ite_eq_right (by omega)]
  exact Nat.succ_le_succ (Nat.div_le_div_right ((Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le nz) h)))

theorem times_den {x : W} (small : x.den ρ < modulus) (n : Nat) : (x.times n).den ρ = power (x.den ρ) (n+1) := by
  induction n with
  | zero => rw [W.times,power,Nat.pow_one,Nat.mod_eq_of_lt small]
  | succ n ih => rw [W.times,W.mkBin_den,ih,Bin.eval,power,power,Nat.mod_mul_mod,← Nat.pow_succ]

theorem power_sound (h : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) (op : opcode p = 0x0a)
    {x y : W} {r : List W} (st : s.stack = x :: y :: r) : (symPower s x y r).Sound ρ p := by
  have stk : p.cpu.stack = x.den ρ :: y.den ρ :: r.map (W.den ρ) := by rw [h.stack,st]; rfl
  have act := pure_further (i := Pure.input p.env) op (show further 0x0a p.cpu.stack = _ by rw [stk]; rfl)
  unfold symPower
  split
  · split
    · next b hb =>
      have hb := W.known_den wf path hb
      split
      · refine h.step_ act (by omega) ?_ rfl (by rw [hb]; exact Nat.le_refl _)
        rw [List.map_cons,times_den (W.den_lt wf x),hb]
      · exact pin_sound
    · exact pin_sound
  next a ha =>
  have ha := W.known_den wf path ha
  split
  · next b hb =>
    have hb := W.known_den wf path hb
    refine h.step_ act (by omega) ?_ rfl (by rw [hb]; exact Nat.le_refl _)
    rw [List.map_cons,W.den,ha,hb]
    exact congrArg (· :: _) (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))).symm
  · split
    · next two =>
      obtain ⟨two,small⟩ := two
      have top := (y.range_has wf path 8).2
      have log : a.log2 < 256 := by
        have lt : a < 2^256 := ha ▸ W.den_lt wf x
        refine (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ?_
        rw [two]; exact lt
      have fit : a.log2 * y.den ρ < modulus := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ top) small
      refine h.step_ act (by omega) ?_ rfl
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (byteLength_mono top)) _)
      simp only [List.map_cons,W.mkBin_den,W.den,Bin.eval]
      rw [Nat.mod_eq_of_lt (Nat.lt_trans log (by decide)),Nat.mod_eq_of_lt fit,show 1 % modulus = 1 by decide,
        Nat.shiftLeft_eq,Nat.one_mul,Nat.pow_mul,two,ha,power]
      congr 1
      split
      · rfl
      · next far =>
        have : modulus = 2^256 := rfl
        rw [← two,← Nat.pow_mul,this]
        exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega))
    · exact pin_sound

theorem halt_sound (h : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) {k : Kind} {rev : Bool} {off n : W}
    (ne : k ≠ .fault) (exit : ∀ d, k.exit d = if rev then .reverted d else .returned d)
    (act : EVM.step (Execution.image p) (Pure.input p.env) p.cpu =
      .halt (expand p.cpu.memory (off.den ρ) (n.den ρ)) rev
        (slice p.cpu.memory (off.den ρ) (n.den ρ))) :
    (symHalt s k off n).Sound ρ p := by
  unfold symHalt
  split
  · next m hm =>
    split
    · next d t g e =>
      split
      · trivial
      obtain ⟨data,_,price⟩ := Sym.view_den wf path (s := s) h.mem e
      rw [W.count_den wf path hm] at act
      have goal : ∃ c, c ≤ g ∧ step p =
          if p.env.gas < c then .halt .exception 0
          else .halt (k.exit ((Out.parts d).den ρ)) (p.env.gas-c) := by
        refine ⟨_,price,?_⟩
        rw [Execution.step,EVM.Storage.step_halt act]
        simp only [exit,data,Out.den]
      cases k
      · exact goal
      · exact goal
      · exact absurd rfl ne
    · trivial
  · split
    · trivial
    split <;> try trivial
    next x seat =>
    split <;> try trivial
    next b e =>
    have data := whole_den h.mem.rooms e
    have ends := whole_fits h.mem.rooms e
    rw [← W.seat_den wf path seat] at data ends
    have free : expand p.cpu.memory (off.den ρ) (n.den ρ) = 0 := by
      unfold expand
      split
      · rfl
      · next some_ => exact Nat.sub_eq_zero_of_le (memCost_mono (ends some_))
    have goal : ∃ c, c ≤ 0 ∧ step p =
        if p.env.gas < c then .halt .exception 0
        else .halt (k.exit ((Out.whole b).den ρ)) (p.env.gas-c) := by
      refine ⟨_,Nat.le_of_eq free,?_⟩
      rw [Execution.step,EVM.Storage.step_halt act]
      simp only [exit,data,Out.den]
    cases k
    · exact goal
    · exact goal
    · exact absurd rfl ne

/-- RETURNDATACOPY. -/
theorem answer_sound (h : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) (op : opcode p = 0x3e)
    {d o k : W} {r : List W} (st : s.stack = d :: o :: k :: r) : (symAnswer s d o k r).Sound ρ p := by
  have stk : p.cpu.stack = d.den ρ :: o.den ρ :: k.den ρ :: r.map (W.den ρ) := by
    rw [h.stack,st]; rfl
  unfold symAnswer
  split
  · trivial
  next i ret =>
  have data : p.returnData = ρ.buf (.reply i) := by rw [h.ret,Sym.returned,ret]; rfl
  have copies (all : o.den ρ + k.den ρ ≤ p.returnData.length) : (symCopy s (.reply i) d o k r).Sound ρ p :=
    copy_sound h wf path data st fun {a b c r'} st' => by
      rw [stk] at st'; cases st'
      rw [step_returndatacopy op stk,ite_eq_right (Nat.not_lt.mpr all)]
  split
  · next whole =>
    refine copies ?_
    rw [W.count_den wf path whole.1,whole.2,data]
    exact Nat.le_of_eq (Nat.zero_add _)
  split <;> try trivial
  next y z hy hz =>
  split
  · trivial
  next lt =>
  have short : W.den ρ (.shorter i (y+z)) = if (ρ.buf (.reply i)).length < y+z then 1 else 0 := by
    unfold W.shorter
    rw [W.mkBin_den]
    change (if (ρ.buf (.reply i)).length < (y+z) % modulus then 1 else 0) = _
    rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_not_le lt) (by decide))]
  split
  · next yes =>
    have yes := W.decided_den wf path yes
    change W.den ρ _ ≠ 0 at yes
    rw [short] at yes
    change step p = .halt .exception 0
    rw [step_returndatacopy op stk]
    refine ite_eq_left ?_
    rw [W.count_den wf path hy,W.count_den wf path hz,data]
    split at yes
    · assumption
    · exact absurd rfl yes
  · next no =>
    have no := W.decided_den wf path no
    change W.den ρ _ = 0 at no
    rw [short] at no
    refine copies ?_
    rw [W.count_den wf path hy,W.count_den wf path hz,data]
    split at no
    · contradiction
    · omega
  · trivial

theorem jump_sound (h : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) (img : c.For (Execution.image p)) {g : Nat}
    {t : W} {r : List W} (pos : 0 < g)
    (act : t.den ρ ∈ jumpdests (Execution.image p) →
      EVM.step (Execution.image p) (Pure.input p.env) p.cpu =
        .next g ⟨t.den ρ,r.map (W.den ρ),p.cpu.memory⟩) : (symJump c s g t r).Sound ρ p := by
  unfold symJump
  split
  · next d ok =>
    rw [W.known_den wf path ok] at act
    split
    · next jump =>
      exact goes_pure (s := s) (t := {s with pc := d, stack := r}) h (act (img.dest jump)) pos
        rfl rfl h.mem rfl (fun l => l.same rfl rfl rfl rfl rfl rfl) (Nat.le_refl _)
    · trivial
  · exact pin_sound

theorem tstore_sound (h : At ρ s p) (path : s.holds ρ) (op : opcode p = 0x5d) {k v : W}
    {r : List W} (st : s.stack = k :: v :: r) (rw_ : Fact.readOnly false ∈ s.path) :
    Goes ρ p 100 0 {s.step r with twrites := (k,v) :: s.twrites} := by
  have stk : p.cpu.stack = k.den ρ :: v.den ρ :: r.map (W.den ρ) := by rw [h.stack,st]; rfl
  refine ⟨_,_,_,_,step_tstore op stk (readOnly_of h path rw_),by decide,Nat.le_refl _,
    Nat.le_refl _,regas h.env _,congrArg (·+1) h.pc,rfl,h.mem,h.ret,?_⟩
  have l := h.links
  have own := h.owner
  constructor
  · exact l.code
  · exact l.body
  · exact l.time
  · exact l.depth
  · exact l.balance
  · exact l.nonce
  · intro a ne
    refine ⟨(l.others a ne).1,Eq.trans ?_ (l.others a ne).2⟩
    funext x
    change (if a = p.env.owner ∧ x = k.den ρ then _ else _) = _
    rw [own]
    simp [ne]
  · exact l.store
  · funext x
    change (if ρ.frame.owner = p.env.owner ∧ x = k.den ρ then _ else _) = _
    rw [own,l.tstore]
    simp only [true_and]
    rfl
  · exact l.logs
  · exact l.warm
  · exact l.asks
  · exact l.peer

/-- The length of the code that answered last. -/
theorem size_sound (h : At ρ s p) (op : opcode p = 0x3b) {a : W} {r : List W} (st : s.stack = a :: r)
    {x : Sent} (last : x ∈ s.sent.head?) (same : x.target = a) (plain : x.made = none) :
    Goes ρ p 100 0 (s.step (.var (x.id+1) :: r)) := by
  have stk : p.cpu.stack = a.den ρ :: r.map (W.den ρ) := by rw [h.stack,st]; rfl
  have l := h.links
  obtain ⟨warm,size⟩ := l.peer x last plain
  rw [same] at warm size
  have act := step_extcodesize op stk
  rw [show p.journal.warm (Fin.ofNat _ (a.den ρ)) = true from warm,ite_eq_left rfl] at act
  refine ⟨100,0,_,_,act,by decide,Nat.le_refl _,Nat.le_refl _,
    regas h.env _,congrArg (·+1) h.pc,?_,h.mem,h.ret,
    ⟨l.code,l.body,l.time,l.depth,l.balance,l.nonce,l.others,l.store,l.tstore,l.logs,l.warm,l.asks,fun y m p => ?_⟩⟩
  · change _ :: _ = _ :: _
    rw [W.den,size]; rfl
  · obtain ⟨warm,size⟩ := l.peer y m p
    exact ⟨(Bool.or_eq_true ..).mpr (.inr warm),size⟩

/-- `ADDRESS BALANCE` is what SELFBALANCE gives. Code from before SELFBALANCE has it. -/
theorem purse_sound (h : At ρ s p) (op : opcode p = 0x31) {r : List W} (st : s.stack = .self :: r) {e : Nat}
    (ether : p.journal.ledger.balance p.env.owner = ρ.balance e) : Goes ρ p 2600 0 (s.step (.bal e :: r)) := by
  have stk : p.cpu.stack = p.env.owner.val :: r.map (W.den ρ) := by rw [h.stack,st,h.owner]; rfl
  have l := h.links
  have act := step_balance op stk
  rw [show (Fin.ofNat _ p.env.owner.val : Address) = p.env.owner from Fin.ext (Nat.mod_eq_of_lt p.env.owner.isLt)] at act
  refine ⟨if p.journal.warm p.env.owner then 100 else 2600,0,_,_,act,by split <;> decide,by split <;> decide,Nat.zero_le _,
    regas h.env _,congrArg (·+1) h.pc,?_,h.mem,h.ret,
    ⟨l.code,l.body,l.time,l.depth,l.balance,l.nonce,l.others,l.store,l.tstore,l.logs,l.warm,l.asks,fun y m p => ?_⟩⟩
  · change _ :: _ = _ :: _
    rw [ether,W.den]
  · obtain ⟨warm,size⟩ := l.peer y m p
    exact ⟨(Bool.or_eq_true ..).mpr (.inr warm),size⟩

/-- The length of the code of any account. -/
theorem other_size_sound (h : At ρ s p) (op : opcode p = 0x3b) {a : W} {r : List W} (st : s.stack = a :: r)
    (sized : ∀ a, (p.journal.ledger.code a).length < modulus) :
    Goes ρ p 2600 0 (s.step (.codeSize s.outer a :: r)) := by
  have stk : p.cpu.stack = a.den ρ :: r.map (W.den ρ) := by rw [h.stack,st]; rfl
  have l := h.links
  have act := step_extcodesize op stk
  refine ⟨if p.journal.warm (Fin.ofNat _ (a.den ρ)) then 100 else 2600,0,_,_,act,by split <;> decide,by split <;> decide,Nat.zero_le _,
    regas h.env _,congrArg (·+1) h.pc,?_,h.mem,h.ret,
    ⟨l.code,l.body,l.time,l.depth,l.balance,l.nonce,l.others,l.store,l.tstore,l.logs,l.warm,l.asks,fun y m p => ?_⟩⟩
  · change _ :: _ = _ :: _
    rw [W.den,Val.codeSize,← l.code,Nat.mod_eq_of_lt (sized _)]
  · obtain ⟨warm,size⟩ := l.peer y m p
    exact ⟨(Bool.or_eq_true ..).mpr (.inr warm),size⟩

theorem call_trivial (o : Outside) (static : Bool) (g a v i n out m : W) (r : List W) :
    (symCall o s static g a v i n out m r).Sound ρ p := by
  unfold symCall
  repeat' first
    | trivial
    | split
    | (unfold symAid; dsimp only)
    | (unfold symEcho; dsimp only)

open World.Calls in
theorem step_dial (op : opcode p = 0xf1 ∨ opcode p = 0xfa) : step p = match beginCall p with
    | .exception => .halt .exception 0
    | .refused q => .next q
    | .answered t a => .next (finishCall t a)
    | .entered t => .enter t
    | .unsupported => .unsupported := by
  unfold opcode at op
  rcases op with op | op <;>
    (rw [Execution.step,EVM.Storage.step,EVM.step]
     dsimp only
     rw [op]
     change extra p = _
     rw [extra]
     dsimp only
     rw [op] <;> rfl)

open World.Calls in
/-- A static frame cannot send ether. -/
theorem step_call_static {g a v i n out m : Nat} {r : List Nat} (op : opcode p = 0xf1)
    (st : p.cpu.stack = g :: a :: v :: i :: n :: out :: m :: r) (ro : p.env.readOnly = true) (some_ : v ≠ 0) :
    step p = .halt .exception 0 := by
  rw [step_dial (.inl op)]
  have begins : beginCall p = .exception := by
    have op' : ((p.journal.ledger.code p.env.codeAt)[p.cpu.pc]?.getD 0).toNat = 0xf1 := op
    have parsed : parse ((p.journal.ledger.code p.env.codeAt)[p.cpu.pc]?.getD 0) p.cpu.stack =
        .call ⟨.call v,Fin.ofNat _ a,g,i,n,out,m,r⟩ := by
      rw [st]; unfold parse; rw [op']; rfl
    have none_ : invoke p ⟨.call v,Fin.ofNat _ a,g,i,n,out,m,r⟩ = .exception := by
      unfold invoke
      dsimp only
      split
      · rfl
      · simp only [Frame.child,ro,Bool.true_and,bne_iff_ne,ne_eq,some_,not_false_eq_true,↓reduceIte]
    rw [begin_parsed parsed,none_]
  rw [begins]

theorem W.vanishes_den (wf : ρ.WF) (path : s.holds ρ) {v : W} (h : v.vanishes s.path = true) : v.den ρ = 0 := by
  have fact := W.decided_den wf path (of_decide_eq_true h)
  refine Classical.not_not.mp fun some_ => ?_
  have form := (v.cond_den wf).mp some_
  cases f : v.cond.2 <;> rw [f] at fact form
  · exact fact form
  · exact form fact

theorem ether_sound (h : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) (op : opcode p = 0xf1) {g a v i n out m : W} {r : List W}
    (st : s.stack = g :: a :: v :: i :: n :: out :: m :: r) {k : Move} (call : k.Sound ρ p) : (symEther s v k).Sound ρ p := by
  unfold symEther
  split
  · exact call
  split
  · next ro =>
    split
    · next some_ =>
      refine step_call_static (g := g.den ρ) (a := a.den ρ) (v := v.den ρ) (i := i.den ρ) (n := n.den ρ) (out := out.den ρ)
        (m := m.den ρ) (r := r.map (W.den ρ)) op (by rw [h.stack,st]; rfl) (readOnly_of h path ro) ((v.cond_den wf).mpr ?_)
      have fact := W.decided_den wf path some_
      cases f : v.cond.2 <;> rw [f] at fact <;> exact fact
    · trivial
  · trivial

theorem make_trivial (o : Outside) (v i n : W) (r : List W) : (symMake c o s v i n r).Sound ρ p := by
  unfold symMake
  repeat' first
    | trivial
    | split

theorem special_sound (h : At ρ s p) (wf : ρ.WF) (path : s.holds ρ)
    (sized : c.outside ≠ none → ∀ a, (p.journal.ledger.code a).length < modulus)
    (ether : p.journal.ledger.balance p.env.owner = ρ.balance (c.purse s))
    (ask : ∀ b, Storage.question p = some b → b ∈ ρ.asked)
    (img : c.For (Execution.image p)) : (symSpecial c s (opcode p) s.stack).Sound ρ p := by
  have stk := h.stack
  have inp : (Pure.input p.env).data = ρ.buf .data := by rw [h.env]; rfl
  have word {g : Nat} {w : W} {r : List W} {v : Nat} (pos : 0 < g) (same : v = w.den ρ)
      (act : EVM.step (Execution.image p) (Pure.input p.env) p.cpu =
        .next g ⟨p.cpu.pc+1,v :: r.map (W.den ρ),p.cpu.memory⟩) :
      Goes ρ p g 0 (s.step (w :: r)) :=
    h.step_ act pos (by rw [same]; rfl) rfl (Nat.le_refl _)
  generalize op : opcode p = n
  generalize st : s.stack = ws at stk ⊢
  have op' := op
  unfold opcode at op'
  unfold symSpecial
  split
  · -- STOP
    refine ⟨0,Nat.le_refl _,?_⟩
    have act : EVM.step (Execution.image p) (Pure.input p.env) p.cpu = .halt 0 false [] := by
      unfold EVM.step; dsimp only; rw [op'] <;> rfl
    rw [Execution.step,EVM.Storage.step_halt act]
    rfl
  · exact word (by decide) (W.sdiv_den (W.den_lt wf _) (W.den_lt wf _)).symm (pure_further op' (by rw [stk]; rfl))
  · exact word (by decide) (W.smod_den (W.den_lt wf _) (W.den_lt wf _)).symm (pure_further op' (by rw [stk]; rfl))
  · refine word (v := if _ = 0 then 0 else (_ + _) % _) (by decide) (by rw [W.den]) ?_
    unfold EVM.step; dsimp only; rw [op',stk] <;> rfl
  · refine word (v := if _ = 0 then 0 else (_ * _) % _) (by decide) (by rw [W.den]) ?_
    unfold EVM.step; dsimp only; rw [op',stk] <;> rfl
  · exact power_sound h wf path op st
  · -- SIGNEXTEND
    split
    · next k hk =>
      refine word (by decide) W.extend_den.symm (pure_further op' (by rw [stk,List.map_cons,W.known_den wf path hk]; rfl))
    · exact pin_sound
  · refine word (v := flag (_ = 0)) (by decide) (by rw [W.mkUn_den]; rfl) ?_
    unfold EVM.step; dsimp only; rw [op',stk] <;> rfl
  · refine word (v := modulus-1-_) (by decide) (by rw [W.mkUn_den]; rfl) ?_
    unfold EVM.step; dsimp only; rw [op',stk] <;> rfl
  · exact word (by decide) (W.sar_den (W.den_lt wf _)).symm (pure_further op' (by rw [stk]; rfl))
  · -- KECCAK256
    split
    · next k hk =>
      split
      · next d t g e =>
        split
        · trivial
        split
        · trivial
        split
        · next args ha =>
          have act := step_sha3 op stk
          obtain ⟨data,memory,price⟩ := Sym.view_den wf path (s := s) h.mem e
          rw [W.count_den wf path hk] at act
          refine ⟨_,_,_,_,act,by omega,by omega,Nat.le_refl _,regas h.env _,
            congrArg (·+1) h.pc,?_,memory,h.ret,?_⟩
          · change _ :: _ = _ :: _
            rw [W.den,Mem.toArgs_den wf ha,data]
          · have l := h.links
            refine ⟨l.code,l.body,l.time,l.depth,l.balance,l.nonce,l.others,l.store,l.tstore,
              l.logs,l.warm,?_,l.peer⟩
            intro a mem
            rcases List.mem_cons.mp mem with rfl | m
            · refine ask _ ?_
              rw [Mem.toArgs_den wf ha,data,← W.count_den wf path hk]
              simp only [Storage.question]
              rw [show ((Execution.image p)[p.cpu.pc]?.getD 0).toNat = 0x20 from op',stk]
              rfl
            · exact l.asks a m
        · trivial
      · trivial
    · trivial
  · -- CALLDATALOAD
    split
    · next o ho =>
      refine word (v := read 32 ((Pure.input p.env).data.drop o)) (by decide) ?_ ?_
      · rw [W.den,inp]
      · rw [← num_den (ρ := ρ) ho]
        unfold EVM.step; dsimp only; rw [op',stk] <;> rfl
    · next off _ _ _ =>
      refine word (v := read 32 ((Pure.input p.env).data.drop (off.den ρ))) (by decide) ?_ ?_
      · rw [W.den,inp]
      · unfold EVM.step; dsimp only; rw [op',stk] <;> rfl
  · -- CALLDATACOPY
    exact copy_sound h wf path inp st fun st => step_calldatacopy op st
  · -- CODECOPY
    refine code_sound h wf path img st fun st => step_pure ?_
    unfold EVM.step; dsimp only; rw [op',st] <;> rfl
  · -- EXTCODESIZE
    split
    · next e =>
      unfold Sym.answerer at e
      split at e
      · next x xs e' =>
        split at e
        · next same => cases e; exact size_sound h op st (by rw [e']; rfl) same.1 same.2
        · cases e
      · cases e
    · split
      · next e => exact other_size_sound h op st (sized (by rw [e]; nofun))
      · trivial
  · refine h.step_ (vals := List.map _ _) ?_ (by decide) rfl rfl (Nat.le_refl _)
    unfold EVM.step; dsimp only; rw [op',stk] <;> rfl
  · -- MLOAD
    rename_i off r
    split
    · trivial
    split
    · next d t g e =>
      split
      · next w hw =>
        obtain ⟨data,memory,price⟩ := Sym.view_den wf path (s := s) h.mem e
        have act : EVM.step (Execution.image p) (Pure.input p.env) p.cpu =
            .next (3+expand p.cpu.memory (off.den ρ) 32) ⟨p.cpu.pc+1,
              read 32 (p.cpu.memory.drop (off.den ρ)) :: r.map (W.den ρ),
              put p.cpu.memory (off.den ρ) (slice p.cpu.memory (off.den ρ) 32)⟩ := by
          unfold EVM.step; dsimp only; rw [op',stk] <;> rfl
        refine h.laid act (by omega) ?_ ?_ (by omega)
        · change _ :: _ = _ :: _
          rw [← read_slice,← data,← known_den (h.image ▸ img),Mem.toWord_read wf hw]
        · rw [put_same _ _ _ (by decide)]; exact memory
      · trivial
    · exact pin_sound
  · -- MSTORE
    split
    · trivial
    refine lay_sound h wf path (xs := write 32 _) (by decide) (step_pure ?_) (Mem.toWord_den wf (w := _) rfl).symm
    unfold EVM.step; dsimp only; rw [op',stk] <;> rfl
  · -- MSTORE8
    rename_i off v r
    split
    · trivial
    refine lay_sound h wf path (xs := write 1 (v.den ρ)) (by decide) (step_pure ?_) ?_
    · unfold EVM.step; dsimp only; rw [op',stk] <;> rfl
    · simp only [Mem.den,List.flatMap_cons,List.flatMap_nil,List.append_nil,Chunk.den,Src.den]
      rw [write_part _ (by decide),show 32-31-1 = 0 by decide,Nat.pow_zero,Nat.div_one]
  · exact sload_sound h wf path op st
  · exact store_sound h path op st
  · -- JUMP
    exact jump_sound h wf path img (by decide) fun mem => by
      unfold EVM.step; dsimp only; rw [op',stk]
      exact ite_eq_left mem
  · -- JUMPI
    rename_i d w r
    have act : EVM.step (Execution.image p) (Pure.input p.env) p.cpu =
        if w.den ρ = 0 then .next 10 ⟨p.cpu.pc+1,r.map (W.den ρ),p.cpu.memory⟩ else
        if d.den ρ ∈ jumpdests (Execution.image p) then
          .next 10 ⟨d.den ρ,r.map (W.den ρ),p.cpu.memory⟩ else .exception := by
      unfold EVM.step; dsimp only; rw [op',stk] <;> rfl
    have no (z : w.den ρ = 0) : Goes ρ p 10 0 (s.step r) := by
      rw [ite_eq_left z] at act
      exact h.step_ act (by decide) rfl rfl (Nat.le_refl _)
    have yes (z : w.den ρ ≠ 0) : (symJump c s 10 d r).Sound ρ p := by
      rw [ite_eq_right z] at act
      exact jump_sound h wf path img (by decide) fun mem => act.trans (ite_eq_left mem)
    split
    · next e => exact no (num_den e)
    · next n ne e => exact yes (by rw [num_den (ρ := ρ) e]; exact fun z => ne z)
    have form := w.cond_den wf
    split
    · next b e =>
      have fact := W.decided_den wf path e
      split
      · next same =>
        refine yes (form.mpr ?_)
        cases f : w.cond.2 <;> rw [f] at same <;> subst same <;> exact fact
      · next differ =>
        refine no (Classical.not_not.mp fun z => ?_)
        have z := form.mp z
        cases f : w.cond.2 <;> rw [f] at differ z <;> cases b <;>
          first | exact absurd rfl differ | exact fact z | exact z fact
    · trivial
  · exact step_gas op
  · refine h.step_ (vals := List.map _ _) ?_ (by decide) rfl rfl (Nat.le_refl _)
    unfold EVM.step; dsimp only; rw [op',stk] <;> rfl
  · -- TLOAD
    refine ⟨_,_,_,_,step_tload op stk,by decide,Nat.le_refl _,Nat.le_refl _,regas h.env _,
      congrArg (·+1) h.pc,?_,h.mem,h.ret,h.links.same rfl rfl rfl rfl rfl rfl⟩
    change _ :: _ = _ :: _
    congr 1
    rw [Writes.load_den wf path _ (ρ.tstore s.epoch) (fun _ => by rw [W.den]),h.owner,h.links.tstore]
  · -- TSTORE
    split
    · next m => exact step_tstore_static op stk (readOnly_of h path m)
    split
    · next m => exact tstore_sound h path op st m
    · trivial
  · exact move_sound h wf path op st
  · split
    · exact make_trivial ..
    · trivial
  · split
    · exact ether_sound h wf path op st (call_trivial ..)
    · trivial
  · split
    · exact call_trivial ..
    · trivial
  · refine halt_sound h wf path (rev := false) (by decide) (fun _ => rfl) ?_
    unfold EVM.step; dsimp only; rw [op',stk] <;> rfl
  · refine halt_sound h wf path (rev := true) (by decide) (fun _ => rfl) ?_
    unfold EVM.step; dsimp only; rw [op',stk] <;> rfl
  · -- INVALID
    have act : EVM.step (Execution.image p) (Pure.input p.env) p.cpu = .exception := by
      unfold EVM.step; dsimp only; rw [op'] <;> rfl
    change step p = _
    rw [Execution.step,EVM.Storage.step_exception act]
  · unfold symRare
    split
    · split
      · next same => subst same; exact purse_sound h op st ether
      · trivial
    · exact answer_sound h wf path op st
    · trivial

theorem step_sound (h : At ρ s p) (wf : ρ.WF) (path : s.holds ρ)
    (sized : c.outside ≠ none → ∀ a, (p.journal.ledger.code a).length < modulus)
    (ether : p.journal.ledger.balance p.env.owner = ρ.balance (c.purse s))
    (ask : ∀ b, Storage.question p = some b → b ∈ ρ.asked)
    (img : c.For (Execution.image p)) : (symStep c s).Sound ρ p := by
  unfold symStep
  split
  · trivial
  next b at_ =>
  have op := h.op img at_
  have op' := op
  unfold opcode at op'
  dsimp only
  split
  · next o g e =>
    split
    · next st => exact bin_sound h (by rw [op]; exact e) st
    · trivial
  split
  · next e =>
    obtain ⟨code,whole,small⟩ := e
    obtain ⟨paid,floor,cpu,k,act,pos,le,leg,at'⟩ := nullary_sound h ether (w := .size .code) (g := 2) (by rw [op,code]; rfl)
    refine ⟨paid,floor,cpu,k,act,pos,le,leg,at'.env,at'.pc,at'.stack.trans ?_,at'.mem,at'.ret,
      at'.links.same rfl rfl rfl rfl rfl rfl⟩
    change W.den ρ (.size .code) :: _ = W.den ρ (.lit c.bytes.size) :: _
    rw [W.den,W.den,Nat.mod_eq_of_lt small,← img.size whole,h.image]
  split
  · next w g e => exact nullary_sound h ether (by rw [op]; exact e)
  split
  · next r =>
    split
    · next fit =>
      refine goes_pure (s := s) (t := {s with pc := _, stack := _}) h
        (pure_push op' r.1 r.2) (by decide) (congrArg (·+1+(b.toNat-0x5f)) h.pc) ?_ h.mem rfl
        (fun l => l.same rfl rfl rfl rfl rfl rfl) (Nat.le_refl _)
      change _ :: _ = _ :: _
      rw [h.stack,h.pc]
      congr 1
      unfold Code.pushed
      split
      · next free =>
        rw [img.push fit free,W.den]
        refine (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (read_lt _ _) ?_)).symm
        exact (Nat.pow_le_pow_right (by decide) (show b.toNat-0x5f ≤ 32 by omega) :
          256^(b.toNat-0x5f) ≤ 256^32)
      · rw [h.image,W.word_cut wf (by omega)]
    · trivial
  split
  · next r =>
    split
    · next x e =>
      refine h.step_ (stack := x :: s.stack)
        (pure_dup (x := x.den ρ) op' r.1 r.2 ?_) (by decide) ?_ rfl (Nat.le_refl _)
      · rw [h.stack,List.getElem?_map,e]; rfl
      · rw [h.stack]; rfl
    · trivial
  split
  · next r =>
    split
    · next x tl y st e =>
      have stk : p.cpu.stack = x.den ρ :: tl.map (W.den ρ) := by rw [h.stack,st]; rfl
      refine h.step_ (stack := (s.stack.set 0 y).set (b.toNat-0x8f) x)
        (pure_swap (y := y.den ρ) op' r.1 r.2 stk ?_) (by decide) ?_ rfl (Nat.le_refl _)
      · rw [← List.map_cons,← st,List.getElem?_map,e]; rfl
      · rw [List.map_set,List.map_set,st]; rfl
    · trivial
  split
  · next r =>
    split
    · next st => exact log_sound h wf path op r.1 r.2 st
    · trivial
  · rw [← op]; exact special_sound h wf path sized ether ask img

theorem Query.total (ρ : Val) (q : Query) : (q.fact true).holds ρ ∨ (q.fact false).holds ρ := by
  cases q with
  | test w => exact (Decidable.em (w.den ρ = 0)).symm
  | readOnly => simp only [Query.fact,Fact.holds]; cases ρ.frame.readOnly <;> simp

end Hence.Core.Exec
