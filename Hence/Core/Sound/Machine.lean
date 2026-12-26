import Hence.World.ExecutionHistory
import Hence.World.Fuel

/-! What the machine guarantees to every frame it enters.

Ether is neither made nor destroyed by a call tree, and memory is paid for. So
the value, the length of the input and the gas of every frame are machine
words. No contract has to assume this about its callers. -/
namespace Hence.Core.Sound
open EVM (Bytes Hash modulus memCost)
open World hiding Bytes
open World.Calls World.Execution

/-! ### Ether -/

def total (b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total b n + b n

theorem total_set (b : Nat → Nat) (a x n : Nat) :
    total (fun k => if k = a then x else b k) n + (if a < n then b a else 0) =
      total b n + if a < n then x else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    by_cases h : n = a
    · subst h
      simp only [Nat.lt_irrefl,↓reduceIte,Nat.lt_succ_self] at ih ⊢
      omega
    · rw [ite_eq_right h]
      by_cases low : a < n
      · rw [ite_eq_left low,ite_eq_left low] at ih
        rw [ite_eq_left (Nat.lt_succ_of_lt low),ite_eq_left (Nat.lt_succ_of_lt low)]
        omega
      · rw [ite_eq_right low,ite_eq_right low] at ih
        rw [ite_eq_right (by omega),ite_eq_right (by omega)]
        omega

theorem le_total (b : Nat → Nat) {a n : Nat} (h : a < n) : b a ≤ total b n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [total]
    by_cases e : a = n
    · subst e; omega
    · have := ih (by omega); omega

def held (l : Address → Nat) (k : Nat) : Nat := if h : k < 2^160 then l ⟨k,h⟩ else 0

/-- All ether in the world. -/
@[irreducible] def supply (l : Address → Nat) : Nat := total (held l) (2^160)

theorem le_supply (l : Address → Nat) (a : Address) : l a ≤ supply l := by
  have := le_total (held l) a.isLt
  unfold supply
  rwa [held,dite_eq_left a.isLt] at this

private theorem held_set (l : Address → Nat) (a : Address) (x : Nat) :
    held (fun b => if b = a then x else l b) = fun k => if k = a.val then x else held l k := by
  funext k
  unfold held
  by_cases h : k < 2^160
  · simp only [dite_eq_left h,Fin.ext_iff]
  · rw [dite_eq_right h,dite_eq_right h,ite_eq_right (fun e : k = a.val => h (e ▸ a.isLt))]

private theorem supply_set (l : Address → Nat) (a : Address) (x : Nat) :
    supply (fun b => if b = a then x else l b) + l a = supply l + x := by
  have := total_set (held l) a.val x (2^160)
  rw [ite_eq_left a.isLt,ite_eq_left a.isLt,←held_set,held,dite_eq_left a.isLt] at this
  unfold supply
  exact this

/-- One account owns everything. -/
theorem supply_only (a : Address) (x : Nat) : supply (fun b => if b = a then x else 0) = x := by
  have none_ (n : Nat) : total (held fun _ => 0) n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [total,ih]
      unfold held
      split <;> rfl
  have := supply_set (fun _ => 0) a x
  have empty : supply (fun _ : Address => 0) = 0 := by unfold supply; exact none_ _
  omega

theorem supply_transfer {S : Type} (l : Ledger S) {src dst : Address} {v : Nat}
    (funds : v ≤ l.balance src) : supply (l.transfer src dst v).balance = supply l.balance := by
  unfold Ledger.transfer
  split
  · rfl
  next real =>
    have ne : dst ≠ src := fun e => real (.inr e.symm)
    have one := supply_set l.balance dst (l.balance dst + v)
    have two := supply_set (fun b => if b = dst then l.balance dst + v else l.balance b) src
      (l.balance src - v)
    rw [ite_eq_right ne.symm] at two
    dsimp only
    omega

/-! ### Memory -/

private theorem words_mono {a b : Nat} (h : a ≤ b) : EVM.words a ≤ EVM.words b := by
  unfold EVM.words; omega

private theorem cost_mono {a b : Nat} (h : a ≤ b) : memCost a ≤ memCost b := by
  have w := words_mono h
  have := Nat.pow_le_pow_left w 2
  unfold memCost
  have := Nat.div_le_div_right (c := 512) this
  omega

/-- Memory that was paid for is short: the price grows with the square of the length. -/
theorem length_short {n : Nat} (h : memCost n < 2^64) : n < 2^42 := by
  refine Nat.lt_of_not_le fun big => absurd (cost_mono big) (Nat.not_le_of_lt (Nat.lt_of_lt_of_le h ?_))
  decide

theorem length_lt {n : Nat} (h : memCost n < 2^64) : n < 2^64 := Nat.lt_trans (length_short h) (by decide)

theorem slice_length (xs : Bytes) (off n : Nat) : (EVM.slice xs off n).length = n := by
  simp only [EVM.slice,List.length_append,List.length_take,List.length_drop,List.length_replicate]
  omega

private theorem put_length (m : Bytes) (off : Nat) (d : Bytes) :
    (EVM.put m off d).length ≤ if d.length = 0 then m.length else max m.length (off + d.length) := by
  unfold EVM.put
  cases d with
  | nil => simp
  | cons x d =>
    simp only [List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,List.length_append,slice_length,
      List.length_drop,List.length_cons]
    split <;> omega

private theorem grow {m : Bytes} {off n len : Nat}
    (h : len ≤ if n = 0 then m.length else max m.length (off+n)) :
    memCost len ≤ memCost m.length + EVM.expand m off n := by
  unfold EVM.expand
  split at h
  next z => rw [ite_eq_left z]; exact cost_mono h
  next z =>
    rw [ite_eq_right z]
    rcases Nat.le_total m.length (off+n) with le | le
    · rw [Nat.max_eq_right le] at h
      have := cost_mono h
      omega
    · rw [Nat.max_eq_left le] at h
      have := cost_mono h
      omega

private theorem grow_put (m : Bytes) (off n : Nat) (d : Bytes) (len : d.length = n) :
    memCost (EVM.put m off d).length ≤ memCost m.length + EVM.expand m off n :=
  grow (len ▸ put_length m off d)

theorem grow_extend (m : Bytes) (off n : Nat) :
    memCost (EVM.Storage.extend m off n).length ≤ memCost m.length + EVM.expand m off n := by
  apply grow
  unfold EVM.Storage.extend
  split
  next h => rcases h with h | h <;> split <;> omega
  next h =>
    rw [ite_eq_right (fun z => h (.inl z)),List.length_append,List.length_replicate]
    omega

/-- A copy within the memory makes it grow over both ranges. -/
private theorem grow_move (m : Bytes) (dst src n : Nat) (d : Bytes) (len : d.length = n) :
    memCost (EVM.put (EVM.Storage.extend m src n) dst d).length ≤ memCost m.length + EVM.expand m (max dst src) n := by
  apply grow
  have := put_length (EVM.Storage.extend m src n) dst d
  rw [len] at this
  have low := Nat.le_max_left dst src
  have high := Nat.le_max_right dst src
  generalize max dst src = top at *
  unfold EVM.Storage.extend at this ⊢
  by_cases z : n = 0
  · rw [ite_eq_left z] at this ⊢; rw [ite_eq_left (.inl z)] at this ⊢; exact this
  rw [ite_eq_right z] at this ⊢
  split at this
  next h => rw [ite_eq_left h]; omega
  next h =>
    rw [ite_eq_right h]
    rw [List.length_append,List.length_replicate] at this
    omega

section

private def Paid (f : EVM.Frame) : EVM.Action → Prop
  | .next c g => memCost g.memory.length ≤ memCost f.memory.length + c
  | _ => True

private def PaidS (f : EVM.Frame) : EVM.Storage.Action → Prop
  | .next c _ g _ => memCost g.memory.length ≤ memCost f.memory.length + c
  | _ => True

variable {f : EVM.Frame} {c g pc : Nat} {xs : List Nat} {s : EVM.Storage.State}

private theorem Paid.same : Paid f (.next c ⟨pc,xs,f.memory⟩) := Nat.le_add_right _ _
private theorem Paid.put {off n : Nat} {d : Bytes} (len : d.length = n) :
    Paid f (.next (c + EVM.expand f.memory off n) ⟨pc,xs,EVM.put f.memory off d⟩) := by
  have := grow_put f.memory off n d len
  change memCost (EVM.put f.memory off d).length ≤ _ + (_ + _)
  omega
private theorem Paid.move {dst src n : Nat} {d : Bytes} (len : d.length = n) :
    Paid f (.next (c + EVM.expand f.memory (max dst src) n) ⟨pc,xs,EVM.put (EVM.Storage.extend f.memory src n) dst d⟩) := by
  have := grow_move f.memory dst src n d len
  change memCost (EVM.put (EVM.Storage.extend f.memory src n) dst d).length ≤ _ + (_ + _)
  omega
private theorem Paid.halt {r : Bool} {d : Bytes} : Paid f (.halt c r d) := trivial
private theorem Paid.fail : Paid f .exception := trivial
private theorem Paid.other : Paid f .unsupported := trivial
private theorem PaidS.same : PaidS f (.next c g ⟨pc,xs,f.memory⟩ s) := Nat.le_add_right _ _
private theorem PaidS.extend {off n : Nat} :
    PaidS f (.next (c + EVM.expand f.memory off n) g ⟨pc,xs,EVM.Storage.extend f.memory off n⟩ s) := by
  have := grow_extend f.memory off n
  change memCost (EVM.Storage.extend f.memory off n).length ≤ _ + (_ + _)
  omega
private theorem PaidS.fail : PaidS f .exception := trivial
private theorem PaidS.other : PaidS f .unsupported := trivial

attribute [local irreducible] Paid PaidS

private theorem paid (code : Bytes) (i : EVM.Input) (f : EVM.Frame) :
    Paid f (EVM.step code i f) := by
  unfold EVM.step
  dsimp only
  split <;> repeat' first
    | exact Paid.same
    | exact Paid.halt
    | exact Paid.fail
    | exact Paid.other
    | exact Paid.put (slice_length ..)
    | exact Paid.put (EVM.write_length ..)
    | exact Paid.move (slice_length ..)
    | split

private theorem paidS [H : Hash] (code : Bytes) (i : EVM.Input) (e : EVM.Storage.Env)
    (f : EVM.Frame) (s : EVM.Storage.State) : PaidS f (EVM.Storage.step code i e f s) := by
  have pure := paid code i f
  unfold EVM.Storage.step
  cases h : EVM.step code i f <;> rw [h] at pure
  · unfold Paid at pure; unfold PaidS; exact pure
  · unfold PaidS; trivial
  · exact PaidS.fail
  change PaidS f (EVM.Storage.extra _ _ _ _)
  unfold EVM.Storage.extra
  dsimp only
  split <;> repeat' first
    | exact PaidS.same
    | exact PaidS.fail
    | exact PaidS.other
    | exact PaidS.extend
    | split

/-- One instruction of a constructor pays for the memory that it adds. -/
theorem storage_paid [H : Hash] {code : Bytes} {i : EVM.Input} {e : EVM.Storage.Env} {f b : EVM.Frame}
    {s u : EVM.Storage.State} {cost guard : Nat} (h : EVM.Storage.step code i e f s = .next cost guard b u) :
    memCost b.memory.length ≤ memCost f.memory.length + cost := by
  have := paidS code i e f s
  rw [h] at this
  unfold PaidS at this
  exact this

end

/-! ### Processes -/

/-- The most gas that a frame can have when so many calls are open around it. A transaction has at most 2^35, about
a thousand times what Ethereum allows for one. Each call costs at least 100 and keeps a 64th. -/
def allowance : Nat → Nat
  | 0 => 2^35
  | d+1 => (allowance d - 100) - (allowance d - 100)/64

theorem allowance_step {g n : Nat} (d : Nat) (le : g ≤ allowance d) (less : n + 100 ≤ g) : n - n/64 ≤ allowance (d+1) := by
  unfold allowance; omega

theorem allowance_le (d : Nat) : allowance d ≤ 2^35 := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => unfold allowance; omega

private theorem allowance_add (n : Nat) {d a b : Nat} (le : allowance d ≤ a)
    (go : n.fold (fun _ _ g => (g-100) - (g-100)/64) a = b) : allowance (d+n) ≤ b := by
  subst go
  induction n with
  | zero => exact le
  | succ n ih =>
    rw [Nat.fold_succ]
    change (allowance (d+n) - 100) - (allowance (d+n) - 100)/64 ≤ _
    omega

/-- As deep as the machine allows, nobody has the gas for one more call. -/
theorem allowance_deep {d : Nat} (deep : 1024 ≤ d) : allowance d < 100 := by
  have here : allowance (0+1024) ≤ 0 := allowance_add 1024 (Nat.le_refl _) (by decide +kernel)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le deep
  clear deep
  induction n with
  | zero => exact Nat.lt_of_le_of_lt here (by decide)
  | succ n ih => change (allowance (1024+n) - 100) - (allowance (1024+n) - 100)/64 < 100; omega

/-- What holds at every instruction. Gas and paid memory never grow together. -/
structure Fit (p : Process) : Prop where
  ether : supply p.journal.ledger.balance < modulus
  gas : p.env.gas + memCost p.cpu.memory.length < 2^64
  deep : p.env.gas ≤ allowance p.journal.depth
  value : p.env.value < modulus

/-- What holds at the start of every frame. -/
structure Sane (j : State) (f : Frame) : Prop where
  ether : supply j.ledger.balance < modulus
  gas : f.gas ≤ allowance j.depth
  value : f.value < modulus
  /-- Between contracts this follows from the gas, see `Fit.enter`. -/
  data : f.data.length < 2^64

variable {p q : Process} {t : Call} {j : State} {f : Frame} {a : Outcome}

theorem Sane.small (h : Sane j f) : f.gas < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans h.gas (allowance_le _)) (by decide)

theorem Sane.start (h : Sane j f) : Fit (Execution.start j f) :=
  ⟨h.ether,by change f.gas + memCost 0 < _; exact h.small,h.gas,h.value⟩

theorem Fit.shallow (h : Fit p) (rich : 100 ≤ p.env.gas) : p.journal.depth + 1 ≤ 1024 := by
  have := h.deep
  by_cases deep : 1024 ≤ p.journal.depth
  · have := allowance_deep deep; omega
  · omega

private def Moves (p : Process) : Action → Prop
  | .next q => supply q.journal.ledger.balance = supply p.journal.ledger.balance ∧
      q.env.gas + memCost q.cpu.memory.length ≤ p.env.gas + memCost p.cpu.memory.length ∧
      q.env.value = p.env.value ∧ q.env.gas ≤ p.env.gas ∧ q.journal.depth = p.journal.depth
  | _ => True

private theorem advance_moves {cost guard : Nat} {cpu : EVM.Frame} {k : State}
    (same : supply k.ledger.balance = supply p.journal.ledger.balance) (deep : k.depth = p.journal.depth)
    (mem : memCost cpu.memory.length ≤ memCost p.cpu.memory.length + cost) :
    Moves p (advance p cost guard cpu k) := by
  unfold advance
  split
  · trivial
  next go =>
    refine ⟨same,?_,rfl,Nat.sub_le _ _,deep⟩
    change p.env.gas - cost + memCost cpu.memory.length ≤ _
    omega

private theorem copy_moves (bs : Bytes) (dst off size : Nat) (rest : List Nat) :
    Moves p (copy p bs dst off size rest) := by
  unfold copy
  dsimp only
  split
  · trivial
  refine advance_moves rfl rfl ?_
  dsimp only
  have := grow_put p.cpu.memory dst size (EVM.slice bs off size) (slice_length ..)
  omega

private theorem frame_memory (p : Process) (m : Message) :
    p.cpu.memory.length ≤ m.memorySize p.cpu.memory ∧
    m.inOffset * 0 + (if m.inSize = 0 then 0 else m.inOffset + m.inSize) ≤ m.memorySize p.cpu.memory ∧
    (if m.outSize = 0 then 0 else m.outOffset + m.outSize) ≤ m.memorySize p.cpu.memory := by
  unfold Message.memorySize endOf EVM.words
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem grown (p : Process) (m : Message) :
    memCost (m.memorySize p.cpu.memory) + 100 ≤ memCost p.cpu.memory.length + overhead p m := by
  have := cost_mono (frame_memory p m).1
  unfold overhead
  dsimp only
  split <;> omega

private theorem settled_memory (t : Call) (a : Outcome)
    (room : (if t.msg.outSize = 0 then 0 else t.msg.outOffset + t.msg.outSize) ≤
      t.suspended.cpu.memory.length) :
    (finishCall t a).cpu.memory.length ≤ t.suspended.cpu.memory.length := by
  change (EVM.put _ _ _).length ≤ _
  have := put_length t.suspended.cpu.memory t.msg.outOffset ((data a.exit).take t.msg.outSize)
  rw [List.length_take] at this
  split at this <;> split at room <;> omega

private theorem fee (p : Process) (m : Message) : stipend m + memCost (m.memorySize p.cpu.memory) ≤
    overhead p m + memCost p.cpu.memory.length := by
  have := cost_mono (frame_memory p m).1
  unfold stipend overhead
  dsimp only
  split <;> split <;> omega

private theorem refused_moves (h : beginCall p = .refused q) : Moves p (.next q) := by
  replace h := begin_refused h
  unfold dial at h
  dsimp only at h
  split at h <;> try contradiction
  next msg _ =>
    simp only [invoke] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    injection h with h
    rw [←h]
    refine ⟨rfl,?_,rfl,by
      have cover := fee p msg
      have small := cost_mono (frame_memory p msg).1
      change p.env.gas - overhead p msg - forwarded _ msg.requested + (forwarded _ msg.requested + stipend msg) ≤ _
      unfold forwarded
      omega,rfl⟩
    refine Nat.le_trans (Nat.add_le_add_left (cost_mono (settled_memory _ _ (by
      dsimp only; rw [slice_length]; exact (frame_memory p msg).2.2))) _) ?_
    dsimp only
    rw [slice_length]
    have cover := fee p msg
    change p.env.gas - overhead p msg - forwarded _ msg.requested +
      (forwarded _ msg.requested + stipend msg) + _ ≤ _
    unfold forwarded
    omega

private theorem answered_moves {t : Call} {a : Outcome} (h : beginCall p = .answered t a) :
    Moves p (.next (finishCall t a)) := by
  have it := answered h
  have facts := dialled it.dials
  have ⟨env,cpu⟩ := dialled_shape it.dials
  have room := (frame_memory p t.msg).2.2
  have long : t.suspended.cpu.memory.length = t.msg.memorySize p.cpu.memory := by rw [cpu]; exact slice_length ..
  have small := cost_mono (settled_memory t a (by rw [long]; exact room))
  have left := it.gas
  have afford := facts.affordable
  rw [frame_gas facts.dispatch] at left
  have cover := fee p t.msg
  refine ⟨by rw [it.journal]; rfl,?_,show t.suspended.env.value = _ by rw [env],?_,by rw [it.journal]; rfl⟩
  rotate_left
  · have small := cost_mono (frame_memory p t.msg).1
    change t.suspended.env.gas + a.gasLeft ≤ _
    rw [facts.reserved]
    unfold forwarded at left ⊢
    omega
  rw [long] at small
  change t.suspended.env.gas + a.gasLeft + _ ≤ _
  rw [facts.reserved]
  unfold forwarded at left ⊢
  omega

private theorem extra_moves : Moves p (extra p) := by
  unfold extra
  dsimp only
  split <;> first
    | exact advance_moves rfl rfl (Nat.le_add_right _ _)
    | exact copy_moves ..
    | trivial
    | skip
  all_goals split <;> first
    | exact advance_moves rfl rfl (Nat.le_add_right _ _)
    | exact copy_moves ..
    | trivial
    | exact refused_moves (by assumption)
    | exact answered_moves (by assumption)

variable [H : Hash]

private theorem step_moves (p : Process) : Moves p (step p) := by
  have pay := paidS (image p) (Pure.input p.env) (context p.journal p.env) p.cpu
    (project p.journal p.env.owner)
  unfold step
  split
  next eq => rw [eq] at pay; exact advance_moves rfl rfl pay
  · split <;> trivial
  · trivial
  · exact extra_moves

theorem Fit.next (h : Fit p) (move : step p = .next q) : Fit q := by
  have := step_moves p
  rw [move] at this
  exact ⟨this.1 ▸ h.ether,Nat.lt_of_le_of_lt this.2.1 h.gas,this.2.2.2.2 ▸ Nat.le_trans this.2.2.2.1 h.deep,this.2.2.1 ▸ h.value⟩

theorem supply_next (move : step p = .next q) :
    supply q.journal.ledger.balance = supply p.journal.ledger.balance := by
  have := step_moves p
  rw [move] at this
  exact this.1

theorem supply_enter (move : step p = .enter t) :
    supply t.entry.ledger.balance = supply p.journal.ledger.balance ∧
    supply t.suspended.journal.ledger.balance = supply p.journal.ledger.balance := by
  have e := entered (entered_step move)
  have same : supply t.suspended.journal.ledger.balance = supply p.journal.ledger.balance := by
    rw [e.touch]; rfl
  refine ⟨?_,same⟩
  rw [←same]
  apply supply_transfer
  rw [e.owner,e.touch]
  exact e.funds

private theorem supply_drive {fuel : Nat} (done : drive j fuel p = some a)
    (now : supply p.journal.ledger.balance = supply j.ledger.balance) :
    supply a.pending.ledger.balance = supply j.ledger.balance := by
  induction fuel generalizing j p a with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at done
    cases act : step p with
    | unsupported => rw [act] at done; contradiction
    | halt e left =>
      rw [act] at done
      cases done
      unfold close
      dsimp only
      split
      · exact now
      · rfl
    | next q => rw [act] at done; exact ih done ((supply_next act).trans now)
    | enter t =>
      rw [act] at done
      dsimp only at done
      split at done
      · contradiction
      cases child : drive t.entry n (start t.entry t.child) with
      | none => rw [child] at done; contradiction
      | some b =>
        rw [child] at done
        have ⟨entry,paused⟩ := supply_enter act
        refine ih (p := resume t b) done ?_
        change supply (b.finish t.suspended.journal).ledger.balance = _
        unfold Attempt.finish
        split
        · exact (ih child rfl).trans (entry.trans now)
        · exact paused.trans now

/-- A call moves ether and never makes any. -/
theorem supply_run (done : run j f = some a) :
    supply a.pending.ledger.balance = supply j.ledger.balance := by
  unfold run at done
  split at done
  · contradiction
  · exact supply_drive done rfl

/-- The receiver of a payment has at least what was paid. -/
theorem transfer_held {S : Type} (l : Ledger S) {src dst : Address} {v : Nat} (funds : v ≤ l.balance src) :
    v ≤ (l.transfer src dst v).balance dst := by
  unfold Ledger.transfer
  split
  next none_ =>
    rcases none_ with rfl | rfl
    · exact Nat.zero_le _
    · exact funds
  next pays =>
    dsimp only
    rw [ite_eq_right fun e => pays (.inr e.symm),ite_eq_left rfl]
    exact Nat.le_add_left _ _

/-- An account that runs its own code after a call has at least the value of the call. This is false
for a delegate call, which keeps a value that may have been spent. -/
theorem enter_held (move : step p = .enter t) (plain : t.msg.kind ≠ .delegateCall) :
    t.child.value ≤ t.entry.ledger.balance t.child.owner := by
  have e := entered (entered_step move)
  have route := e.dispatch
  unfold Frame.child at route
  split at route
  next n eq =>
    split at route <;> try contradiction
    rw [←Option.some.inj route]
    have held := transfer_held t.suspended.journal.ledger (src := t.suspended.env.owner) (dst := t.msg.target)
      (v := t.msg.transfer) (by rw [e.owner,e.touch]; exact e.funds)
    have same : t.msg.transfer = n := by unfold Message.transfer; rw [eq]
    rw [same] at held
    change n ≤ (t.suspended.journal.ledger.transfer _ _ t.msg.transfer).balance _
    rw [same]; exact held
  · rw [←Option.some.inj route]; exact Nat.zero_le _
  next eq => exact absurd eq plain

/-- The same for a call from one account to another, which is never a delegate call. -/
theorem enter_apart (move : step p = .enter t) (apart : t.child.owner ≠ p.env.owner) :
    t.child.value ≤ t.entry.ledger.balance t.child.owner := by
  refine enter_held move fun eq => apart ?_
  have route := (entered (entered_step move)).dispatch
  unfold Frame.child at route
  rw [eq] at route
  exact (congrArg Frame.owner (Option.some.inj route)).symm

/-- What a call costs before anybody else runs. A stipend is paid with four times as much. -/
theorem overhead_least (p : Process) (m : Message) :
    stipend m = 0 ∧ 100 ≤ overhead p m ∨ stipend m = 2300 ∧ 9100 ≤ overhead p m := by
  unfold stipend overhead
  dsimp only
  split <;> split <;> omega

/-- Every frame starts sane, whatever its caller does. -/
theorem Fit.enter (h : Fit p) (move : step p = .enter t) : Sane t.entry t.child := by
  have came := entered_step move
  have e := entered came
  have cost := (Calls.gas came).1
  have pays := grown p t.msg
  have cover := fee p t.msg
  have room := frame_memory p t.msg
  have route := e.dispatch
  have low := h.gas
  have enough := e.affordable
  have ether : supply t.entry.ledger.balance < modulus := (supply_enter move).1 ▸ h.ether
  have depth : t.entry.depth = p.journal.depth + 1 := by change t.suspended.journal.depth + 1 = _; rw [e.touch]; rfl
  refine ⟨ether,?_,?_,?_⟩
  · have ⟨_,back,_⟩ := Calls.gas came
    have deep := h.deep
    have least := overhead_least p t.msg
    rw [depth]
    unfold allowance
    omega
  · have funds := Nat.lt_of_le_of_lt (Nat.le_trans e.funds (le_supply _ _)) h.ether
    unfold Message.transfer at funds
    unfold Frame.child at route
    split at route
    next n eq =>
      rw [eq] at funds
      split at route <;> try contradiction
      rw [←Option.some.inj route]; exact funds
    · rw [←Option.some.inj route]; exact Nat.two_pow_pos 256
    · rw [←Option.some.inj route]; exact h.value
  · have size : t.child.data.length = t.msg.inSize := by
      unfold Frame.child at route
      split at route
      · split at route <;> try contradiction
        rw [←Option.some.inj route]; exact slice_length ..
      · rw [←Option.some.inj route]; exact slice_length ..
      · rw [←Option.some.inj route]; exact slice_length ..
    rw [size]
    have all : t.msg.memorySize p.cpu.memory < 2^42 := length_short (by omega)
    have := room.2.1
    split at this <;> omega

/-- Any answer to a call that makes no gas and no ether will do. -/
theorem Fit.answer (h : Fit p) (move : step p = .enter t) (left : a.gasLeft ≤ t.child.gas)
    (made : supply a.pending.ledger.balance ≤ supply t.entry.ledger.balance) : Fit (resume t a) := by
  have came := entered_step move
  have cost := (Calls.gas came).1
  have cover := fee p t.msg
  have low := h.gas
  have ⟨entry,paused⟩ := supply_enter move
  have shape : t.suspended.cpu.memory.length = t.msg.memorySize p.cpu.memory ∧
      t.suspended.env.value = p.env.value := by
    replace came := (begin_entered came).1
    unfold dial at came
    dsimp only at came
    split at came <;> try contradiction
    simp only [invoke] at came
    split at came <;> try contradiction
    split at came <;> try contradiction
    split at came <;> try contradiction
    cases came
    exact ⟨slice_length ..,rfl⟩
  have depth : (resume t a).journal.depth = p.journal.depth := by
    change t.suspended.journal.depth = _; rw [(entered came).touch]; rfl
  refine ⟨?_,?_,?_,shape.2 ▸ h.value⟩
  · change supply (Attempt.finish _ t.suspended.journal).ledger.balance < _
    unfold Attempt.finish
    split
    · exact Nat.lt_of_le_of_lt made (entry ▸ h.ether)
    · exact paused ▸ h.ether
  · have small := cost_mono (settled_memory t
      {a with observed := ⟨t.msg.kind,t.child,a.exit,a.gasLeft⟩ :: a.observed}
      (by rw [shape.1]; exact (frame_memory p t.msg).2.2))
    rw [shape.1] at small
    change t.suspended.env.gas + a.gasLeft + memCost (finishCall t _).cpu.memory.length < _
    omega
  · rw [depth]
    have deep := h.deep
    have least := overhead_least p t.msg
    change t.suspended.env.gas + a.gasLeft ≤ _
    omega

theorem Fit.resume (h : Fit p) (move : step p = .enter t) (ran : run t.entry t.child = some a) :
    Fit (resume t a) := h.answer move (metered ran) (Nat.le_of_eq (supply_run ran))

end Hence.Core.Sound
