import Hence.IR.Auto.Instruction
import Hence.IR.Auto.Relation
import Hence.IR.Auto.StaticFailure
namespace Hence.IR.Auto.Relation
open EVM
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
variable {c : Bytes} {origin : EVM.Frame} {i : Input} {e : Storage.Env} {s t : Storage.State}
  {gas pc cap x y : Nat} {xs : List Nat} {a : Table} {mem : Bytes}

private theorem indexEq (v : Addr y) :
    ((if (240:Nat) < 256 then (1 <<< (240:Nat)) % modulus else 0)+y)%modulus = index y := by
  change (index y)%modulus = _
  rw [Nat.mod_eq_of_lt (by unfold index modulus; unfold Addr at v; omega)]

private theorem slotEq {id : Nat} (u : Addr x) (le : id ≤ capacity) :
    ((if (160:Nat) < 256 then ((((if 95 < 256 then (1 <<< (95:Nat)) % modulus else 0) + id)
         % modulus) <<< (160:Nat)) % modulus else 0) + x) % modulus = slot id x := by
  change (((((2^95+id)%modulus) <<< (160:Nat))%modulus)+x)%modulus = _
  have limit := (range id u u le).2.2.2
  have lt := Nat.lt_trans limit (by decide : 2^256 - 2^160 < 2^256)
  unfold slot at lt ⊢
  unfold capacity at le
  unfold modulus
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : 2^95+id < 2^256),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) lt), Nat.mod_eq_of_lt lt]

def locate (c : Bytes) (pc : Nat) := Region.sees c pc [.lit 1 1, .lit 1 240, .op 27, .op 1, .op 84, .lit 1 1, .lit 1 95, .op 27, .op 1, .lit 1 160, .op 27, .op 1]

theorem locate.run (p : ReachedFrom origin c i e s gas ⟨pc,y::x::xs,mem⟩ t)
    (ops : locate c pc = true) (room : xs.length ≤ 1016) (u : Addr x) (v : Addr y) (valid : Valid cap t.current a) :
    ReachedFrom origin c i e s (gas+2133) ⟨pc+17,slot (t.current (index y)) x::xs,mem⟩ (t.touch (index y)) := by
  simp only [locate,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ops
  rcases ops with ⟨⟨o0,o0v⟩,⟨o2,o2v⟩,o4,o5,o6,⟨o7,o7v⟩,⟨o9,o9v⟩,o11,o12,⟨o13,o13v⟩,o15,o16,_⟩
  have p := p.fixed (Storage.one (Storage.step_next (IR.Checked.pushWide (n := 1) (by decide) o0 o0v)) (by simp; omega))
  have p := p.fixed (Storage.one (Storage.step_next (IR.Checked.pushWide (n := 1) (by decide) o2 o2v)) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op1b o4) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op01 o5) (by simp; omega))
  have p := p.load o6 (by simp; omega)
  have p := p.fixed (Storage.one (Storage.step_next (IR.Checked.pushWide (n := 1) (by decide) o7 o7v)) (by simp; omega))
  have p := p.fixed (Storage.one (Storage.step_next (IR.Checked.pushWide (n := 1) (by decide) o9 o9v)) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op1b o11) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op01 o12) (by simp; omega))
  have p := p.fixed (Storage.one (Storage.step_next (IR.Checked.pushWide (n := 1) (by decide) o13 o13v)) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op1b o15) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op01 o16) (by simp; omega))
  rw [indexEq v, slotEq u (Nat.le_trans (valid.bound y v) (Nat.le_trans valid.size valid.allowed))] at p
  exact p

def lookup (c : Bytes) (pc : Nat) := locate c pc && Region.sees c (pc+17) [.op 84]

theorem lookup.run (p : ReachedFrom origin c i e s gas ⟨pc,y::x::xs,mem⟩ t)
    (ops : lookup c pc = true) (room : xs.length ≤ 1016) (u : Addr x) (v : Addr y) (valid : Valid cap t.current a) :
    ReachedFrom origin c i e s (gas+4233) ⟨pc+18,a x y::xs,mem⟩ ((t.touch (index y)).touch (slot (t.current (index y)) x)) := by
  simp only [lookup,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ops
  have p := locate.run p ops.1 room u v valid
  have p := p.load ops.2.1 (by omega)
  rw [← valid.exact x y u v]
  exact p

variable {hit deny n : Nat}

def Reservation (c : Bytes) (pc cap hit deny : Nat) :=
  Region.sees c pc [.lit 1 1, .lit 1 240, .op 27, .op 1, .op 128, .op 84, .op 128, .op 132, .op 21, .op 23, .lit 2 hit, .op 87, .op 80, .lit 1 1, .lit 1 1, .lit 1 255, .op 27, .op 3, .op 128, .op 84, .op 128, .lit 12 cap, .op 20, .lit 2 deny, .op 87, .lit 1 1, .op 1, .op 128, .op 145, .op 85, .op 128, .op 130, .op 85, .op 91, .op 144, .op 80, .lit 1 1, .lit 1 95, .op 27, .op 1, .lit 1 160, .op 27, .op 1, .op 85] &&
  decide (hit = pc+55) && decide (hit ∈ jumpdests c) && decide (deny ∈ jumpdests c) &&
  Region.sees c deny [.op 91,.op 95,.op 95,.op 160] && Region.reject c (deny+4)

/-- Every path produces either a static exception, an exhausted allocation with rollback,
    or a continuation at the exact next PC after a successful write. -/
def WritesAt (c : Bytes) (i : Input) (e : Storage.Env) (s t : Storage.State)
    (cap gas next x y n : Nat) (xs : List Nat) :=
  (e.static = true ∧ ∀ gas, Storage.run c i e gas s = (.exception,s)) ∨
  e.static = false ∧
  ((store cap t.current x y n = none ∧ Finished c i e s gas true [] s) ∨
   ∃ b, store cap t.current x y n = some b.current ∧ b.logs = t.logs ∧
     Reached c i e s gas ⟨next,xs,[]⟩ b)

theorem Reservation.run (p : Reached c i e s gas ⟨pc,y::x::n::xs,[]⟩ t)
    (ops : Reservation c pc cap hit deny = true) (room : xs.length ≤ 1016)
    (u : Addr x) (v : Addr y) (valid : Valid cap t.current a) :
    WritesAt c i e s t cap (gas+70627) (pc+69) x y n xs := by
  simp only [Reservation,Bool.and_eq_true,decide_eq_true_eq] at ops
  obtain ⟨⟨⟨⟨⟨ops,rfl⟩,joined⟩,exit⟩,probe⟩,reject⟩ := ops
  simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ops probe
  rcases probe with ⟨a0,a1,a2,a3,_⟩
  rcases ops with ⟨⟨o0,o0v⟩,⟨o2,o2v⟩,o4,o5,o6,o7,o8,o9,o10,o11,⟨o12,o12v⟩,o15,o16,⟨o17,o17v⟩,⟨o19,o19v⟩,⟨o21,o21v⟩,o23,o24,o25,o26,o27,⟨o28,o28v⟩,o41,⟨o42,o42v⟩,o45,⟨o46,o46v⟩,o48,o49,o50,o51,o52,o53,o54,o55,o56,o57,⟨o58,o58v⟩,⟨o60,o60v⟩,o62,o63,⟨o64,o64v⟩,o66,o67,o68,_⟩
  have countEq : (((if (255:Nat) < 256 then (1 <<< (255:Nat)) % modulus else 0)+modulus-1)%modulus) = top := by decide
  have prior := Nat.le_trans (valid.bound y v) (Nat.le_trans valid.size valid.allowed)
  have p := p.fixed (Storage.one (Storage.step_next (IR.Checked.pushWide (n := 1) (by decide) o0 o0v)) (by simp; omega))
  have p := p.fixed (Storage.one (Storage.step_next (IR.Checked.pushWide (n := 1) (by decide) o2 o2v)) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op1b o4) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op01 o5) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op80 o6) (by simp; omega))
  rw [indexEq v] at p
  have p := p.load o7 (by simp; omega)
  have p := p.fixed (Storage.one (Region.op80 o8) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op84 o9) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op15 o10) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op17 o11) (by simp; omega))
  have p := p.fixed (Storage.one (Storage.step_next (IR.Checked.pushWide (n := 2) (by decide) o12 o12v)) (by simp; omega))

  rcases branch p o15 joined (by simp; omega) with ⟨first,p⟩ | ⟨first,p⟩
  case inl =>
    have missing : t.current (index y) = 0 := (Nat.or_eq_zero_iff.mp first).2
    have live : n ≠ 0 := by simpa [flag] using (Nat.or_eq_zero_iff.mp first).1
    have p := p.fixed (Storage.one (Region.op50 o16) (by simp; omega))
    have p := p.fixed (Storage.one (Storage.step_next (IR.Checked.pushWide (n := 1) (by decide) o17 o17v)) (by simp; omega))
    have p := p.fixed (Storage.one (Storage.step_next (IR.Checked.pushWide (n := 1) (by decide) o19 o19v)) (by simp; omega))
    have p := p.fixed (Storage.one (Storage.step_next (IR.Checked.pushWide (n := 1) (by decide) o21 o21v)) (by simp; omega))
    have p := p.fixed (Storage.one (Region.op1b o23) (by simp; omega))
    have p := p.fixed (Storage.one (Region.op03 o24) (by simp; omega))
    have p := p.fixed (Storage.one (Region.op80 o25) (by simp; omega))
    rw [countEq] at p
    have p := p.load o26 (by simp; omega)
    have p := p.fixed (Storage.one (Region.op80 o27) (by simp; omega))
    have p := p.fixed (Storage.one (Storage.step_next (IR.Checked.pushWide (n := 12) (by decide) o28 o28v)) (by simp; omega))
    have p := p.fixed (Storage.one (Region.op14 o41) (by simp; omega))
    have p := p.fixed (Storage.one (Storage.step_next (IR.Checked.pushWide (n := 2) (by decide) o42 o42v)) (by simp; omega))

    rcases branch p o45 exit (by simp; omega) with ⟨full,p⟩ | ⟨full,p⟩
    case inr =>
      have filled : cap = t.current top := by simpa [flag,Storage.State.touch] using full
      have p := p.fixed (Storage.one (Region.op5b a0) (by simp; omega))
      have p := p.fixed (Storage.one (Region.op5f a1) (by simp; omega))
      have p := p.fixed (Storage.one (Region.op5f a2) (by simp; omega))
      by_cases ro : e.static = true
      · exact .inl ⟨ro, staticLog p a3 ro⟩
      have writable : e.static = false := by simpa using ro
      refine .inr ⟨writable,.inl ⟨by simp [store,missing,live,filled],?_⟩⟩
      have fail := logFailure p a3 writable reject (by simp; omega)
      obtain ⟨cost,need,small,le,run⟩ := fail
      exact ⟨cost,need,small,by omega,run⟩
    have space : cap ≠ t.current top := by simpa [flag,Storage.State.touch] using full
    have size := valid.size
    have allowed := valid.allowed
    have le : t.current top + 1 ≤ capacity := by omega
    have plus : (1 + t.current top) % modulus = t.current top + 1 := by
      rw [Nat.add_comm, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le (by decide))]
    have p := p.fixed (Storage.one (Storage.step_next (IR.Checked.pushWide (n := 1) (by decide) o46 o46v)) (by simp; omega))
    have p := p.fixed (Storage.one (Region.op01 o48) (by simp; omega))
    simp only [Storage.State.touch] at p
    rw [plus] at p
    have p := p.fixed (Storage.one (Region.op80 o49) (by simp; omega))
    have p := p.fixed (Storage.one (Region.op91 o50) (by simp; omega))
    by_cases ro : e.static = true
    · exact .inl ⟨ro,p.staticWrite o51 ro⟩
    have writable : e.static = false := by simpa using ro
    have p := p.store o51 writable (by first | omega | simp; omega)
    have p := p.fixed (Storage.one (Region.op80 o52) (by simp; omega))
    have p := p.fixed (Storage.one (Region.op82 o53) (by simp; omega))
    by_cases ro : e.static = true
    · exact .inl ⟨ro,p.staticWrite o54 ro⟩
    have writable : e.static = false := by simpa using ro
    have p := p.store o54 writable (by first | omega | simp; omega)
    have p := p.fixed (Storage.one (Region.op5b o55) (by simp; omega))
    have p := p.fixed (Storage.one (Region.op90 o56) (by simp; omega))
    have p := p.fixed (Storage.one (Region.op50 o57) (by simp; omega))
    have p := p.fixed (Storage.one (Storage.step_next (IR.Checked.pushWide (n := 1) (by decide) o58 o58v)) (by simp; omega))
    have p := p.fixed (Storage.one (Storage.step_next (IR.Checked.pushWide (n := 1) (by decide) o60 o60v)) (by simp; omega))
    have p := p.fixed (Storage.one (Region.op1b o62) (by simp; omega))
    have p := p.fixed (Storage.one (Region.op01 o63) (by simp; omega))
    have p := p.fixed (Storage.one (Storage.step_next (IR.Checked.pushWide (n := 1) (by decide) o64 o64v)) (by simp; omega))
    have p := p.fixed (Storage.one (Region.op1b o66) (by simp; omega))
    have p := p.fixed (Storage.one (Region.op01 o67) (by simp; omega))
    by_cases ro : e.static = true
    · exact .inl ⟨ro,p.staticWrite o68 ro⟩
    have writable : e.static = false := by simpa using ro
    have p := p.store o68 writable (by first | omega | simp; omega)
    rw [slotEq u le] at p
    refine .inr ⟨writable,.inr ⟨_,?_,?_,p⟩⟩
    · simp [store,missing,live,Ne.symm space,write,extend,put,Storage.State.touch,Storage.State.store]; rfl
    rfl
  have keep : ¬(t.current (index y) = 0 ∧ n ≠ 0) := by
    simpa [Nat.or_eq_zero_iff,flag, and_comm] using first
  have p := p.fixed (Storage.one (Region.op5b o55) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op90 o56) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op50 o57) (by simp; omega))
  have p := p.fixed (Storage.one (Storage.step_next (IR.Checked.pushWide (n := 1) (by decide) o58 o58v)) (by simp; omega))
  have p := p.fixed (Storage.one (Storage.step_next (IR.Checked.pushWide (n := 1) (by decide) o60 o60v)) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op1b o62) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op01 o63) (by simp; omega))
  have p := p.fixed (Storage.one (Storage.step_next (IR.Checked.pushWide (n := 1) (by decide) o64 o64v)) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op1b o66) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op01 o67) (by simp; omega))
  by_cases ro : e.static = true
  · exact .inl ⟨ro,p.staticWrite o68 ro⟩
  have writable : e.static = false := by simpa using ro
  have p := p.store o68 writable (by first | omega | simp; omega)
  rw [slotEq u prior] at p
  refine .inr ⟨writable,.inr ⟨_,?_,?_,p.relax (by omega)⟩⟩
  · simp [store,keep]; rfl
  · rfl

variable {value next : Nat}

/-- Preserve the resolved slot under the operands, so a debit never needs a second lookup. -/
def readForUpdate (c : Bytes) (pc : Nat) := locate c pc && Region.sees c (pc+17) [.op 144, .op 129, .op 84]

theorem readForUpdate.run (p : Reached c i e s gas ⟨pc,y::x::n::xs,[]⟩ t)
    (ops : readForUpdate c pc = true) (room : xs.length ≤ 1015)
    (u : Addr x) (v : Addr y) (valid : Valid cap t.current a) :
    Reached c i e s (gas+4239) ⟨pc+20,a x y::n::slot (t.current (index y)) x::xs,[]⟩
      ((t.touch (index y)).touch (slot (t.current (index y)) x)) := by
  simp only [readForUpdate,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ops
  rcases ops with ⟨first,o0,o1,o2,_⟩
  have p := locate.run p first (by simp; omega) u v valid
  have p := p.fixed (Storage.one (Region.op90 o0) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op81 o1) (by simp; omega))
  have p := p.load o2 (by simp; omega)
  rw [← valid.exact x y u v]
  exact p

/-- The branch is emitted only when the DSL guards this exact pair against the maximum. -/
def skipMaximum (c : Bytes) (pc next : Nat) :=
  Region.sees c pc [.op 128, .op 25, .op 21, .lit 2 next, .op 87] && decide (next ∈ jumpdests c)

theorem skipMaximum.run (p : Reached c i e s gas ⟨pc,value::xs,[]⟩ t)
    (ops : skipMaximum c pc next = true) (room : xs.length ≤ 1016) (fits : value < modulus) :
    (value = modulus - 1 ∧ Reached c i e s (gas+22) ⟨next,value::xs,[]⟩ t) ∨
    (value ≠ modulus - 1 ∧ Reached c i e s (gas+22) ⟨pc+7,value::xs,[]⟩ t) := by
  simp only [skipMaximum,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ops
  rcases ops with ⟨⟨o0,o1,o2,⟨o3,o3v⟩,o6,_⟩,dest⟩
  have p := p.fixed (Storage.one (Region.op80 o0) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op19 o1) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op15 o2) (by simp; omega))
  have p := p.fixed (Storage.one (Storage.step_next (IR.Checked.pushWide (n := 2) (by decide) o3 o3v)) (by simp; omega))
  rcases branch p o6 dest (by simp; omega) with ⟨test,p⟩ | ⟨test,p⟩
  · exact .inr ⟨by simp [flag] at test; unfold modulus at fits ⊢; omega,p⟩
  · exact .inl ⟨by simp [flag] at test; unfold modulus at fits ⊢; omega,p⟩

/-- A debit never allocates, including a zero debit on a missing column in a full registry. -/
def charge (c : Bytes) (pc deny : Nat) (keep : Bool := false) :=
  Region.sees c pc [.op 129, .op 129, .op 16, .lit 2 deny, .op 87] && decide (deny ∈ jumpdests c) &&
  Region.sees c deny [.op 91,.op 95,.op 95,.op 160] && Region.reject c (deny+4) &&
  if keep then Region.sees c (pc+7) [.op 129,.op 129,.op 3,.op 131,.op 85]
  else Region.sees c (pc+7) [.op 3,.op 144,.op 85]

theorem charge.general {retain : Bool} (p : Reached c i e s gas ⟨pc,a x y::n::slot (t.current (index y)) x::xs,[]⟩
      ((t.touch (index y)).touch (slot (t.current (index y)) x)))
    (ops : charge c pc deny retain = true) (room : xs.length ≤ 1015)
    (u : Addr x) (v : Addr y) (valid : Valid cap t.current a) :
    (e.static = true ∧ ∀ gas, Storage.run c i e gas s = (.exception,s)) ∨
    e.static = false ∧
    ((a x y < n ∧ Finished c i e s (gas+(if retain then 22134 else 22128)) true [] s) ∨
     (n ≤ a x y ∧ ∃ b, store cap t.current x y (a x y - n) = some b.current ∧ b.logs = t.logs ∧
        Reached c i e s (gas+(if retain then 22134 else 22128)) ⟨pc+(if retain then 12 else 10),
         if retain then a x y::n::slot (t.current (index y)) x::xs else xs,[]⟩ b)) := by
  simp only [charge,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ops
  rcases ops with ⟨⟨⟨⟨⟨o0,o1,o2,⟨o3,o3v⟩,o6,_⟩,exit⟩,probe⟩,reject⟩,tail⟩
  obtain ⟨a0,a1,a2,a3,_⟩ := probe
  have p := p.fixed (Storage.one (Region.op81 o0) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op81 o1) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op10 o2) (by simp; omega))
  have p := p.fixed (Storage.one (Storage.step_next (IR.Checked.pushWide (n := 2) (by decide) o3 o3v)) (by simp; omega))
  rcases branch p o6 exit (by simp; omega) with ⟨test,p⟩ | ⟨test,p⟩
  case inr =>
    have short : a x y < n := by simpa [flag] using test
    have p := p.fixed (Storage.one (Region.op5b a0) (by simp; omega))
    have p := p.fixed (Storage.one (Region.op5f a1) (by simp; omega))
    have p := p.fixed (Storage.one (Region.op5f a2) (by simp; omega))
    by_cases ro : e.static = true
    · exact .inl ⟨ro, staticLog p a3 ro⟩
    have writable : e.static = false := by simpa using ro
    refine .inr ⟨writable,.inl ⟨short,?_⟩⟩
    have fail := logFailure p a3 writable reject (by simp; omega)
    obtain ⟨cost,need,small,le,run⟩ := fail
    exact ⟨cost,need,small,by split <;> omega,run⟩
  have funded : n ≤ a x y := by simpa [flag] using test
  have fits := valid.width x y u v
  have keep : ¬(t.current (index y) = 0 ∧ a x y - n ≠ 0) := by
    rintro ⟨miss,h⟩
    rw [← valid.exact x y u v,read,miss,valid.clear 0 x (Nat.zero_le _) u (.inl rfl)] at h
    simp at h
  cases retain
  · simp only [Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at tail ⊢
    obtain ⟨o7,o8,o9,_⟩ := tail
    have p := p.fixed (Storage.one (Region.op03 o7) (by simp; omega))
    have p := p.fixed (Storage.one (Region.op90 o8) (by simp; omega))
    by_cases ro : e.static = true
    · exact .inl ⟨ro,p.staticWrite o9 ro⟩
    have writable : e.static = false := by simpa using ro
    have p := p.store o9 writable (by first | omega | simp; omega)
    rw [subWord funded fits] at p
    refine .inr ⟨writable,.inr ⟨funded,_,?_,?_,p⟩⟩
    · simp [store,keep]; rfl
    · rfl
  simp only [↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at tail ⊢
  obtain ⟨d0,d1,o7,o8,o9,_⟩ := tail
  have p := p.fixed (Storage.one (Region.op81 d0) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op81 d1) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op03 o7) (by simp; omega))
  have p := p.fixed (Storage.one (Region.op83 o8) (by simp; omega))
  by_cases ro : e.static = true
  · exact .inl ⟨ro,p.staticWrite o9 ro⟩
  have writable : e.static = false := by simpa using ro
  have p := p.store o9 writable (by first | omega | simp; omega)
  rw [subWord funded fits] at p
  refine .inr ⟨writable,.inr ⟨funded,_,?_,?_,p⟩⟩
  · simp [store,keep]; rfl
  · rfl

theorem charge.run (p : Reached c i e s gas ⟨pc,a x y::n::slot (t.current (index y)) x::xs,[]⟩
      ((t.touch (index y)).touch (slot (t.current (index y)) x)))
    (ops : charge c pc deny = true) (room : xs.length ≤ 1015)
    (u : Addr x) (v : Addr y) (valid : Valid cap t.current a) :
    (e.static = true ∧ ∀ gas, Storage.run c i e gas s = (.exception,s)) ∨
    e.static = false ∧
    ((a x y < n ∧ Finished c i e s (gas+22128) true [] s) ∨
     (n ≤ a x y ∧ ∃ b, store cap t.current x y (a x y - n) = some b.current ∧ b.logs = t.logs ∧
        Reached c i e s (gas+22128) ⟨pc+10,xs,[]⟩ b)) :=
  charge.general (retain := false) (deny := deny) p ops room u v valid
end Hence.IR.Auto.Relation
