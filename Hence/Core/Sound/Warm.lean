import Hence.Core.Sound.Open

/-! Facts about single instructions that the open world needs.

Whatever a transaction accessed stays warm, codes stay short, and what a frame
returns fits a machine word. -/
namespace Hence.Core.Open
open EVM (Bytes Hash modulus memCost)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

variable {p q : Process} {t : Call} {j k l : State} {a b : Outcome}

theorem Warmer.refl (j : State) : Warmer j j := ⟨fun _ h => h,fun _ _ h => h⟩

theorem Warmer.trans (a : Warmer j k) (b : Warmer k l) : Warmer j l :=
  ⟨fun x h => b.accounts x (a.accounts x h),fun x y h => b.slots x y (a.slots x y h)⟩

/-- Only the access lists matter. -/
theorem Warmer.of_eq (accounts : k.warm = j.warm) (slots : k.warmSlot = j.warmSlot) : Warmer j k :=
  ⟨fun _ h => by rw [accounts]; exact h,fun _ _ h => by rw [slots]; exact h⟩

theorem Warmer.touch (j : State) (a : Address) : Warmer j (j.touch a) :=
  ⟨fun x h => by change (x == a || j.warm x) = true; rw [h,Bool.or_true],fun _ _ h => h⟩

/-! ### Warm accounts and slots -/

private def Warms (p : Process) : Action → Prop
  | .next q => Warmer p.journal q.journal
  | _ => True

private theorem advance_warms {cost guard : Nat} {cpu : EVM.Frame} (warm : Warmer p.journal k) :
    Warms p (advance p cost guard cpu k) := by
  unfold advance
  split
  · trivial
  · exact warm

private theorem copy_warms (bs dst off size rest) {mem : Bool} : Warms p (copy p bs dst off size rest mem) := by
  unfold copy
  dsimp only
  split
  · trivial
  · exact advance_warms (.refl _)

private theorem refused_warms (h : beginCall p = .refused q) : Warmer p.journal q.journal := by
  replace h := begin_refused h
  unfold dial at h
  dsimp only at h
  split at h <;> try contradiction
  simp only [invoke] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact .touch _ _

private theorem answered_warms {t : Call} {a : Outcome} (h : beginCall p = .answered t a) :
    Warmer p.journal (finishCall t a).journal := by
  have it := answered h
  rw [it.journal]
  exact .touch _ _

private theorem extra_warms : Warms p (extra p) := by
  unfold extra
  dsimp only
  split <;> first
    | exact advance_warms (.refl _)
    | exact advance_warms (.touch _ _)
    | exact copy_warms ..
    | trivial
    | skip
  all_goals split <;> first
    | exact copy_warms ..
    | trivial
    | exact refused_warms (by assumption)
    | exact answered_warms (by assumption)
    | exact advance_warms (.refl _)
    | exact advance_warms (.of_eq rfl rfl)

/-- The storage interpreter never cools a slot. -/
private theorem storage_warms [H : Hash] {c : Bytes} {i : EVM.Input} {e : EVM.Storage.Env}
    {f g : EVM.Frame} {s u : EVM.Storage.State} {cost guard : Nat}
    (h : EVM.Storage.step c i e f s = .next cost guard g u) (x : Nat) (w : s.warm x = true) : u.warm x = true := by
  have touch (n : Nat) : (s.touch n).warm x = true := by
    change (if x = n then true else s.warm x) = true
    split
    · rfl
    · exact w
  unfold EVM.Storage.step at h
  split at h <;> try contradiction
  · cases h; exact w
  · unfold EVM.Storage.extra at h
    dsimp only at h
    split at h
    · cases h; exact w
    · cases h; exact touch _
    · split at h
      · contradiction
      · cases h; exact touch _
    · cases h; exact w
    all_goals try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h; exact w

variable [H : Hash]

private theorem step_warms : Warms p (step p) := by
  unfold step
  split
  next cost guard b s eq =>
    refine advance_warms ⟨fun _ h => h,fun a x h => ?_⟩
    change (if a = p.env.owner then s.warm else p.journal.warmSlot a) x = true
    split
    next e => subst e; exact storage_warms eq x h
    · exact h
  · split <;> trivial
  · trivial
  · exact extra_warms

theorem next_warm (h : step p = .next q) : Warmer p.journal q.journal := by
  have := step_warms (p := p)
  rwa [h] at this

/-- A whole local constructor. -/
private theorem local_warms {c : Bytes} {i : EVM.Input} {e : EVM.Storage.Env} {entry : EVM.Storage.State}
    (x : Nat) {fuel gas : Nat} {f : EVM.Frame} {s : EVM.Storage.State} (first : entry.warm x = true)
    (now : s.warm x = true) : (EVM.Storage.drive c i e entry fuel gas f s).2.warm x = true := by
  induction fuel generalizing gas f s with
  | zero => exact first
  | succ n ih =>
    rw [EVM.Storage.drive]
    split
    next eq =>
      split
      · exact first
      · exact ih (storage_warms eq x now)
    · split
      · exact first
      · dsimp only; split
        · exact first
        · exact now
    · exact first
    · exact first

theorem run_warms {c : Bytes} {i : EVM.Input} {e : EVM.Storage.Env} {gas : Nat} {s u : EVM.Storage.State}
    {r : EVM.Result} (h : EVM.Storage.run c i e gas s = (r,u)) (x : Nat) (w : s.warm x = true) : u.warm x = true := by
  have := local_warms (c := c) (i := i) (e := e) (fuel := gas+1) (gas := gas) (f := {}) x w w
  rwa [show EVM.Storage.drive c i e s (gas+1) gas {} s = _ from h] at this

omit H in
private theorem attempt_warms (j : State) (owner addr : Address) : Warmer j (LocalCreate.attempt j owner addr) :=
  ⟨(Warmer.touch j addr).accounts,fun _ _ h => h⟩

theorem top_warm (h : LocalCreate.step p = .next q) : Warmer p.journal q.journal := by
  by_cases c : Creates p
  · obtain ⟨value,off,size,rest,_,h⟩ := create_step c h
    unfold LocalCreate.create at h
    dsimp only at h
    split at h
    · contradiction
    split at h
    · cases h; exact .refl _
    split at h
    · cases h; exact attempt_warms ..
    have base := attempt_warms p.journal p.env.owner
      (EVM.Create.address p.env.owner (p.journal.ledger.nonce p.env.owner))
    unfold LocalCreate.finish at h
    split at h
    next eq =>
      dsimp only at h
      split at h
      · cases h
        refine base.trans ⟨fun _ h => h,fun a x h => ?_⟩
        unfold LocalCreate.install
        dsimp only
        split
        next e =>
          subst e
          exact run_warms eq x h
        · exact h
      · cases h; exact base
    · cases h; exact base
    · cases h; exact base
    · contradiction
  · rw [step_plain c] at h
    have := step_warms (p := p)
    rwa [h] at this

omit H in
theorem enter_warm [Hash] (h : step p = .enter t) : Warmer p.journal t.entry ∧ Warmer p.journal t.suspended.journal := by
  have e := entered (entered_step h)
  have paused : Warmer p.journal t.suspended.journal := by rw [e.touch]; exact .touch _ _
  exact ⟨⟨paused.accounts,paused.slots⟩,paused⟩

omit H in
theorem resume_warm [Hash] (h : step p = .enter t) (warm : Warmer t.entry b.pending) :
    Warmer p.journal (resume t b).journal := by
  have ⟨inside,paused⟩ := enter_warm h
  change Warmer _ {(if b.exit.success then b.pending else t.suspended.journal) with
    depth := t.suspended.journal.depth}
  split
  · exact ⟨(inside.trans warm).accounts,(inside.trans warm).slots⟩
  · exact ⟨paused.accounts,paused.slots⟩

/-! ### Lengths of codes -/

omit H in
theorem valid_short {c : Bytes} (h : EVM.Deployment.validCode c = true) : c.length < modulus := by
  unfold EVM.Deployment.validCode at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have : modulus = 2^256 := rfl
  omega

theorem top_sized (h : LocalCreate.step p = .next q) (sized : Sized p.journal) : Sized q.journal := by
  by_cases c : Creates p
  · obtain ⟨value,off,size,rest,_,h⟩ := create_step c h
    unfold LocalCreate.create at h
    dsimp only at h
    split at h
    · contradiction
    split at h
    · cases h; exact sized
    split at h
    · cases h; exact sized
    unfold LocalCreate.finish at h
    split at h
    · dsimp only at h
      split at h
      next ok =>
        cases h
        intro a
        change (if a = _ then _ else (Ledger.transfer _ _ _ _).code a).length < _
        split
        · exact valid_short ok.1
        · unfold Ledger.transfer; split <;> exact sized a
      · cases h; exact sized
    · cases h; exact sized
    · cases h; exact sized
    · contradiction
  · have known := h
    rw [step_plain c] at h
    have : q.journal.ledger.code = p.journal.ledger.code := next_code h
    intro a; rw [this]; exact sized a

omit H in
theorem enter_sized [Hash] (h : step p = .enter t) (sized : Sized p.journal) : Sized t.entry := by
  intro a; rw [child_code h]; exact sized a

omit H in
theorem resume_sized [Hash] (h : step p = .enter t) (sized : Sized p.journal) (after : Sized b.pending) :
    Sized (resume t b).journal := by
  have e := entered (entered_step h)
  intro a
  change ((if b.exit.success then b.pending else t.suspended.journal).ledger.code a).length < _
  split
  · exact after a
  · rw [e.touch]; exact sized a

/-! ### The end of a frame -/

private def Ends (p : Process) : Action → Prop
  | .halt e left => left ≤ p.env.gas ∧ (data e).length < 2^64
  | _ => True

omit H in
private theorem ends_fail : Ends p (.halt .exception 0) := ⟨Nat.zero_le _,Nat.two_pow_pos 64⟩

omit H in
private theorem advance_ends {cost guard : Nat} {cpu : EVM.Frame} : Ends p (advance p cost guard cpu k) := by
  unfold advance
  split
  · exact ends_fail
  · trivial

omit H in
private theorem copy_ends (bs dst off size rest) {mem : Bool} : Ends p (copy p bs dst off size rest mem) := by
  unfold copy
  dsimp only
  split
  · exact ends_fail
  · exact advance_ends

omit H in
private theorem extra_ends : Ends p (extra p) := by
  unfold extra
  dsimp only
  split <;> first
    | exact advance_ends
    | exact copy_ends ..
    | exact ends_fail
    | trivial
    | skip
  all_goals split <;> first
    | exact copy_ends ..
    | exact ends_fail
    | trivial
    | exact advance_ends

omit H in
private theorem cost_mono {a b : Nat} (h : a ≤ b) : memCost a ≤ memCost b := by
  have w : EVM.words a ≤ EVM.words b := by unfold EVM.words; omega
  have := Nat.div_le_div_right (c := 512) (Nat.pow_le_pow_left w 2)
  unfold memCost
  omega

omit H in
private theorem slice_paid (m : Bytes) (off n : Nat) :
    memCost (EVM.slice m off n).length ≤ memCost m.length + EVM.expand m off n := by
  rw [slice_length]
  refine Nat.le_trans ?_ (grow_extend m off n)
  apply cost_mono
  unfold EVM.Storage.extend
  split
  · omega
  · rw [List.length_append,List.length_replicate]; omega

omit H in
/-- What a frame returns was paid for as memory. -/
private theorem pure_ends {c : Bytes} {i : EVM.Input} {f : EVM.Frame} {cost : Nat} {rev : Bool} {d : Bytes}
    (h : EVM.step c i f = .halt cost rev d) : memCost d.length ≤ memCost f.memory.length + cost := by
  unfold EVM.step at h
  dsimp only at h
  split at h
  all_goals first
    | contradiction
    | (cases h; exact slice_paid _ _ _)
    | (cases h; exact Nat.zero_le _)
    | (repeat' split at h) <;> contradiction

private theorem storage_ends {c : Bytes} {i : EVM.Input} {e : EVM.Storage.Env} {s : EVM.Storage.State}
    {f : EVM.Frame} {cost : Nat} {rev : Bool} {d : Bytes}
    (h : EVM.Storage.step c i e f s = .halt cost rev d) : EVM.step c i f = .halt cost rev d := by
  unfold EVM.Storage.step at h
  split at h
  · contradiction
  · cases h; assumption
  · contradiction
  · unfold EVM.Storage.extra at h
    dsimp only at h
    split at h
    all_goals try contradiction
    · split at h <;> contradiction
    · split at h
      · split at h
        · split at h <;> contradiction
        · contradiction
      · contradiction

private theorem step_ends (fit : Fit p) : Ends p (step p) := by
  unfold step
  split
  · exact advance_ends
  next cost rev d eq =>
    have paid := pure_ends (storage_ends eq)
    split
    · exact ends_fail
    next enough =>
      refine ⟨Nat.sub_le _ _,?_⟩
      have := fit.gas
      have short : d.length < 2^64 := length_lt (by omega)
      cases rev <;> exact short
  · exact ends_fail
  · exact extra_ends

/-- What a frame returns is short, and it cannot gain gas. -/
theorem top_ends (fit : Fit p) {e : Exit} {left : Nat} (h : LocalCreate.step p = .halt e left) :
    left ≤ p.env.gas ∧ (data e).length < 2^64 := by
  by_cases c : Creates p
  · have fail : e = .exception ∧ left = 0 := by
      unfold Creates at c
      rw [LocalCreate.step,ite_eq_left c] at h
      split at h
      · unfold LocalCreate.create at h
        dsimp only at h
        split at h
        · cases h; exact ⟨rfl,rfl⟩
        split at h
        · contradiction
        split at h
        · contradiction
        unfold LocalCreate.finish at h
        split at h
        · split at h <;> contradiction
        all_goals contradiction
      · cases h; exact ⟨rfl,rfl⟩
    rw [fail.1,fail.2]
    exact ⟨Nat.zero_le _,Nat.two_pow_pos 64⟩
  · rw [step_plain c] at h
    have := step_ends fit
    rwa [h] at this

/-- A constructor hands back at most what it got. -/
private theorem local_metered {c : Bytes} {i : EVM.Input} {e : EVM.Storage.Env} {entry s : EVM.Storage.State}
    {fuel gas : Nat} {f : EVM.Frame} : remaining (EVM.Storage.drive c i e entry fuel gas f s) ≤ gas := by
  induction fuel generalizing gas f s with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [EVM.Storage.drive]
    split
    · split
      · exact Nat.zero_le _
      · exact Nat.le_trans ih (Nat.sub_le _ _)
    · split
      · exact Nat.zero_le _
      · exact Nat.sub_le _ _
    · exact Nat.zero_le _
    · exact Nat.zero_le _

theorem run_metered {c : Bytes} {i : EVM.Input} {e : EVM.Storage.Env} {gas : Nat} {s : EVM.Storage.State} :
    remaining (EVM.Storage.run c i e gas s) ≤ gas := local_metered

private theorem local_short {c : Bytes} {i : EVM.Input} {e : EVM.Storage.Env} {entry s u : EVM.Storage.State}
    {fuel gas left : Nat} {f : EVM.Frame} {r : Bool} {d : Bytes} (paid : gas + memCost f.memory.length < 2^64)
    (h : EVM.Storage.drive c i e entry fuel gas f s = (.done r d left,u)) : d.length < 2^64 := by
  induction fuel generalizing gas f s with
  | zero => cases h
  | succ n ih =>
    rw [EVM.Storage.drive] at h
    split at h
    next eq =>
      split at h
      · cases h
      · have := storage_paid eq
        exact ih (by omega) h
    next eq =>
      split at h
      · cases h
      · cases h
        have := pure_ends (storage_ends eq)
        exact length_lt (by omega)
    · cases h
    · cases h

/-- What a constructor returns is short. -/
theorem run_short {c : Bytes} {i : EVM.Input} {e : EVM.Storage.Env} {gas left : Nat} {s u : EVM.Storage.State}
    {r : Bool} {d : Bytes} (small : gas < 2^64) (h : EVM.Storage.run c i e gas s = (.done r d left,u)) :
    d.length < 2^64 :=
  local_short (by change gas + memCost 0 < 2^64; exact small) h

/-- Every instruction costs gas. -/
theorem top_less (h : LocalCreate.step p = .next q) : q.env.gas < p.env.gas := by
  by_cases c : Creates p
  · obtain ⟨value,off,size,rest,_,h⟩ := create_step c h
    unfold LocalCreate.create at h
    dsimp only at h
    have dear : 32000 ≤ LocalCreate.cost p.cpu.memory off size := by unfold LocalCreate.cost; omega
    split at h
    · contradiction
    split at h
    · cases h
      change p.env.gas - _ - _ + _ < _
      omega
    split at h
    · cases h
      change p.env.gas - _ - _ + _ < _
      omega
    have less := (finish_next h).1
    refine Nat.lt_of_le_of_lt (Nat.le_trans less (Nat.add_le_add_left run_metered _)) ?_
    change p.env.gas - _ - _ + _ < _
    omega
  · rw [step_plain c] at h
    exact next_lt h

theorem top_gas (h : LocalCreate.step p = .next q) : q.env.gas ≤ p.env.gas := Nat.le_of_lt (top_less h)

/-- Our own frames never run foreign code for another account. -/
theorem enter_code (h : step p = .enter t) : t.child.owner = p.env.owner ∨ t.child.codeAt = t.child.owner := by
  have route := (entered (entered_step h)).dispatch
  unfold Frame.child at route
  split at route
  · split at route <;> try contradiction
    rw [←Option.some.inj route]; exact .inr rfl
  · rw [←Option.some.inj route]; exact .inr rfl
  · rw [←Option.some.inj route]; exact .inl rfl

/-- The gas of a call is taken from its caller. -/
theorem enter_gas (h : step p = .enter t) {b : Outcome} (less : b.gasLeft ≤ t.child.gas) :
    t.child.gas < p.env.gas ∧ (resume t b).env.gas + (t.child.gas - b.gasLeft) + 100 ≤ p.env.gas := by
  have cost := (Calls.gas (entered_step h)).1
  have cover := overhead_covers p t.msg
  change _ ∧ t.suspended.env.gas + b.gasLeft + _ + 100 ≤ _
  omega

end Hence.Core.Open
