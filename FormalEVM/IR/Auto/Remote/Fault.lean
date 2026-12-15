import FormalEVM.IR.Auto.Remote.Link

/-! Shortfall witnesses for a real budget, including the exact call at
which funding ran out. They are indexed by the whole payment function.
The equation at just the failing budget would allow an invented price. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM World World.Execution DSL.Fixed
set_option maxHeartbeats 1000000

variable {σ : Type} {j : State} {f : World.Frame} {held : Bool} {Q : Postcondition σ}
  {p : Process} {ret : StaticRead.Resume} {xs : List Nat} {req : Request}
  {prog : DSL.Fixed.Flow (Result σ)} {target : Address}
  {obs : List Observation} {pay : Payment} {gas : Nat} {a o : Outcome}

/-- The three continuations of the fixed strict-word guard. -/
def guardFee (ret : StaticRead.Resume) (ex : Exit) : Nat :=
  if ex.success then if (Calls.data ex).length = 32 then ret.cost else ret.malformed else ret.failed

def resumed (p : Process) (target : Address) (req : Request)
    (ret : StaticRead.Resume) (xs : List Nat) (a : Outcome) :=
  ret.back (StaticRead.finish p target (calldata req) (ret.rest xs) a)
    (EVM.read 32 (Calls.data a.exit)) xs

/-- Underfunding while executing the GAS / STATICCALL / reply check.
Depth refusal has no child. Unsupported children have no verdict. -/
def callGap (p : Process) (target : Address) (req : Request) (ret : StaticRead.Resume) (xs : List Nat) : Prop :=
  if p.env.gas < StaticRead.fee p target then True
  else if p.journal.depth+1 > 1024 then (StaticRead.declined p target (ret.rest xs)).env.gas < ret.failed
  else ∃ a, run (StaticRead.entry p target) (StaticRead.child p target (calldata req)) = some a ∧
    (StaticRead.finish p target (calldata req) (ret.rest xs) a).env.gas < guardFee ret a.exit

/-- Evidence that the call actually took place and passed the guard. -/
structure Continued (p : Process) (target : Address) (req : Request)
    (ret : StaticRead.Resume) (xs : List Nat) (a : Outcome) : Prop where
  fee : StaticRead.fee p target ≤ p.env.gas
  depth : p.journal.depth+1 ≤ 1024
  ran : run (StaticRead.entry p target) (StaticRead.child p target (calldata req)) = some a
  ok : a.exit.success = true
  size : (Calls.data a.exit).length = 32
  budget : ret.cost ≤ (StaticRead.finish p target (calldata req) (ret.rest xs) a).env.gas

inductive Short (j : State) (f : World.Frame) (held : Bool) : Payment → Nat → Prop where
  | terminal {cost need gas : Nat} {obs : List Observation} {post : State} {ex : Exit}
      (price : cost ≤ need) (normal : ex ≠ .exception) (low : gas < need) :
      Short j f held (debit j obs cost need (fun n => some ⟨post,ex,n,obs⟩)) gas
  | prior {cost need gas : Nat} {p : Process} {target : Address} {req : Request}
      {ret : StaticRead.Resume} {xs : List Nat} (price : cost ≤ need)
      (point : Checkpoint j f held p target req ret xs) (low : gas < need) :
      Short j f held (debit j p.observations cost need (readBill j p target req ret xs)) gas
  | during {cost need gas : Nat} {p : Process} {target : Address} {req : Request}
      {ret : StaticRead.Resume} {xs : List Nat} (price : cost ≤ need)
      (point : Checkpoint j f held p target req ret xs) (paid : need ≤ gas)
      (low : callGap (fund p (gas-cost)) target req ret xs) :
      Short j f held (debit j p.observations cost need (readBill j p target req ret xs)) gas
  | later {cost need gas : Nat} {p : Process} {target : Address} {req : Request}
      {ret : StaticRead.Resume} {xs : List Nat} {a : Outcome} (price : cost ≤ need)
      (point : Checkpoint j f held p target req ret xs) (paid : need ≤ gas)
      (ok : Continued (fund p (gas-cost)) target req ret xs a)
      (rest : let u := resumed (fund p (gas-cost)) target req ret xs a
        Short j f held (payment j u) u.env.gas) :
      Short j f held (debit j p.observations cost need (readBill j p target req ret xs)) gas

theorem lowReject {n : Nat} (run : Gate.rejected j p n = some o)
    (ex : o.exit = .exception) : p.env.gas < n := by
  unfold Gate.rejected at run
  split at run
  · assumption
  · cases Option.some.inj run
    contradiction

private theorem guardGap (h : ret.strict j p xs a.exit = some o)
    (ex : o.exit = .exception) :
    p.env.gas < guardFee ret a.exit ∨ (a.exit.success = true ∧
      (Calls.data a.exit).length = 32 ∧ ret.cost ≤ p.env.gas ∧
      eval j (ret.back p (EVM.read 32 (Calls.data a.exit)) xs) = some o) := by
  unfold StaticRead.Resume.strict at h
  unfold guardFee
  split at h
  next ok =>
    rw [ite_eq_left ok]
    split at h
    next full =>
      rw [ite_eq_left full]
      split at h
      · exact .inl (by assumption)
      · exact .inr ⟨ok,full,Nat.le_of_not_lt (by assumption),h⟩
    next small => rw [ite_eq_right small]; exact .inl (lowReject h ex)
  next no => rw [ite_eq_right no]; exact .inl (lowReject h ex)

theorem readGap (h : readBill j p target req ret xs gas = some o)
    (ex : o.exit = .exception) :
    let q := fund p gas
    callGap q target req ret xs ∨ ∃ a, Continued q target req ret xs a ∧
      eval j (resumed q target req ret xs a) = some o := by
  intro q
  change (if q.env.gas < StaticRead.fee q target then some (⟨j,.exception,0,q.observations⟩ : Outcome)
    else if q.journal.depth+1 > 1024 then Gate.rejected j (StaticRead.declined q target (ret.rest xs)) ret.failed
    else (run (StaticRead.entry q target) (StaticRead.child q target (calldata req))).bind
      fun a => ret.strict j (StaticRead.finish q target (calldata req) (ret.rest xs) a) xs a.exit)
    = some o at h
  unfold callGap
  split at h
  next low => rw [ite_eq_left low]; exact .inl trivial
  next fee =>
    rw [ite_eq_right fee]
    split at h
    next depth => rw [ite_eq_left depth]; exact .inl (lowReject h ex)
    next ready =>
      rw [ite_eq_right ready]
      cases ran : run (StaticRead.entry q target) (StaticRead.child q target (calldata req)) with
      | none => rw [ran] at h; contradiction
      | some a =>
        rw [ran,Option.bind_some] at h
        rcases guardGap h ex with low | ⟨ok,size,budget,ev⟩
        · exact .inl ⟨a,rfl,low⟩
        · exact .inr ⟨a,⟨Nat.le_of_not_lt fee,Nat.le_of_not_lt ready,ran,ok,size,budget⟩,ev⟩

theorem Schedule.short (h : Schedule j f held Q obs prog pay)
    (actual : pay gas = some o) (ex : o.exit = .exception) : Short j f held pay gas := by
  induction h generalizing gas with
  | returned price _ | denied price =>
    apply Short.terminal price (by simp)
    unfold debit at actual
    split at actual
    · assumption
    · cases Option.some.inj actual
      contradiction
  | @invoke cost need p target req ret xs resume price point _ _ _ ih =>
    unfold debit at actual
    split at actual
    · exact .prior price point (by assumption)
    next paid =>
      rcases readGap actual ex with low | ⟨a,cont,ev⟩
      · exact .during price point (Nat.le_of_not_lt paid) low
      · refine .later price point (Nat.le_of_not_lt paid) cont ?_
        exact ih (gas-cost) a cont.ran cont.ok cont.size ev

private theorem guardShort (low : p.env.gas < guardFee ret a.exit) :
    ret.strict j p xs a.exit = some ⟨j,.exception,0,p.observations⟩ := by
  unfold guardFee at low
  cases ok : a.exit.success <;> simp [ok,StaticRead.Resume.strict] at low ⊢
  · exact ite_eq_left low
  · split at low <;> simp [*,Gate.rejected]

theorem callGap.exhausts (low : callGap (fund p gas) target req ret xs) :
    ∃ obs, readBill j p target req ret xs gas = some ⟨j,.exception,0,obs⟩ := by
  unfold callGap at low
  unfold readBill
  dsimp only
  change (if gas < StaticRead.fee (fund p gas) target then _ else _) at low
  split at low
  next cheap => exact ⟨_,ite_eq_left cheap⟩
  next enough =>
    rw [ite_eq_right enough]
    split at low
    next deep =>
      rw [ite_eq_left deep,Gate.rejected,ite_eq_left low]
      exact ⟨_,rfl⟩
    next ready =>
      obtain ⟨a,h,under⟩ := low
      rw [ite_eq_right ready,h,Option.bind_some,guardShort under]
      exact ⟨_,rfl⟩

theorem Continued.bill (cont : Continued (fund p gas) target req ret xs a) :
    readBill j p target req ret xs gas = eval j (resumed (fund p gas) target req ret xs a) := by
  unfold readBill
  dsimp only
  rw [ite_eq_right (Nat.not_lt.mpr (show StaticRead.fee (fund p gas) target ≤ gas from cont.fee)),ite_eq_right (Nat.not_lt.mpr cont.depth),
    cont.ran,Option.bind_some,StaticRead.Resume.strict,ite_eq_left cont.ok,ite_eq_left cont.size,
    ite_eq_right (Nat.not_lt.mpr cont.budget)]
  rfl

theorem Short.exhausts (h : Short j f held pay gas) :
    ∃ obs, pay gas = some ⟨j,.exception,0,obs⟩ := by
  induction h with
  | terminal _ _ low | prior _ _ low => exact ⟨_,ite_eq_left low⟩
  | during _ _ paid low =>
    rw [debit,ite_eq_right (Nat.not_lt.mpr paid)]
    exact low.exhausts
  | later _ _ paid cont _ ih =>
    rw [debit,ite_eq_right (Nat.not_lt.mpr paid),cont.bill]
    exact ih

/-- Unsupported execution and ordinary REVERT cannot witness a shortfall. -/
theorem Schedule.short_iff (h : Schedule j f held Q obs prog pay) :
    Short j f held pay gas ↔ ∃ seen, pay gas = some ⟨j,.exception,0,seen⟩ :=
  ⟨Short.exhausts,fun ⟨_,ran⟩ => h.short ran rfl⟩

theorem PricedReceipt.exception (h : PricedReceipt j f held Q prog)
    (actual : run j f = some o) (ex : o.exit = .exception) :
    (held = true ∧ f.readOnly = true) ∨ Short j f held (fun n => run j {f with gas := n}) f.gas := by
  rcases h.tariff with ⟨lock,ro,_⟩ | ⟨_,schedule⟩
  · exact .inl ⟨lock,ro⟩
  · exact .inr (schedule.short actual ex)

end FormalEVM.IR.Auto.FrameProof.Remote
