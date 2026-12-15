import FormalEVM.IR.Auto.Remote.Sequence.Link

/-! A quantitative classification of exceptions. All calls in a diagnosis
carry both their verified site and the full budget function. Continuations
are reached only by an actual run of a child and a successful ABI guard. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM World World.Execution DSL.Fixed
set_option maxHeartbeats 800000

variable {σ : Type} {init j : State} {f : World.Frame} {Q : Postcondition σ}
  {prog : DSL.Fixed.Flow (Result σ)} {c : Call} {gas : Nat} {a o : Outcome}
  {obs : List Observation} {pay : Payment}

def Call.gap (c : Call) (gas : Nat) : Prop :=
  match c.kind with
  | .read => callGap (fund c.p gas) c.target c.req (.jump c.ret) c.xs
  | .move mode => moveGap (fund c.p gas) c.target c.req c.ret c.xs mode

theorem Call.short (run : c.bill init gas = some o) (ex : o.exit = .exception) :
    c.gap gas ∨ ∃ a, c.accepted gas a ∧ eval init (c.back gas a) = some o := by
  rcases c with ⟨_ | mode,p,target,req,ret,xs⟩
  · exact readGap (p:=p) (target:=target) (req:=req) (ret:=.jump ret) (xs:=xs) (gas:=gas) (j:=init) run ex
  · exact moveShort (p:=p) (target:=target) (req:=req) (ret:=ret) (xs:=xs)
      (mode:=mode) (gas:=gas) (init:=init) run ex

theorem Call.exhausts (low : c.gap gas) :
    ∃ obs, c.bill init gas = some ⟨init,.exception,0,obs⟩ := by
  rcases c with ⟨_ | mode,p,target,req,ret,xs⟩
  · exact callGap.exhausts (p:=p) (target:=target) (req:=req) (ret:=.jump ret) (xs:=xs)
      (gas:=gas) (j:=init) low
  · exact moveGap.exhausts (p:=p) (target:=target) (req:=req) (ret:=ret) (xs:=xs)
      (mode:=mode) (gas:=gas) (init:=init) low

theorem Call.continues (ok : c.accepted gas a) :
    c.bill init gas = eval init (c.back gas a) := by
  rcases c with ⟨_ | mode,p,target,req,ret,xs⟩
  · exact Continued.bill (p:=p) (target:=target) (req:=req) (ret:=.jump ret) (xs:=xs)
      (gas:=gas) (j:=init) (a:=a) ok
  · exact Accepted.bill (p:=p) (target:=target) (req:=req) (ret:=ret) (xs:=xs)
      (mode:=mode) (gas:=gas) (init:=init) (a:=a) ok

inductive Short (init : State) (f : World.Frame) : State → Payment → Nat → Prop where
  | terminal {j post : State} {cost need gas : Nat} {obs : List Observation} {ex : Exit}
      (price : cost ≤ need) (normal : ex ≠ .exception) (low : gas < need) :
      Short init f j (debit init obs cost need (fun n => some ⟨post,ex,n,obs⟩)) gas
  | prior {j : State} {cost need gas : Nat} {c : Call} (price : cost ≤ need)
      (site : c.verified j f) (low : gas < need) :
      Short init f j (debit init c.p.observations cost need (c.bill init)) gas
  | during {j : State} {cost need gas : Nat} {c : Call} (price : cost ≤ need)
      (site : c.verified j f) (paid : need ≤ gas) (low : c.gap (gas-cost)) :
      Short init f j (debit init c.p.observations cost need (c.bill init)) gas
  | later {j : State} {cost need gas : Nat} {c : Call} {a : Outcome}
      (price : cost ≤ need) (site : c.verified j f) (paid : need ≤ gas)
      (ok : c.accepted (gas-cost) a)
      (rest : let q := c.back (gas-cost) a
        Short init f (c.kind.after j f a) (payment init q) q.env.gas) :
      Short init f j (debit init c.p.observations cost need (c.bill init)) gas

theorem Tariff.short (h : Tariff init f Q j obs prog pay) (actual : pay gas = some o)
    (ex : o.exit = .exception) : Short init f j pay gas := by
  induction h generalizing gas with
  | returned price _ | denied price | explained price =>
    apply Short.terminal price (by simp)
    unfold debit at actual
    split at actual
    · assumption
    · cases Option.some.inj actual
      contradiction
  | @call j cost need c resume price site _ _ _ ih =>
    unfold debit at actual
    split at actual
    · exact .prior price site (by assumption)
    next paid =>
      rcases Call.short actual ex with low | ⟨a,cont,ev⟩
      · exact .during price site (Nat.le_of_not_lt paid) low
      · refine .later price site (Nat.le_of_not_lt paid) cont ?_
        exact ih (gas-cost) a cont ev

theorem Short.exhausts (h : Short init f j pay gas) :
    ∃ obs, pay gas = some ⟨init,.exception,0,obs⟩ := by
  induction h with
  | terminal _ _ low | prior _ _ low => exact ⟨_,ite_eq_left low⟩
  | during _ _ paid low =>
    rw [debit,ite_eq_right (Nat.not_lt.mpr paid)]
    exact Call.exhausts low
  | later _ _ paid cont _ ih =>
    rw [debit,ite_eq_right (Nat.not_lt.mpr paid),Call.continues cont]
    exact ih

theorem Tariff.short_iff (h : Tariff init f Q j obs prog pay) :
    Short init f j pay gas ↔ ∃ seen, pay gas = some ⟨init,.exception,0,seen⟩ :=
  ⟨Short.exhausts,fun ⟨_,ran⟩ => h.short ran rfl⟩

theorem PricedReceipt.exception (h : PricedReceipt j f Q prog) (actual : run j f = some o)
    (ex : o.exit = .exception) :
    f.readOnly = true ∨ Short j f j (fun n => run j {f with gas := n}) f.gas := by
  rcases h.tariff with ⟨ro,_⟩ | ⟨_,schedule⟩
  · exact .inl ro
  · exact .inr (schedule.short actual ex)

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
