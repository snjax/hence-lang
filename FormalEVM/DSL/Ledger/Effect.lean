import FormalEVM.DSL.Ledger.Distribute
import FormalEVM.DSL.LP.Execution

namespace FormalEVM.DSL.Ledger

def Op.arguments (x y z : Nat) : Op → List Nat
  | .formula p _ => accounts p x y
  | .total | .word _ => []
  | .balance => [x]
  | .allowance | .approve | .send => [x,y]
  | .spend | .split _ => [x,y,z]

def Op.Clean (x y : Nat) : Op → Prop
  | .formula p _ => x < 2^160 ∧ (p = true → y < 2^160)
  | .total | .word _ => True
  | .balance | .approve | .send => x < 2^160
  | .allowance | .spend | .split _ => x < 2^160 ∧ y < 2^160

def observed (s : State) (v : Nat) : Outcome × State := (⟨.success v,[]⟩,s)

def Op.effect (s : State) (sender x y z : Nat) (static : Bool) : Op → Outcome × State
  | .formula _ t => observed s (t.value s x y)
  | .word n => observed s n
  | .total => observed s (LP.supply s)
  | .balance => observed s (LP.balance s x)
  | .allowance => observed s (LP.allowance s x y)
  | .send => LP.sendResult s sender x y static
  | .approve => LP.approveResult s sender x y static
  | .split f => Distribute.effect s sender x y z static f
  | .spend => LP.spendResult s x y sender z static

variable {d : Scheme} {m : Entry} {ctx : Context} {s t : State}
  {out : Outcome} {x y z sender : Nat} {static : Bool}

private def baseAdmits (d : Scheme) (m : Entry) (ctx : Context) (replies : List Reply)
    (out : Outcome) (t : State) : Prop :=
  Ty.address.fits ctx.sender = true ∧ d.contract.invariant ctx.read ∧
    ∃ p, m.base.execute ctx replies = some p ∧ out = p.toOutcome ∧
      p.realizes d.contract ctx.read t

private theorem rename (d : Scheme)
    (base : LP.contract.method m.op.prototype.name = some m.op.prototype) :
    baseAdmits d m ctx [] out t ↔
      LP.contract.admits m.op.prototype.name ctx [] out t := by
  simp only [baseAdmits,Contract.admits,LP.valid,base,true_and]
  rfl

private theorem constant (ok : d.check = true) (mem : m ∈ d.rows) {n : Nat}
    (word : m.op = .word n) (v : LP.Valid s) (who : sender < 2^160) :
    baseAdmits d m {sender,read := s,static} [] out t ↔ (out,t) = observed s n := by
  have h := Scheme.checked ok
  obtain ⟨fit,look⟩ := h.2.2 m mem
  simp only [word,Op.fits,decide_eq_true_eq] at fit
  have pre : d.contract.invariant s := LP.invariant_iff.mpr v.issued
  have frame : Equations [] s t ↔ t = s := by
    constructor
    · exact fun eq => funext fun k => eq.frame (by simp)
    · rintro rfl k; simp [equation,Equation.holds]
  simp only [baseAdmits,pre]
  simp [Entry.base,word,Op.prototype,LP.read,Method.execute,Signature.accepts,
    Frame.close,underfunded,Method.outputValue,Expr.output,Expr.eval,Ty.fits,fit,who,
    Plan.realizes,frame,observed]
  grind

private theorem calculated (ok : d.check = true) (mem : m ∈ d.rows) {f : Term} {p : Bool}
    (formula : m.op = .formula p f) (v : LP.Valid s) (fixed : d.Fixed s)
    (who : sender < 2^160) (clean : m.op.Clean x y) :
    baseAdmits d m {sender,args := accounts p x y,read := s,static} [] out t ↔
      (out,t) = observed s (f.value s x y) := by
  have h := Scheme.checked ok
  obtain ⟨fit,look⟩ := h.2.2 m mem
  simp only [formula,Op.fits,Op.Clean] at fit clean
  have same := fixed m mem (by rw [formula]; rfl)
  have ev := Term.eval v same x y fit sender static
  have bound := (Term.bounded v same x y fit).2
  have pre : d.contract.invariant s := LP.invariant_iff.mpr v.issued
  have frame : Equations [] s t ↔ t = s := by
    constructor
    · exact fun eq => funext fun k => eq.frame (by simp)
    · rintro rfl k; simp [equation,Equation.holds]
  simp only [baseAdmits,pre]
  have other := clean.2
  cases p <;>
    simp [accounts] at ev other <;>
    simp [Entry.base,formula,Op.prototype,LP.read,inputs,accounts,Method.execute,Signature.accepts,
      Frame.close,underfunded,Method.outputValue,Expr.output,ev,Ty.fits,bound,who,clean.1,other,
      Plan.realizes,frame,observed] <;> grind

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem distributed (ok : d.check = true) (mem : m ∈ d.rows) {f : Portion}
    (op : m.op = .split f) (v : LP.Valid s)
    (who : sender < 2^160) (clean : m.op.Clean x y) (third : z < 2^256) :
    baseAdmits d m {sender,args := [x,y,z],read := s,static} [] out t ↔
      (out,t) = Distribute.effect s sender x y z static f := by
  have h := Scheme.checked ok
  obtain ⟨fit,look⟩ := h.2.2 m mem
  simp only [op,Op.fits,Op.Clean] at fit clean
  have ev := Portion.eval fit s sender x y z static
  have small := Portion.bound fit z
  have feeFit := Nat.lt_of_le_of_lt small third
  have netFit := Nat.lt_of_le_of_lt (Nat.sub_le z (f.value z)) third
  have pre : d.contract.invariant s := LP.invariant_iff.mpr v.issued
  simp only [baseAdmits,pre]
  simp [Entry.base,op,Op.prototype,Portion.method,LP.log,
    Method.execute,Signature.accepts,Ty.fits,clean,who,third,
    List.foldlM,Frame.step,Frame.apply,enabled,Expr.eval,Failure.fromNotice,
    wireArgs,Expr.output,Distribute.effect,LP.balance]
  by_cases funded : z ≤ s (.field "units" sender)
  · have p := Distribute.covered (a := x) (b := y) (cut := f.value z) (src := sender) funded
    have q := Distribute.equations v (a := x) (b := y) (src := sender) (t := t) funded small
    change (Equations _ s t ∧ d.contract.invariant t) ↔ _ at q
    unfold Distribute.writes at p q
    cases static <;>
      simp [funded,Nat.not_lt_of_ge funded,Frame.fail,Frame.close,Expr.key,Expr.eval,
        Change.update,Method.outputValue,Expr.output,Ty.fits,p,Plan.realizes,
        LP.failed,Distribute.success,q,ev,small,feeFit,netFit] <;> simp [eq_comm]
  · simp [funded,Nat.lt_of_not_ge funded,Frame.fail,Frame.close,Plan.realizes,LP.failed] <;> simp [eq_comm]

/-- Reuse an operation proof regardless of the ABI name or the other rows. -/
private theorem base_iff (ok : d.check = true) (mem : m ∈ d.rows)
    (v : LP.Valid s) (fixed : d.Fixed s) (who : sender < 2^160) (clean : m.op.Clean x y)
    (second : y < 2^256) (third : z < 2^256) :
    baseAdmits d m {sender,args := m.op.arguments x y z,read := s,static} [] out t ↔
    (out,t) = m.op.effect s sender x y z static := by
  cases e : m.op with
  | split f => exact distributed ok mem e v who clean third
  | formula p f => exact calculated ok mem e v fixed who clean
  | word n => exact constant ok mem e v who
  | total =>
    rw [rename d (m := m) (by rw [e]; rfl),e]
    exact (LP.view_iff (v := .totalSupply) v who (by simp [LP.View.Valid,LP.View.args])).trans
      (Prod.mk.injEq ..).symm.to_iff
  | balance =>
    rw [e] at clean
    rw [rename d (m := m) (by rw [e]; rfl),e]
    exact (LP.view_iff (v := .balanceOf x) v who (by simp [LP.View.Valid,LP.View.args]; exact clean)).trans
      (Prod.mk.injEq ..).symm.to_iff
  | allowance =>
    simp only [e,Op.Clean] at clean
    rw [rename d (m := m) (by rw [e]; rfl),e]
    exact (LP.view_iff (v := .allowance x y) v who
      (by simp [LP.View.Valid,LP.View.args,clean])).trans (Prod.mk.injEq ..).symm.to_iff
  | send =>
    rw [e] at clean
    rw [rename d (m := m) (by rw [e]; rfl),e]
    exact LP.transfer_iff v who clean second
  | approve =>
    rw [e] at clean
    rw [rename d (m := m) (by rw [e]; rfl),e]
    exact LP.approve_iff v who clean second
  | spend =>
    simp only [e,Op.Clean] at clean
    rw [rename d (m := m) (by rw [e]; rfl),e]
    exact LP.transferFrom_iff v who clean.1 clean.2 third

def Entry.allowed (m : Entry) (sender x y z : Nat) :=
  m.conditions.all (Condition.test sender (m.op.arguments x y z))

theorem admits_iff (ok : d.check = true) (mem : m ∈ d.rows)
    (v : LP.Valid s) (fixed : d.Fixed s) (who : sender < 2^160) (clean : m.op.Clean x y)
    (second : y < 2^256) (third : z < 2^256) :
    d.contract.admits m.name {sender,args := m.op.arguments x y z,read := s,static} [] out t ↔
    (out,t) = if m.allowed sender x y z then m.op.effect s sender x y z static
              else LP.failed .empty s := by
  have h := Scheme.checked ok
  have pre : d.contract.invariant s := LP.invariant_iff.mpr v.issued
  simp only [Contract.admits,h.1,(h.2.2 m mem).2,true_and]
  rw [Entry.method,Condition.execute _ _ _ (Scheme.validEntry ok m mem)]
  unfold Entry.allowed
  split
  · exact base_iff ok mem v fixed who clean second third
  · simp [pre,Ty.fits,who,Plan.realizes,LP.failed,eq_comm]

theorem preserves (op : Op) (s : State) (sender x y z : Nat) (static : Bool) :
    LP.supply (op.effect s sender x y z static).2 = LP.supply s := by
  cases op <;> simp [Op.effect,observed,LP.sendResult,LP.approveResult,LP.spendResult,Distribute.effect,LP.failed]
  all_goals repeat first | split | simp [LP.spend]

theorem fixed_next (h : d.Fixed s) (op : Op) :
    d.Fixed (op.effect s sender x y z static).2 := by
  intro m mem eq
  rw [preserves,h m mem eq]

end FormalEVM.DSL.Ledger
