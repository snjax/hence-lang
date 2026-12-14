import FormalEVM.DSL.Ledger.Core
import FormalEVM.DSL.LP.Execution

namespace FormalEVM.DSL.Ledger

def Op.arguments (x y z : Nat) : Op → List Nat
  | .formula p _ => accounts p x y
  | .total | .word _ => []
  | .balance => [x]
  | .allowance | .approve | .send => [x,y]
  | .spend => [x,y,z]

def Op.Clean (x y : Nat) : Op → Prop
  | .formula p _ => x < 2^160 ∧ (p = true → y < 2^160)
  | .total | .word _ => True
  | .balance | .approve | .send => x < 2^160
  | .allowance | .spend => x < 2^160 ∧ y < 2^160

def observed (s : State) (v : Nat) : Outcome × State := (⟨.success v,[]⟩,s)

def Op.effect (s : State) (sender x y z : Nat) (static : Bool) : Op → Outcome × State
  | .formula _ t => observed s (t.value s x y)
  | .word n => observed s n
  | .total => observed s (LP.supply s)
  | .balance => observed s (LP.balance s x)
  | .allowance => observed s (LP.allowance s x y)
  | .send => LP.sendResult s sender x y static
  | .approve => LP.approveResult s sender x y static
  | .spend => LP.spendResult s x y sender z static

variable {d : Scheme} {m : Entry} {ctx : Context} {s t : State}
  {out : Outcome} {x y z sender : Nat} {static : Bool}

private theorem rename (ok : d.check = true) (mem : m ∈ d.rows)
    (base : LP.contract.method m.op.prototype.name = some m.op.prototype) :
    d.contract.admits m.name ctx [] out t ↔
      LP.contract.admits m.op.prototype.name ctx [] out t := by
  have h := Scheme.checked ok
  simp only [Contract.admits,h.1,(h.2.2 m mem).2,LP.valid,base]
  rfl

private theorem constant (ok : d.check = true) (mem : m ∈ d.rows) {n : Nat}
    (word : m.op = .word n) (v : LP.Valid s) (who : sender < 2^160) :
    d.contract.admits m.name {sender,read := s,static} [] out t ↔ (out,t) = observed s n := by
  have h := Scheme.checked ok
  obtain ⟨fit,look⟩ := h.2.2 m mem
  simp only [word,Op.fits,decide_eq_true_eq] at fit
  have pre : d.contract.invariant s := LP.invariant_iff.mpr v.issued
  have frame : Equations [] s t ↔ t = s := by
    constructor
    · exact fun eq => funext fun k => eq.frame (by simp)
    · rintro rfl k; simp [equation,Equation.holds]
  simp only [Contract.admits,h.1,pre,look]
  simp [Entry.method,word,Op.prototype,LP.read,Method.execute,Signature.accepts,
    Frame.close,underfunded,Method.outputValue,Expr.output,Expr.eval,Ty.fits,fit,who,
    Plan.realizes,frame,observed]
  grind

private theorem calculated (ok : d.check = true) (mem : m ∈ d.rows) {f : Term} {p : Bool}
    (formula : m.op = .formula p f) (v : LP.Valid s) (fixed : d.Fixed s)
    (who : sender < 2^160) (clean : m.op.Clean x y) :
    d.contract.admits m.name {sender,args := accounts p x y,read := s,static} [] out t ↔
      (out,t) = observed s (f.value s x y) := by
  have h := Scheme.checked ok
  obtain ⟨fit,look⟩ := h.2.2 m mem
  simp only [formula,Op.fits,Op.Clean] at fit clean
  have same := fixed m mem _ _ formula
  have ev := Term.eval v same x y fit sender static
  have bound := (Term.bounded v same x y fit).2
  have pre : d.contract.invariant s := LP.invariant_iff.mpr v.issued
  have frame : Equations [] s t ↔ t = s := by
    constructor
    · exact fun eq => funext fun k => eq.frame (by simp)
    · rintro rfl k; simp [equation,Equation.holds]
  simp only [Contract.admits,h.1,pre,look]
  have other := clean.2
  cases p <;>
    simp [accounts] at ev other <;>
    simp [Entry.method,formula,Op.prototype,LP.read,inputs,accounts,Method.execute,Signature.accepts,
      Frame.close,underfunded,Method.outputValue,Expr.output,ev,Ty.fits,bound,who,clean.1,other,
      Plan.realizes,frame,observed] <;> grind

/-- Reuse an operation proof regardless of the ABI name or the other rows. -/
theorem admits_iff (ok : d.check = true) (mem : m ∈ d.rows)
    (v : LP.Valid s) (fixed : d.Fixed s) (who : sender < 2^160) (clean : m.op.Clean x y)
    (second : y < 2^256) (third : z < 2^256) :
    d.contract.admits m.name {sender,args := m.op.arguments x y z,read := s,static} [] out t ↔
    (out,t) = m.op.effect s sender x y z static := by
  cases e : m.op with
  | formula p f => exact calculated ok mem e v fixed who clean
  | word n => exact constant ok mem e v who
  | total =>
    rw [rename ok mem (by rw [e]; rfl),e]
    exact (LP.view_iff (v := .totalSupply) v who (by simp [LP.View.Valid,LP.View.args])).trans
      (Prod.mk.injEq ..).symm.to_iff
  | balance =>
    rw [e] at clean
    rw [rename ok mem (by rw [e]; rfl),e]
    exact (LP.view_iff (v := .balanceOf x) v who (by simp [LP.View.Valid,LP.View.args]; exact clean)).trans
      (Prod.mk.injEq ..).symm.to_iff
  | allowance =>
    simp only [e,Op.Clean] at clean
    rw [rename ok mem (by rw [e]; rfl),e]
    exact (LP.view_iff (v := .allowance x y) v who
      (by simp [LP.View.Valid,LP.View.args,clean])).trans (Prod.mk.injEq ..).symm.to_iff
  | send =>
    rw [e] at clean
    rw [rename ok mem (by rw [e]; rfl),e]
    exact LP.transfer_iff v who clean second
  | approve =>
    rw [e] at clean
    rw [rename ok mem (by rw [e]; rfl),e]
    exact LP.approve_iff v who clean second
  | spend =>
    simp only [e,Op.Clean] at clean
    rw [rename ok mem (by rw [e]; rfl),e]
    exact LP.transferFrom_iff v who clean.1 clean.2 third

theorem preserves (op : Op) (s : State) (sender x y z : Nat) (static : Bool) :
    LP.supply (op.effect s sender x y z static).2 = LP.supply s := by
  cases op <;> simp [Op.effect,observed,LP.sendResult,LP.approveResult,LP.spendResult,LP.failed]
  all_goals repeat first | split | simp [LP.spend]

theorem fixed_next (h : d.Fixed s) (op : Op) :
    d.Fixed (op.effect s sender x y z static).2 := by
  intro m mem p f eq
  rw [preserves,h m mem p f eq]

end FormalEVM.DSL.Ledger
