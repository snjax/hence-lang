import FormalEVM.IR.Auto.ServicePaymentResult

/-! A refused token payment. A depth check launches no frame. All other
    refusals keep the exact ABI request and the entire child observation
    tree under the same reentrancy gate as a successful transfer. -/
namespace FormalEVM.IR.Auto.ServiceCharge
open World World.Execution
set_option maxRecDepth 16000

inductive Refusal (q : Process) (token : Address) (r : Transfer.Request) (stack : List Nat) :
    Exit → Process → Bool → Prop where
  | depth (deep : q.journal.depth + 1 > 1024) :
      Refusal q token r stack .refused (Transfer.declined q token r stack) false
  | child {a : Outcome} (depth : q.journal.depth + 1 ≤ 1024)
      (ran : run (Transfer.entry q token) (Transfer.child q token r) = some a)
      (bad : Wire.decode .bool a.exit ≠ .value 1) :
      Refusal q token r stack a.exit (Transfer.finish q token r stack a) true

def Observed (q : Process) (token : Address) (r : Transfer.Request) (ex : Exit)
    (fin : Process) (launched : Bool) : Prop :=
  if launched then
    ∃ a, run (Transfer.entry q token) (Transfer.child q token r) = some a ∧
      a.exit = ex ∧ Market.Request.Binds q (Market.Request.write token r) (Transfer.child q token r) ∧
      Gate.Covered q.env.owner (Transfer.entry q token) (Transfer.child q token r) a ∧
      fin.observations = q.observations ++
        (⟨.call 0,Transfer.child q token r,ex,a.gasLeft⟩ :: a.observed)
  else ex = .refused ∧ fin.observations = q.observations

variable {p fin : Process} {code : EVM.Bytes} {reject collect perform gas ret sold : Nat}
  {token : Address} {tail : List Nat} {launched : Bool} {ex : Exit}

theorem funded (paid : Transfer.fee (ready p perform gas ret sold token tail) token ≤
      (ready p perform gas ret sold token tail).env.gas)
    (j : State) (k : Continuation) :
    let q := ready p perform gas ret sold token tail
    let req := request p sold
    outcome j p perform gas ret sold token tail k =
      if q.journal.depth+1 > 1024 then Gate.rejected j (Transfer.declined q token req (ret::tail)) 46
      else (run (Transfer.entry q token) (Transfer.child q token req)).bind
        fun a =>
          let f := Transfer.finish q token req (ret::tail) a
          if decide (Wire.decode .bool a.exit = .value 1) then
            if f.env.gas < 49 then some ⟨j,.exception,0,f.observations⟩
            else k (Gate.back f ret tail 49)
          else Gate.rejected j f 46 := by
  dsimp only
  have lower : 2 ≤ p.env.gas - 51 - ServicePayout.cost (packed p perform ret sold tail) :=
    Nat.le_trans (Nat.le_add_right 2 _) paid
  have front : ¬ p.env.gas < 51 := by omega
  have access : ¬ (packed p perform ret sold tail).env.gas <
      ServicePayout.cost (packed p perform ret sold tail) := by
    change ¬ p.env.gas - 51 < _
    omega
  unfold outcome
  rw [ite_eq_right front]
  simp only [finishWith,ServicePayout.invokeThen,ite_eq_right access]
  rw [show ServicePayout.ready (packed p perform ret sold tail) gas token (request p sold)
    (ret::tail) = ready p perform gas ret sold token tail from rfl,ite_eq_right (Nat.not_lt.mpr paid)]

theorem Refusal.checked (shared : ServicePayout.Shared code reject perform gas)
    (opened : ServicePaymentResult.Open code p) (fit : sold < 2^256)
    (paid : Transfer.fee (ready p perform gas ret sold token tail) token ≤
      (ready p perform gas ret sold token tail).env.gas)
    (bad : Refusal (ready p perform gas ret sold token tail) token (request p sold)
      (ret::tail) ex fin launched) (j : State) (k : Continuation) :
    outcome j p perform gas ret sold token tail k = Gate.rejected j fin 46 ∧
    Wire.decode .bool ex ≠ .value 1 ∧
    Observed (ready p perform gas ret sold token tail) token (request p sold) ex fin launched := by
  let q := ready p perform gas ret sold token tail
  rw [funded paid]
  cases bad with
  | depth deep =>
    rw [ite_eq_left deep]
    exact ⟨rfl,by decide,rfl,rfl⟩
  | child depth ran failed =>
    rw [ite_eq_right (Nat.not_lt.mpr depth),ran]
    simp only [Option.bind,decide_eq_true_eq,ite_eq_right failed]
    have locked := (shared.transferLocked (p:=q) opened.img opened.direct opened.busy ran (ret::tail)).1
    exact ⟨True.intro,failed,_,ran,rfl,Market.Request.transfer q token fit,locked,rfl⟩

end FormalEVM.IR.Auto.ServiceCharge
