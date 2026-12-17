import FormalEVM.IR.Auto.CallerGuard
import FormalEVM.IR.Auto.Writer
import FormalEVM.World.Metered

/-! Compose the bytes of a guarded getter with the actual local writes.
    The child may be arbitrary code. An unsupported child remains explicit.
    On return its warm set is retained and its whole subtree was read-only. -/
namespace FormalEVM.IR.Auto.Dynamic
open World World.Execution World.Calls
attribute [local irreducible] EVM.read EVM.Storage.run eval run
set_option maxHeartbeats 650000

def Receipt (j : State) (q : Process) (ex : Exit) (xs : List Nat) (effect : Writer.Effect) (meter : Writer.Meter)
    (result : Option Execution.Outcome) : Prop :=
  if agrees q.env.sender ex then
    let bill := meter (Pure.input q.env) (context q.journal q.env) (project q.journal q.env.owner) xs
    result = if q.env.readOnly || decide (q.env.gas < 40 + bill.need) then
          some ⟨j,.exception,0,q.observations⟩
        else
          let t := effect (Pure.input q.env) (context q.journal q.env)
            (project q.journal q.env.owner) xs
          some ⟨patch q.journal q.env.owner t,.returned [],q.env.gas-(40+bill.cost),q.observations⟩
  else result = Gate.rejected j q 45

variable {code : Bytes} {dst width : Nat} {effect : Writer.Effect} {meter : Writer.Meter}
  {xs : List Nat} {q : Process}

theorem receipt (w : Writer.Installed code dst width effect meter)
    (img : image q = code) (len : xs.length = width) (j : State) (ex : Exit) :
    Receipt j q ex xs effect meter (guarded j q ex xs dst) := by
  let p := next q 40 ⟨dst,xs,q.cpu.memory⟩ q.journal
  let bill := meter (Pure.input q.env) (context q.journal q.env) (project q.journal q.env.owner) xs
  have law := w p img rfl len
  unfold guarded Receipt
  split
  · dsimp only
    have paid := law p.env.gas j
    by_cases low : q.env.gas < 40
    · have short : q.env.gas < 40 + bill.need := by omega
      rw [ite_eq_left low,ite_eq_left]
      exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true short))
    rw [ite_eq_right low]
    change eval j p = _
    rw [show eval j p = _ from paid]
    simp only [p,next]
    cases ro : q.env.readOnly <;> simp only [Bool.false_eq_true,↓reduceIte,
      Bool.true_or,Bool.false_or,decide_eq_true_eq,Nat.sub_sub]
    rw [← ro]
    simp only [Pure.input,context]
    simp only [Nat.sub_lt_iff_lt_add (Nat.le_of_not_lt low),Nat.add_comm _ 40]
    rfl
  · rfl

def QueryReceipt (j : State) (q : Process) (target : Address) (args : Bytes) (xs : List Nat)
    (effect : Writer.Effect) (meter : Writer.Meter) (result : Option Execution.Outcome) : Prop :=
  if q.env.gas < StaticRead.fee q target then result = some ⟨j,.exception,0,q.observations⟩
  else if q.journal.depth + 1 > 1024 then
    result = Gate.rejected j (StaticRead.declined q target xs) 45
  else match run (StaticRead.entry q target) (StaticRead.child q target args) with
    | none => result = none
    | some a =>
      let back := StaticRead.finish q target args xs a
      back.journal.ledger = q.journal.ledger ∧
      (∀ o ∈ a.observed, o.frame.readOnly = true) ∧
      Receipt j back a.exit xs effect meter result

theorem queryReceipt (w : Writer.Installed code dst width effect meter)
    (img : image q = code) (len : xs.length = width)
    (j : State) (target : Address) (args : Bytes) :
    QueryReceipt j q target args xs effect meter (authorized j q target args xs dst) := by
  unfold QueryReceipt authorized
  split
  · rfl
  split
  · simp only [guarded,agrees,Wire.decode]
    rfl
  cases ran : run (StaticRead.entry q target) (StaticRead.child q target args) with
  | none => rfl
  | some a =>
    obtain ⟨ledger,static⟩ := Execution.readOnly ran rfl
    have kept : (StaticRead.finish q target args xs a).journal.ledger = q.journal.ledger := by
      simp only [StaticRead.finish,Attempt.finish]
      split
      · exact ledger
      · rfl
    refine ⟨kept,static,receipt (q := StaticRead.finish q target args xs a) w ?_ len j a.exit⟩
    rw [image,kept]
    exact img

variable {a : DSL.Bounded.Action} {name : String} {sig : DSL.Signature}
  {accepts : EVM.Input → Prop} {key price fee pc : Nat}

def InstalledWrites (code : Bytes) (accepts : EVM.Input → Prop) (a : DSL.Bounded.Action)
    (name : String) (sig : DSL.Signature) (key price fee pc dst : Nat)
    (effect : Writer.Effect) (meter : Writer.Meter) : Prop :=
  InstalledGuard code accepts a name sig key price fee pc dst ∧
  Writer.Installed code dst (2 * (fields a.params).length) effect meter ∧
  ∀ (j : State) (f : Frame), World.Calls.precompile f.codeAt = false →
    j.ledger.code f.codeAt = code → accepts (Pure.input f) →
    ∀ (xs : List Nat), stack (f.data.drop 4) (fields a.params) [] = some xs →
    ∀ (target : Address), (project j f.owner).current key = target.val →
    let cost := prefixCost j f price fee key
    ∃ q : Process, Gate.Linear (start j f) cost q ∧ q.journal.ledger = j.ledger ∧
      q.env = {f with gas := f.gas-cost} ∧ q.cpu.pc = pc ∧
      q.journal = (prepared j f key cost).journal ∧ q.observations = [] ∧
      StaticRead.Site q target (payload sig) xs ∧
      if f.gas < cost then run j f = some ⟨j,.exception,0,[]⟩
      else QueryReceipt j q target (payload sig) xs effect meter (run j f)

theorem linkWrites (g : InstalledGuard code accepts a name sig key price fee pc dst)
    (w : Writer.Checked code dst (2 * (fields a.params).length) effect meter) :
    InstalledWrites code accepts a name sig key price fee pc dst effect meter := by
  refine ⟨g,Writer.install w,?_⟩
  intro j f native img accept xs decoded target addr
  obtain ⟨p,lin,ledger,env,atPC,pre,trace,site,_,exec⟩ :=
    g.2.2.2 j f native img accept xs decoded target addr
  have size : xs.length = 2 * (fields a.params).length := by simpa using Dynamic.width decoded
  have same : image p = code := by rw [image,ledger,env]; exact img
  refine ⟨p,lin,ledger,env,atPC,pre,trace,site,?_⟩
  rw [exec]
  split
  · rfl
  exact queryReceipt (Writer.install w) same size j target _

end FormalEVM.IR.Auto.Dynamic
