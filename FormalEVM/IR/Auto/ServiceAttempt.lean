import FormalEVM.IR.Auto.ServiceRouteHistory
import FormalEVM.IR.Auto.ServiceCallFailure

/-! A rejected frame can stop after its reads or at one final request.
    Every launched child accounts for its whole subtree. A local refusal
    consumes an answer in the DSL and no observations in the EVM. -/
namespace FormalEVM.IR.Auto.ServiceAttempt
open World World.Execution
open DSL.Service (Answer Effect)
open ServiceRouteSource (Reads)
open ServicePaymentResult (Payments decode)
set_option maxRecDepth 16000

inductive Last (pool : Address) (base : List Observation) (req : DSL.Service.Invocation) :
    Answer → List Observation → Prop where
  | declined : Last pool base req (decode req .refused) base
  | child {q : Process} {j : State} {f : World.Frame} {a : Outcome}
      (prior : q.observations = base) (self : q.env.owner = pool) (rw : q.env.readOnly = false)
      (bound : Market.Request.Binds q req f)
      (ran : run j f = some a) (covered : Gate.Covered pool j f a) :
      Last pool base req (decode req a.exit)
        (base ++ (⟨.call req.amount,f,a.exit,a.gasLeft⟩ :: a.observed))

inductive Trace (pool : Address) : List Answer → List Effect → List Observation → Prop where
  | reads {rs tr os} (h : Reads pool rs tr os) : Trace pool rs tr os
  | stop {rs tr os paid calls obs logs req ans fin} (h : Reads pool rs tr os)
      (before : Payments pool os paid calls obs logs) (last : Last pool obs req ans fin) :
      Trace pool (rs ++ (paid ++ [ans])) (tr ++ (calls ++ [.call req ans])) fin

variable {pool : Address} {rs : List Answer} {tr : List Effect} {os base : List Observation}
  {req : DSL.Service.Invocation} {ans : Answer}

theorem Trace.blocked (h : Trace pool rs tr os) : ∀ o ∈ os, Gate.Blocked pool o := by
  cases h with
  | reads reads => exact reads.blocked
  | stop reads paid last =>
    obtain ⟨extra,eq,safe⟩ := paid.blocked
    cases last with
    | declined =>
      rw [eq]
      exact fun o mem => (List.mem_append.mp mem).elim (reads.blocked o) (safe o)
    | child _ _ _ _ _ covered =>
      rw [eq]
      exact fun o mem => (List.mem_append.mp mem).elim
        (fun m => (List.mem_append.mp m).elim (reads.blocked o) (safe o))
        (covered.observations _ o)

def Suffix (pool : Address) (base : List Observation) (rs : List Answer) (tr : List Effect)
    (os : List Observation) : Prop :=
  ∀ {pre reads}, Reads pool pre reads base → Trace pool (pre ++ rs) (reads ++ tr) os

theorem Last.suffix (last : Last pool base req ans os) :
    Suffix pool base [ans] [.call req ans] os :=
  fun reads => .stop reads (.nil []) last

theorem Last.after {middle logs} (last : Last pool middle req ans os)
    (paid : Payments pool base rs tr middle logs) :
    Suffix pool base (rs ++ [ans]) (tr ++ [.call req ans]) os :=
  fun reads => .stop reads paid last

variable {q fin : Process} {dst : Address} {ex : Exit} {launched : Bool}

theorem Last.transfer {r : Transfer.Request}
    (obs : ServiceCharge.Observed q dst r ex fin launched)
    (self : q.env.owner = pool) (rw : q.env.readOnly = false) :
    Last pool q.observations (Market.Request.write dst r) (decode (Market.Request.write dst r) ex)
      fin.observations := by
  subst pool
  cases launched
  · obtain ⟨rfl,eq⟩ := obs
    rw [eq]
    exact .declined
  obtain ⟨a,ran,rfl,bound,covered,eq⟩ := obs
  rw [eq]
  exact .child rfl rfl rw bound ran covered

theorem Last.payment {value : Nat} {data : EVM.Bytes}
    (obs : CallWord.Observed q dst value data ex fin launched)
    (bound : Market.Request.Binds q req (PeerCall.child q dst value data))
    (self : q.env.owner = pool) (rw : q.env.readOnly = false) (amount : req.amount = value) :
    Last pool q.observations req (decode req ex) fin.observations := by
  subst pool value
  cases launched
  · obtain ⟨rfl,eq⟩ := obs
    rw [eq]
    exact .declined
  obtain ⟨a,ran,rfl,covered,eq⟩ := obs
  rw [eq]
  exact .child rfl rfl rw bound ran covered

end FormalEVM.IR.Auto.ServiceAttempt
