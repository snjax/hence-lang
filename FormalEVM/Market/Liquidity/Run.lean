import FormalEVM.Market.Liquidity.Calls
import FormalEVM.Market.Liquidity.Open
import FormalEVM.Market.Liquidity.Read
import FormalEVM.Market.Request
import FormalEVM.Market.Dispatch
import FormalEVM.Market.Done

/-! A compositional receipt. Observations include the complete child tree,
    also for a child whose parent eventually reverts. Refusal by the EVM
    before entering a call consumes an answer but produces no child frame. -/
namespace FormalEVM.Market.Liquidity
open World World.Execution
open DSL.Service (Effect Answer)
open DSL.Exchange.Full.Liquidity (Verdict Trace)
set_option maxRecDepth 20000
set_option maxHeartbeats 400000

abbrev Model := List Answer → Verdict

structure Origin where
  entry : State
  pool : Address
  scope : LP.Scope
  source : DSL.State

def decode (request : DSL.Service.Invocation) (ex : Exit) : Answer :=
  match request with
  | .abi _ _ sig .. => .abi (Wire.decode sig.output ex).reply
  | .send .. => Exchange.Payment.reply ex

def kind (request : DSL.Service.Invocation) : Kind :=
  if request.static false then .staticCall else .call request.amount

def Bound (o : Origin) (p : Process) (call : DSL.Service.Invocation) (f : Frame) : Prop :=
  p.env.owner = o.pool ∧ p.env.readOnly = false ∧ Request.Binds p call f

inductive Observed (o : Origin) (call : DSL.Service.Invocation) : Answer → List Observation → Prop where
  | launched {p : Process} {f : Frame} {entry : State} {a : Outcome}
      (bound : Bound o p call f) (ran : run entry f = some a) :
      Observed o call (decode call a.exit) (⟨kind call,f,a.exit,a.gasLeft⟩ :: a.observed)
  | refused {p : Process} {f : Frame} (bound : Bound o p call f)
      (denied : Send.denied p call.amount) :
      Observed o call (decode call .exception) []

inductive Seen (o : Origin) : List Answer → Trace → List Observation → Prop where
  | nil : Seen o [] [] []
  | cons {c r os rs tr xs} (head : Observed o c r os) (tail : Seen o rs tr xs) :
      Seen o (r::rs) (.call c r::tr) (os++xs)

def Unsupported (o : Origin) : Prop :=
  ∃ p f c entry, Bound o p c f ∧ run entry f = none

def encodedLog (pool : Address) (name : String) (a b c : Nat) : EVM.Storage.Log :=
  if name = "Transfer" then ⟨pool.val,[LP.topic name,a,b],EVM.write 32 c⟩
  else ⟨pool.val,[EVM.keccak (name ++ "(address,uint256,uint256)").toUTF8.toList,a,b,c],[]⟩

def Pairs (pool : Address) (events : Trace) (logs : List EVM.Storage.Log) : Prop :=
  ∃ preceding name a b c x y z,
    events = [.log name [a,b,c],.log "Transfer" [x,y,z]] ∧
    logs = preceding ++ [encodedLog pool name a b c, encodedLog pool "Transfer" x y z]

def Agrees (o : Origin) (r : DSL.Service.Return) (t : DSL.State) (events : Trace)
    (a : Outcome) : Prop :=
  match r with
  | .failure why => a.pending = o.entry ∧ t = o.source ∧ events = [] ∧
      ((why = .empty ∧ a.exit = .reverted []) ∨
       (why = .staticViolation ∧ a.exit = .exception ∧ a.gasLeft = 0))
  | .success ns =>
      a.exit = .returned (ns.flatMap (EVM.write 32)) ∧
      DSL.Exchange.Valid t ∧ Exchange.Represents o.scope (project a.pending o.pool) t ∧
      a.pending.ledger.state.transient o.pool 0 = 0 ∧ Pairs o.pool events a.pending.ledger.state.logs

def Receipt (o : Origin) (before : List Observation) (tr : Trace) (model : Model)
    (a : Outcome) : Prop :=
  ∃ rs calls obs r t events,
    Seen o rs calls obs ∧ a.observed = before ++ obs ∧
    model rs = some (⟨r,tr ++ calls ++ events⟩,t) ∧ Agrees o r t events a

def Handles (o : Origin) (before : List Observation) (tr : Trace) (model : Model) :
    Option Outcome → Prop
  | none => Unsupported o
  | some a => (a.pending = o.entry ∧ a.exit = .exception ∧ a.gasLeft = 0) ∨ Receipt o before tr model a

def Checks (o : Origin) (p : Process) (tr : Trace) (model : Model) : Prop :=
  Handles o p.observations tr model (eval o.entry p)

variable {o : Origin} {tr : Trace} {p q : Process} {m n : Model} {obs : List Observation}
  {xs : List Observation} {gas : Nat} {a : Option Outcome} {c : DSL.Service.Invocation} {r : Answer}

theorem Handles.fault : Handles o obs tr m (some ⟨o.entry,.exception,0,xs⟩) :=
  Or.inl ⟨rfl,rfl,rfl⟩

theorem Handles.missing {f : Frame} {j : State} (bound : Bound o p c f) (ran : run j f = none) :
    Handles o obs tr m none := ⟨p,f,c,j,bound,ran⟩

theorem Handles.revert (stop : m [] = some (⟨.failure .empty,tr⟩,o.source)) :
    Handles o obs tr m (some ⟨o.entry,.reverted [],gas,obs⟩) :=
  Or.inr ⟨[],[],[],.failure .empty,o.source,[],.nil,by simp,by simpa using stop,
    rfl,rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩

theorem Handles.rejected (stop : m [] = some (⟨.failure .empty,tr⟩,o.source)) :
    Handles o p.observations tr m (Gate.rejected o.entry p gas) := by
  unfold Gate.rejected; split
  · exact .fault
  · exact .revert stop

theorem Handles.head (h : Observed o c r xs) (step : ∀ rs, m (r::rs) = n rs)
    (tail : Handles o (obs ++ xs) (tr ++ [.call c r]) n a) :
    Handles o obs tr m a := by
  cases a with
  | none => exact tail
  | some out =>
    rcases tail with fault|⟨rs,cs,os,res,t,events,seen,observed,model,agree⟩
    · exact Or.inl fault
    refine Or.inr ⟨r::rs,.call c r::cs,xs++os,res,t,events,.cons h seen,?_,?_,agree⟩
    · rw [observed,List.append_assoc]
    · rw [step,model]; simp only [List.append_assoc,List.cons_append,List.nil_append]

theorem Checks.advance (path : Gate.Linear p gas q) (same : q.observations = p.observations)
    (next : Checks o q tr m) : Checks o p tr m := by
  unfold Checks at *
  by_cases h : p.env.gas < gas
  · rw [path.low h]; exact .fault
  rw [path.paid (Nat.le_of_not_lt h),←same]
  exact next

theorem Checks.store {s : DSL.State} {b : Bill} {cpu : EVM.Frame} {st : EVM.Storage.State}
    (h : Commit p o.scope s b cpu st)
    (next : Checks o (applyStorage p b.used cpu st) tr m) : Checks o p tr m := by
  unfold Checks; rw [h.eval]; split
  · exact .fault
  · exact next

end FormalEVM.Market.Liquidity
