import FormalEVM.Market.Liquidity.Locked
import FormalEVM.Market.Direct.Receipt

/-! Use the same observed child trees as liquidity operations. A direct trade
    has exactly one local purchase log and cannot change any LP rights. -/
namespace FormalEVM.Market.Direct
open World World.Execution
open Liquidity (Model Origin Live Prepared Answered invokeToken Bound Observed Seen Unsupported encodedLog)
open DSL.Service (Answer)
open DSL.Exchange.Full.Liquidity (Trace)

def Purchase (pool : Address) (events : Trace) (logs : List EVM.Storage.Log) : Prop :=
  ∃ preceding name caller sold bought,
    events = [.log name [caller,sold,bought]] ∧
    (name = "TokenPurchase" ∨ name = "EthPurchase") ∧
    logs = preceding ++ [encodedLog pool name caller sold bought]

def Agrees (o : Origin) (r : DSL.Service.Return) (t : DSL.State) (events : Trace)
    (a : Outcome) : Prop :=
  match r with
  | .failure why => a.pending = o.entry ∧ t = o.source ∧ events = [] ∧
      ((why = .empty ∧ a.exit = .reverted []) ∨
       (why = .staticViolation ∧ a.exit = .exception ∧ a.gasLeft = 0))
  | .success ns =>
      a.exit = .returned (ns.flatMap (EVM.write 32)) ∧
      t = o.source ∧ DSL.Exchange.Valid t ∧ Exchange.Represents o.scope (project a.pending o.pool) t ∧
      a.pending.ledger.state.transient o.pool 0 = 0 ∧ Purchase o.pool events a.pending.ledger.state.logs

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

variable {asset : Address} {ret : Nat} {tail : List Nat}
theorem Handles.answered {a : Option Outcome} {answer : Answer} {model : Model} (seen : Observed o c answer xs)
    (same : q.observations = obs ++ xs)
    (next : Handles o q.observations (tr ++ [.call c answer]) (fun rs => model (answer::rs)) a) :
    Handles o obs tr model a := by
  rw [same] at next
  exact .head seen (fun _ => rfl) next

theorem Checks.token {model : Model} {r : Transfer.Request} (h : Prepared p asset r ret tail)
    (self : p.env.owner = o.pool) (rw : p.env.readOnly = false) (fit : r.amount < 2^256)
    (fail : ∀ ex, Wire.decode .bool ex ≠ .value 1 →
      let ans : Answer := .abi (Wire.decode .bool ex).reply
      model [ans] = some (⟨.failure .empty,tr ++ [.call (Request.write asset r) ans]⟩,o.source))
    (next : ∀ a, Answered p asset r ret tail a → Wire.decode .bool a.exit = .value 1 →
      Checks o (Token.resumed p asset r ret tail a)
        (tr ++ [.call (Request.write asset r) (.abi (.returned 1))])
        (fun rs => model (.abi (.returned 1)::rs))) :
    Checks o p tr model := by
  let q := Token.ready p asset r ret tail
  have bound : Bound o p (Request.write asset r) (Transfer.child q asset r) :=
    ⟨self,rw,Request.token p asset fit ret tail⟩
  unfold Checks
  rw [h.eval]
  unfold invokeToken
  dsimp only
  split
  · exact .fault
  split
  · exact .fault
  split
  · rename_i depth
    have seen : Observed o (Request.write asset r) (.abi .reverted) [] := by
      have h := Observed.refused bound (.inl depth)
      cases r <;> exact h
    apply Handles.answered (q:=Transfer.declined q asset r (ret::tail)) seen (List.append_nil _).symm
    exact .rejected (fail .exception (by decide))
  cases ran : run (Transfer.entry (Token.ready p asset r ret tail) asset)
      (Transfer.child (Token.ready p asset r ret tail) asset r) with
  | none => exact .missing bound ran
  | some a =>
    let fin := Transfer.finish q asset r (ret::tail) a
    have seen : Observed o (Request.write asset r) (.abi (Wire.decode .bool a.exit).reply)
        (⟨.call 0,Transfer.child q asset r,a.exit,a.gasLeft⟩ :: a.observed) := by
      have h := Observed.launched bound ran
      unfold q at *
      cases r <;> exact h
    apply Handles.answered (q:=fin) seen rfl
    simp only [Option.bind_some,Gate.settle]
    by_cases ok : Wire.decode .bool a.exit = .value 1
    · rw [ok,ite_eq_left (by decide)]
      split
      · exact .fault
      exact next a ran ok
    rw [ite_eq_right (by simpa using ok)]
    exact .rejected (fail a.exit ok)


end FormalEVM.Market.Direct
