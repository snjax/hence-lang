import FormalEVM.World.GateWrites
import FormalEVM.World.GatedStorage

/-! Gas-parametric continuations for symbolic replay in an actual world frame.
    In particular a storage write has a charge and a separate stipend guard.
    A retreat discards the entire current journal, including transient writes. -/
namespace FormalEVM.IR.Auto.FrameProof
open World World.Execution
set_option maxHeartbeats 1200000

abbrev Post := Bool → State → Prop

def proc (f : Frame) (a : EVM.Frame) (j : State) (gas : Nat) : Process :=
  {env := {f with gas}, cpu := a, journal := j}

/-- Local writers return either no data or the canonical ABI acknowledgement.
Revert, exception and out-of-gas never return the acknowledgement. -/
def successBytes (ack : Bool) : EVM.Bytes :=
  if ack then EVM.write 32 1 else []

def result (entry t : State) (rev : Bool) (cost need gas : Nat) (ack : Bool := false) (denial : EVM.Bytes := []) : Option Outcome :=
  some (if gas < need then ⟨entry,.exception,0,[]⟩
        else ⟨t,if rev then .reverted denial else .returned (successBytes ack),gas-cost,[]⟩)

/-- A single symbolic path works for every amount of gas. The thresholds,
final journal and outcome do not depend on the gas supplied to that path. -/
def Suffix (entry : State) (f : Frame) (a : EVM.Frame) (j : State) (Q : Post) (ack : Bool := false) (denial : EVM.Bytes := []) :=
  ∃ cost need rev t, cost ≤ need ∧ Q rev t ∧
    ∀ gas, eval entry (proc f a j gas) = result entry t rev cost need gas ack denial

variable {entry j k : State} {f : Frame} {a b : EVM.Frame} {Q : Post}
    {cost guard : Nat} {ack : Bool} {denial : EVM.Bytes}

theorem Suffix.prefix (tail : Suffix entry f b k Q ack denial)
    (low : ∀ gas, gas < cost ∨ gas < guard →
      eval entry (proc f a j gas) = some ⟨entry,.exception,0,[]⟩)
    (paid : ∀ gas, cost ≤ gas → guard ≤ gas →
      eval entry (proc f a j gas) = eval entry (proc f b k (gas-cost))) :
    Suffix entry f a j Q ack denial := by
  obtain ⟨c,n,r,t,bound,h,run⟩ := tail
  refine ⟨cost+c,max guard (cost+n),r,t,by omega,h,?_⟩
  intro gas
  by_cases lo : gas < cost ∨ gas < guard
  · rw [low gas lo,result,ite_eq_left (by omega)]
  rw [paid gas (by omega) (by omega),run,result,result]
  by_cases short : gas-cost < n
  · rw [ite_eq_left short,ite_eq_left (by omega)]
  rw [ite_eq_right short,ite_eq_right (show ¬ gas < max guard (cost+n) by omega),Nat.sub_sub]

theorem Suffix.single (tail : Suffix entry f b k Q ack denial)
    (op : ∀ gas, step (proc f a j gas) = advance (proc f a j gas) cost guard b k)
    (pos : 0 < cost) (room : b.stack.length ≤ 1024) :
    Suffix entry f a j Q ack denial := by
  apply tail.prefix (cost := cost) (guard := guard)
  · intro g low
    have act := op g
    rw [advance,ite_eq_left (show (proc f a j g).env.gas < cost ∨
        (proc f a j g).env.gas < guard ∨ b.stack.length > 1024 from
        low.imp_right Or.inl)] at act
    exact halt act entry
  · intro g enough safe
    exact eval_advance (op g) pos enough safe room entry

theorem Suffix.straight (tail : Suffix entry f b k Q ack denial)
    (path : ∀ gas, Gate.Linear (proc f a j gas) cost (proc f b k (gas-cost))) :
    Suffix entry f a j Q ack denial := by
  apply tail.prefix (cost := cost) (guard := 0)
  · intro g low
    exact (path g).low (show g < cost by omega) entry
  · intro g enough _
    exact (path g).paid enough entry

theorem Suffix.localStep {s t : EVM.Storage.State}
    (tail : Suffix entry f b (patch j f.owner t) Q ack denial) (slot : project j f.owner = s)
    (op : EVM.Storage.step (j.ledger.code f.codeAt) (Pure.input f) (context j f) a s =
      .next cost guard b t) (pos : 0 < cost) (room : b.stack.length ≤ 1024) :
    Suffix entry f a j Q ack denial :=
  tail.single (fun _ => step_local slot op) pos room

theorem Suffix.pure (tail : Suffix entry f b j Q ack denial)
    (path : EVM.Path (j.ledger.code f.codeAt) (Pure.input f) a cost b) :
    Suffix entry f a j Q ack denial :=
  tail.straight (cost := cost) (fun _ => Gate.Linear.pure path)

theorem terminal {r : Bool}
    (op : EVM.step (j.ledger.code f.codeAt) (Pure.input f) a = .halt 0 r (if r then denial else successBytes ack))
    (h : Q r (if r then entry else j)) : Suffix entry f a j Q ack denial := by
  refine ⟨0,0,r,_,Nat.le_refl _,h,?_⟩
  intro gas
  have done := halt (halt_pure (p := proc f a j gas) op (Nat.zero_le _)) entry
  cases r <;> exact done

end FormalEVM.IR.Auto.FrameProof
