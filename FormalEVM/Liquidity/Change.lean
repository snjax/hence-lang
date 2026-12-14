import FormalEVM.Liquidity.Entry
import FormalEVM.Liquidity.Layout
import FormalEVM.DSL.Examples.LiquidityTotal
import FormalEVM.World.StraightStorage

namespace FormalEVM.Liquidity.Change
open World World.Execution World.Calls DSL.Examples.Liquidity

inductive Side where
  | provide | remove
  deriving DecidableEq, Repr

def methodOf : Side → Method
  | .provide => .provide
  | .remove => .remove

def units (f : Frame) := arg (Pure.input f) 4

def amount (d : Side) (f : Frame) (s : DSL.State) (reserve : Nat) :=
  match d with
  | .provide => charge reserve (units f) (S s)
  | .remove => payout reserve (units f) (S s)

def Allowed (d : Side) (f : Frame) (s : DSL.State) : Prop :=
  match d with
  | .provide =>
    0 < S s ∧ 0 < units f ∧ units f ≤ 10^36 - S s ∧ f.sender.val ≠ 0 ∧ f.sender.val ≠ 256 ∧
    charge (X s) (units f) (S s) ≤ arg (Pure.input f) 36 ∧
    charge (Y s) (units f) (S s) ≤ arg (Pure.input f) 68
  | .remove =>
    0 < units f ∧ units f ≤ U s f.sender.val ∧ f.sender.val ≠ 0 ∧ f.sender.val ≠ 256 ∧
    arg (Pure.input f) 36 ≤ payout (X s) (units f) (S s) ∧
    arg (Pure.input f) 68 ≤ payout (Y s) (units f) (S s) ∧
    0 < payout (X s) (units f) (S s) + payout (Y s) (units f) (S s)

instance (d : Side) (f : Frame) (s : DSL.State) : Decidable (Allowed d f s) := by
  cases d <;> unfold Allowed <;> infer_instance

def target (d : Side) (f : Frame) (s : DSL.State) : EVM.Frame :=
  let b := amount d f s (Y s)
  let a := amount d f s (X s)
  let xy := V1.packedReserves (X s) (Y s)
  match d with
  | .provide => ⟨1044,[0,1,b,a,xy,S s],[]⟩
  | .remove => ⟨1290,[0,1,b,a,xy,S s,U s f.sender.val],[]⟩

def warmed (d : Side) (f : Frame) (st : EVM.Storage.State) :=
  let start := match d with
    | .provide => st
    | .remove => st.touch (slotOf f.sender.val)
  (start.touch 1).touch 0

def bodyCost (d : Side) (f : Frame) (st : EVM.Storage.State) :=
  let k := slotOf f.sender.val
  match d with
  | .provide =>
    11 + 4 + EVM.Storage.sloadCost (st.warm 1) + 31 + 31 + 7 + 2 + 19 +
    2 + EVM.Storage.sloadCost ((st.touch 1).warm 0) + 74 + 68 + 5
  | .remove =>
    11 + 20 + 2 + 19 + 8 + EVM.Storage.sloadCost (st.warm k) + 25 +
    3 + EVM.Storage.sloadCost ((st.touch k).warm 1) +
    2 + EVM.Storage.sloadCost (((st.touch k).touch 1).warm 0) + 59 + 68 + 5

def cost (d : Side) (j : State) (f : Frame) :=
  entryCost (methodOf d) + bodyCost d f (project j f.owner)

def prepared (d : Side) (j : State) (f : Frame) (s : DSL.State) :=
  point (patch j f.owner (warmed d f (project j f.owner))) f (cost d j f) (target d f s)

theorem prepared_gas (d : Side) (j : State) (f : Frame) (s : DSL.State) :
    (prepared d j f s).env.gas = f.gas - cost d j f := rfl

theorem prepared_cpu (d : Side) (j : State) (f : Frame) (s : DSL.State) :
    (prepared d j f s).cpu = target d f s := rfl

end FormalEVM.Liquidity.Change
