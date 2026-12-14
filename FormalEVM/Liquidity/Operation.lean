import FormalEVM.Liquidity.CommitBridge
import FormalEVM.Liquidity.CommitLive

namespace FormalEVM.Liquidity.Commit
open World World.Execution DSL.Examples.Liquidity
open DSL.Examples.V1 (Direction)
open V1.Commit (publish reply tradeStart)
open EVM.Storage (Log Meter)

inductive Operation where
  | seed (a b : Nat)
  | provide (t : Nat)
  | remove (t : Nat)
  | trade (d : Direction) (buy : Bool) (dx dy : Nat)

/-- Reconstruct the event from the indexed flags of the DSL declaration.
    Only static word fields occur in this contract. -/
def encode (self : Nat) (schema : DSL.Event) (values : List Nat) : Log :=
  let name := schema.name ++ "(" ++ String.intercalate "," (schema.inputs.map DSL.Ty.abi) ++ ")"
  let fields := schema.indexed.zip values
  let topics := fields.filterMap fun (indexed,v) => if indexed then some v else none
  let payload := fields.flatMap fun (indexed,v) => if indexed then [] else EVM.write 32 v
  ⟨self,EVM.keccak name.toUTF8.toList :: topics,payload⟩

def Emits (self : Nat) (log : String × List Nat) (event : Log) : Prop :=
  ∃ schema ∈ DSL.Examples.Liquidity.events,
    schema.name = log.1 ∧ schema.inputs.length = log.2.length ∧
    schema.indexed.length = log.2.length ∧
    (schema.inputs.zip log.2).all (fun (t,v) => t.fits v) = true ∧
    event = encode self schema log.2

namespace Operation

def post (o : Operation) (s : DSL.State) (lp : Nat) : DSL.State := match o with
  | .seed a b => DSL.Examples.Liquidity.seed s lp a b
  | .provide t => DSL.Examples.Liquidity.provide s lp t
  | .remove t => DSL.Examples.Liquidity.remove s lp t
  | .trade d _ dx dy => d.update s dx dy

def answer : Operation → EVM.Bytes
  | .trade _ buy dx dy => reply buy dx dy
  | _ => []

def log (o : Operation) (s : DSL.State) (lp : Nat) : String × List Nat := match o with
  | .seed a b => ("Seed",[lp,a,b])
  | .provide t => ("Provided",[lp,t,charge (X s) t (S s),charge (Y s) t (S s)])
  | .remove t => ("Removed",[lp,t,payout (X s) t (S s),payout (Y s) t (S s)])
  | .trade d _ dx dy => ("Swap",[lp,d.inAsset,dx,dy])

def event (o : Operation) (s : DSL.State) (self lp : Nat) : Log := match o with
  | .seed a b => V1.seedLog self lp a b
  | .provide t => provideLog self lp t (charge (X s) t (S s)) (charge (Y s) t (S s))
  | .remove t => removeLog self lp t (payout (X s) t (S s)) (payout (Y s) t (S s))
  | .trade d _ dx dy => V1.swapLog self lp d.inAsset dx dy

def start (o : Operation) (s : DSL.State) (e : EVM.Storage.Env) : EVM.Frame := match o with
  | .seed _ b => ⟨869,[],EVM.write 32 1 ++ EVM.write 32 e.caller ++
      EVM.write 32 256 ++ EVM.write 32 b⟩
  | .provide t => provideStart e (X s) (Y s) (S s) (charge (X s) t (S s)) (charge (Y s) t (S s))
  | .remove t => removeStart e (X s) (Y s) (S s) (payout (X s) t (S s)) (payout (Y s) t (S s))
      (U s e.caller)
  | .trade d buy dx dy => tradeStart e d buy (s d.input) (s d.output) dx dy

def Valid (o : Operation) (s : DSL.State) (f : Frame) : Prop := match o with
  | .seed a b => arg (Pure.input f) 4 = a ∧ arg (Pure.input f) 36 = b ∧
      a < 2^128 ∧ b < 2^128
  | .provide t => arg (Pure.input f) 4 = t ∧ X s + charge (X s) t (S s) < 2^128 ∧
      Y s + charge (Y s) t (S s) < 2^128 ∧ S s + t < EVM.modulus ∧ U s f.sender.val ≤ S s
  | .remove t => arg (Pure.input f) 4 = t ∧ X s < 2^128 ∧ Y s < 2^128 ∧
      t ≤ U s f.sender.val ∧ U s f.sender.val ≤ S s ∧ S s < EVM.modulus
  | .trade d _ dx dy => s d.input + dx < 2^128 ∧ dy ≤ s d.output ∧ s d.output < 2^128

def meter (o : Operation) (s : DSL.State) (p : Process) : Meter :=
  let e := context p.journal p.env
  let st := project p.journal p.env.owner
  match o with
  | .seed a b => (seedFee e st a b).seq (.fixed 100)
  | .provide t => (provideFee e st (X s) (Y s) (S s)
      (charge (X s) t (S s)) (charge (Y s) t (S s)) t).seq (.fixed 100)
  | .remove t => (removeFee e st (X s) (Y s) (S s)
      (payout (X s) t (S s)) (payout (Y s) t (S s)) (U s e.caller) t).seq (.fixed 100)
  | .trade d _ dx dy => (V1.Commit.tradeFee e st d (s d.input) (s d.output) dx dy).seq (.fixed 118)

def stored (o : Operation) (s : DSL.State) (p : Process) : EVM.Storage.State :=
  let e := context p.journal p.env
  let st := project p.journal p.env.owner
  match o with
  | .seed a b => seeded e st a b
  | .provide t => provided e st (X s) (Y s) (S s)
      (charge (X s) t (S s)) (charge (Y s) t (S s)) t
  | .remove t => removed e st (X s) (Y s) (S s)
      (payout (X s) t (S s)) (payout (Y s) t (S s)) (U s e.caller) t
  | .trade d _ dx dy => V1.Commit.traded e st d (s d.input) (s d.output) dx dy

structure Receipt (o : Operation) (s : DSL.State) (p : Process) (out : Outcome) : Prop where
  returned : out.exit = .returned o.answer
  funded : (o.meter s p).need ≤ p.env.gas
  gas : out.gasLeft = p.env.gas - (o.meter s p).cost
  observed : out.observed = p.observations
  exactPatch : out.pending = publish p (o.stored s p)
  model : Represents (project out.pending p.env.owner) (o.post s p.env.sender.val)
  free : out.pending.ledger.state.transient p.env.owner 0 = 0
  events : out.pending.ledger.state.logs = p.journal.ledger.state.logs ++
    [o.event s p.env.owner.val p.env.sender.val]
  schema : Emits p.env.owner.val (o.log s p.env.sender.val) (o.event s p.env.owner.val p.env.sender.val)

end Operation
end FormalEVM.Liquidity.Commit
