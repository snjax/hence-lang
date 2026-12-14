import FormalEVM.Market.Exact
import FormalEVM.Market.FindReturn

namespace FormalEVM.Market.Exact
open World World.Execution Exchange
set_option maxRecDepth 32000
set_option maxHeartbeats 650000

def afterFind (p : Process) (target asset : Address) (ret : Nat) (xs : List Nat)
    (a : Outcome) (x : Nat) : Process :=
  let q := Find.ready p asset ret xs
  Gate.back (StaticRead.finish q target (Factory.query asset) (ret::xs) a) ret (x::xs) 65

/-- The ABI permits any address, including zero. Its suitability for the
    next action is checked by the continuation, not by the registry call. -/
def registry (j : State) (p : Process) (target asset : Address) (ret : Nat) (xs : List Nat)
    (k : Process → Nat → Option Outcome) : Option Outcome :=
  let q := Find.ready p asset ret xs
  low j p (Find.fee p) <|
    if q.env.gas < StaticRead.fee q target then some ⟨j,.exception,0,q.observations⟩
    else if q.journal.depth+1 > 1024 then
      Gate.rejected j (StaticRead.declined q target (ret::xs)) 32
    else (run (StaticRead.entry q target) (StaticRead.child q target (Factory.query asset))).bind
      fun a =>
        let fin := StaticRead.finish q target (Factory.query asset) (ret::xs) a
        match Wire.decode .address a.exit with
        | .value x => low j fin 65 (k (afterFind p target asset ret xs a x) x)
        | _ => Gate.rejected j fin (StaticRead.addressCost a.exit)

variable {p : Process} {asset target : Address} {ret : Nat} {xs : List Nat}

theorem find (img : image p = code) (pc : p.cpu.pc = 1445)
    (stack : p.cpu.stack = asset.val::ret::xs)
    (factory : (project p.journal p.env.owner).current Find.slot = target.val)
    (width : xs.length ≤ 1017) (valid : ret ∈ EVM.jumpdests code)
    (j : State) (k : Process → Nat → Option Outcome)
    (cont : ∀ a x, run (StaticRead.entry (Find.ready p asset ret xs) target)
      (StaticRead.child (Find.ready p asset ret xs) target (Factory.query asset)) = some a →
      Wire.decode .address a.exit = .value x →
      let q := afterFind p target asset ret xs a x
      eval j q = k q x) :
    eval j p = registry j p target asset ret xs k := by
  rw [Find.checked img pc stack factory width valid j]
  unfold Find.invoke registry low
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  apply bind
  intro a ran
  dsimp only [Find.settle,StaticRead.answer]
  cases dec : Wire.decode .address a.exit with
  | value x => exact congrArg (low j _ 65) (cont a x ran dec)
  | _ => rfl

end FormalEVM.Market.Exact
