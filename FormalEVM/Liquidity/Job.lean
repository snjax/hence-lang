import FormalEVM.Liquidity.Change
import FormalEVM.Liquidity.System
import FormalEVM.Liquidity.Operation
import FormalEVM.Liquidity.SeedEntry
import FormalEVM.Liquidity.QuoteEntry
import FormalEVM.Liquidity.View
import FormalEVM.Liquidity.Children
import FormalEVM.Liquidity.Unchanged
import FormalEVM.Liquidity.Live
import FormalEVM.V1.Request

namespace FormalEVM.Liquidity
open World World.Execution DSL.Examples.Liquidity
open DSL.Examples.V1 (Direction replies exactIn exactOut)
open FormalEVM.V1 (amount limit amount_lt limit_lt dx dy exchange packedReserves)
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

def message (m : Method) (f : Frame) (s : DSL.State) : DSL.Context :=
  {sender := f.sender.val, args := arguments (Pure.input f) m, read := s, static := f.readOnly}

def Admits (m : Method) (f : Frame) (s : DSL.State) :=
  DSL.Examples.Liquidity.admits (method m).name (message m f s)

/-- The seven entry points involving two transfers and one pool log. -/
inductive Job where
  | seed
  | provide
  | remove
  | trade (d : Direction) (buy : Bool)

theorem Bounds.reserves {s : DSL.State} (h : Bounds s) (d : Direction) :
    s d.input ≤ 10^24 ∧ s d.output ≤ 10^24 := by
  cases d
  · exact ⟨h.a,h.b⟩
  · exact ⟨h.b,h.a⟩

namespace Job

def front {α : Type} (t : Job) (a b : α) :=
  match t with
  | .trade .bToA _ => b
  | _ => a

def back {α : Type} (t : Job) (a b : α) := t.front b a

def api : Job → Method
  | .seed => .seed
  | .provide => .provide
  | .remove => .remove
  | .trade d buy => Quote.trade d buy

def order (t : Job) (f : Frame) (s : DSL.State) : Order := match t with
  | .seed => .seed
  | .provide => .provide (charge (X s) (amount f) (S s)) (charge (Y s) (amount f) (S s))
      (packedReserves (X s) (Y s)) (S s)
  | .remove => .remove (payout (X s) (amount f) (S s)) (payout (Y s) (amount f) (S s))
      (packedReserves (X s) (Y s)) (S s) (U s f.sender.val)
  | .trade d buy => .trade (dx d buy f s) (dy d buy f s) (s d.input) (s d.output) d.inAsset buy.toNat

def plan (t : Job) (f : Frame) (s : DSL.State) := match t with
  | .seed => seedPlan f.sender.val (amount f) (limit f)
  | .provide => adding s f.sender.val (amount f)
  | .remove => exiting s f.sender.val (amount f)
  | .trade d buy => exchange d buy f s

def post (t : Job) (f : Frame) (s : DSL.State) := match t with
  | .seed => DSL.Examples.Liquidity.seed s f.sender.val (amount f) (limit f)
  | .provide => DSL.Examples.Liquidity.provide s f.sender.val (amount f)
  | .remove => DSL.Examples.Liquidity.remove s f.sender.val (amount f)
  | .trade d buy => d.update s (dx d buy f s) (dy d buy f s)

def answer (t : Job) (f : Frame) (s : DSL.State) : EVM.Bytes := match t with
  | .trade d buy => V1.Commit.reply buy (dx d buy f s) (dy d buy f s)
  | _ => []

variable {t : Job} {f : Frame} {s : DSL.State}

theorem valid (t : Job) (f : Frame) (s : DSL.State) : (t.order f s).valid := by
  cases t with
  | seed | provide | remove => trivial
  | trade d _ => cases d; exact Or.inl rfl; exact Or.inr rfl

def Matches (t : Job) (f : Frame) (s : DSL.State) :=
  Success s f.sender.val (method t.api).name (arguments (Pure.input f) t.api)
    false replies (t.plan f s) (t.post f s)

def allowed (t : Job) (f : Frame) (s : DSL.State) : Prop := match t with
  | .seed => Seed.Allowed f s
  | .provide => Change.Allowed .provide f s
  | .remove => Change.Allowed .remove f s
  | .trade d buy => Quote.Allowed f buy (s d.input) (s d.output)

def operation (t : Job) (f : Frame) (s : DSL.State) : Commit.Operation := match t with
  | .seed => .seed (amount f) (limit f)
  | .provide => .provide (amount f)
  | .remove => .remove (amount f)
  | .trade d buy => .trade d buy (dx d buy f s) (dy d buy f s)

end Job
end FormalEVM.Liquidity
