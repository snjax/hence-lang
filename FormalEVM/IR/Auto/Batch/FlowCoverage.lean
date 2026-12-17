import FormalEVM.IR.Auto.Batch.PairFlow
import FormalEVM.IR.Auto.Batch.RoleInventory

/-! A complete list of economic rules for the sequence methods of a Fixed
    certificate. The bytecode coverage proof fixes the groups. Only entries
    actually proved as sequences consume a rule, in group order. -/
namespace FormalEVM.IR.Auto.Batch.PairHistory
open DSL.Fixed FrameProof Timed

inductive FlowRule (σ : Type) where
  | exchange (x y : σ → Nat) (fee scale : Nat)
  | seed (x y : σ → Nat) (book : σ → Nat → Nat) (supply : σ → Nat)
  | shares (side : LiquiditySide) (x y : σ → Nat) (book : σ → Nat → Nat) (supply : σ → Nat)
  | inventory (x y lp supply : σ → Nat)
  | liquidity (side : LiquiditySide) (x y lp supply : σ → Nat)

variable {σ : Type}

def FlowRule.law : FlowRule σ → σ → World.Frame → Transcript → σ → Prop
  | .exchange x y fee scale => ExchangeFlow x y fee scale
  | .seed x y b s => SeedFlow x y b s
  | .shares side x y b s => SharesFlow side x y b s
  | .inventory x y lp s => InventoryFlow x y lp s
  | .liquidity side x y lp s => LiquidityFlow side x y lp s

def sequenceIds (gs : List (Coverage.Group σ)) : List Nat :=
  gs.flatMap fun g => match g.mode with
    | .sequence _ => g.indices
    | _ => []

/-- An invalid index, an extra rule or an omitted rule fails the check.
    Each successful match carries the DSL property and the corresponding
    receipt property from the same certified execution. -/
def Flows (ds : List (Endpoint σ)) (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) :
    List Nat → List (Header × FlowRule σ) → Prop
  | [], [] => True
  | i :: is, (h,r) :: rest =>
    (∃ d, ds[i]? = some d ∧ Flow ds slots pairs d h r.law) ∧ Flows ds slots pairs is rest
  | _, _ => False

def CompleteFlows (ds : List (Endpoint σ)) (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (gs : List (Coverage.Group σ)) (rules : List (Header × FlowRule σ)) :=
  Flows ds slots pairs (sequenceIds gs) rules

end FormalEVM.IR.Auto.Batch.PairHistory
