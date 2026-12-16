import FormalEVM.IR.Auto.Batch.PairScopedProvider
import FormalEVM.DSL.Fixed.Balances

open FormalEVM EVM DSL.Fixed DSL.Fixed.Concise IR IR.Auto Batch Timed FrameProof World.Execution
set_option linter.unusedVariables false

contract Provider (s, msg) {
  state grants : Nat[address,address]
  external approve(spender : address, n : uint256) =>
    update s { grants[msg.sender,spender] = n }
}

namespace Provider

def approval (spender : Nat) : PairScope.Request :=
  ⟨41,0,write 4 0x095ea7b3 ++ payload [spender,100]⟩

-- Spender 43 was approved before client activation. Only 42 is visited later.
def inputs := [approval 42, approval 43]
def frame := (PairScope.probe (approval 42)).frame
def visits (v : Calls.Visit) := [[{v with frame := frame}]]
def keys := PairScope.collect methods [] [0] (inputs.map PairScope.probe)
#guard keys == [(41,42),(41,43)]

example : PairScope.VisitScope methods [] [0] inputs := by
  apply PairScope.visits
  native_decide

-- The original unscoped provider observes only the child's cell.
example (v : Calls.Visit) :
    PairHistory.visitedKeys methods [] [0] (visits v) (fun _ => []) 0 = [(41,42)] := by
  simp only [PairHistory.visitedKeys, visits, List.flatMap_cons, List.flatMap_nil,
    List.nil_append, List.append_nil]
  native_decide

example (v : Calls.Visit) :
    PairScope.scope (PairHistory.visitedKeys methods [] [0] (visits v) (fun _ => keys) 0) 41 43 := by
  have ok : PairScope.Selected methods [] [0] inputs (visits v) 0 := by
    simp only [PairScope.Selected, visits, List.forall_mem_singleton]
    intro _
    unfold PairScope.Within
    native_decide
  unfold keys
  rw [Asset.selectedScope ok]
  unfold PairScope.scope
  native_decide

example (v : Calls.Visit) :
    ¬PairScope.Selected methods [] [0] [approval 43] (visits v) 0 := by
  simp only [PairScope.Selected, visits, List.forall_mem_singleton]
  intro h
  have bad : ¬ PairScope.Within methods [] [0] [approval 43] frame := by
    unfold PairScope.Within
    native_decide
  exact bad (h rfl)

-- Setup requires an origin on the entire checked domain with no separate
-- assumption about uniqueness of the physical slots.
example (boot code : Bytes) (base : Nat) (client : World.Address) (j : World.Execution.State)
    (chunks : List (List Calls.Visit)) :
    (Asset.scopedProvider boot code methods [] [0] base inputs).setup client j chunks ↔
      ∀ x, Calls.reached chunks x → j.ledger.code x = code →
        PairScope.Selected methods [] [0] inputs chunks x ∧
        PairHistory.Origin boot methods [] [0] client j x (PairScope.scope keys) := Iff.rfl

end Provider
