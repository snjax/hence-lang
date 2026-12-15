import FormalEVM.IR.Auto.SelectDialogue
import FormalEVM.DSL.Fixed.CheckedMath
import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Peer

open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer
namespace TestFixedDialogue

interface Bank {
  view credit(address) : uint256
  external debit(address, uint256) : bool
}

contract Ledger (s, msg) {
  state bank : address
  view funds() : uint256 => readFrom s.bank Bank.credit(msg.sender)
  external use(n : uint256) : bool => do
    let balance ← readFrom s.bank Bank.credit(msg.sender)
    let rest ← checked (balance - n)
    insist (0 < rest) "empty"
    if n = 0 then unchanged s
    else
      requireTrue s.bank Bank.debit(msg.sender, rest)
      unchanged s
}

theorem classified : ∀ d ∈ Ledger.methods, Dialogue.Ordered d := by verify_dialogues Ledger.methods

def bankRead : Request := ⟨3,⟨"credit",[.scalar .address],[.scalar .uint],true⟩,[5]⟩
def debit : Request :=
  ⟨3,⟨"debit",[.scalar .address,.scalar .uint],[.scalar .bool],false⟩,[5,8]⟩
def flow := Ledger.methods[1].admit ⟨3⟩ ⟨5,6,7⟩ [2]

def path : Transcript := [(bankRead,.returned [10]), (debit,.returned [1])]
def bad : List Transcript :=
  [path.reverse, path.take 1, path ++ path, [(bankRead,.returned [9]),(debit,.returned [1])],
   [(bankRead,.returned [10]), (debit,.returned [0])], [(bankRead,.returned [10]),(debit,.reverted)],
   [(bankRead,.malformed), (debit,.returned [1])],
   [(bankRead,.returned [10]), ({debit with args := [5,9]}, .returned [1])]]

example : Dialogue.Shape flow path ⟨⟨3⟩,[1],[]⟩ :=
  ((show Dialogue.Ordered Ledger.methods[1] from
    classified _ (List.getElem_mem _)) _ _ _).ordered rfl

def succeeds (tr : Transcript) := match flow.replay tr with
  | some (.success _) => true
  | _ => false

example : ∀ tr ∈ bad, ∀ result, ¬Dialogue.Shape flow tr result := by
  have check : bad.all (fun tr => !succeeds tr) = true := by decide +kernel
  intro tr member result shape
  have rejected := List.all_eq_true.mp check tr member
  simp [succeeds, shape.replay] at rejected

-- The automatic classification cannot discard a failed call.
def ignores : Endpoint Nat := action "ignore" [] fun s _ =>
  Flow.call debit fun _ => unchanged s
#guard_msgs (drop info) in
#check_failure (show Dialogue.Ordered ignores from by unfold ignores; verify_dialogue)

open IR IR.Auto IR.Auto.Coverage IR.Auto.FrameProof EVM World.Execution

-- Ledger.use has a successful early exit and a successful debit. Exposing
-- either one without first analyzing the condition would be incorrect.
/-- error: multiple dialogue branches, use select_dialogue and split the conditional -/
#guard_msgs in
example {code : Bytes} {p : Bucket.Plan} {encode : Ledger.State → List Nat}
    {events : List Event} {gs : List (Group Ledger.State)}
    {j : State} {f : World.Frame} {s : Ledger.State} {tr : Transcript}
    (router : Complete code p encode events Ledger.methods gs)
    (selects : Hit f Ledger.methods[1])
    (steps : ∃ e ∈ Ledger.methods, Hit f e ∧ Allows f e ∧
      ∃ r, Dialogue.Shape (Remote.program e s j f) tr r) : True := by
  open_dialogue result, trace using router selects steps [Ledger.methods]
  exact True.intro

end TestFixedDialogue
