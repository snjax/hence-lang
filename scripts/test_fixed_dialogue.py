"""Check the complete symbolic transcript extracted from the example sources."""
from pathlib import Path
from tempfile import TemporaryDirectory
from textwrap import indent

import lake_build

ROOT = lake_build.ROOT

# These are the expected results of the tactic, checked by Lean itself.
# Every read has its own witness, including reads of the same key.
DEFINITIONS = """
open IR IR.Auto IR.Auto.Coverage IR.Auto.FrameProof EVM World.Execution
def balance (coin who amount : Nat) : Request × Reply :=
  (⟨coin,⟨"balanceOf",[.scalar .address],[.scalar .uint],true⟩,[who]⟩, .returned [amount])
def collect (coin owner dst amount : Nat) : Request × Reply :=
  (⟨coin,⟨"transferFrom",[.scalar .address,.scalar .address,.scalar .uint],
      [.scalar .bool],false⟩,[owner,dst,amount]⟩, .returned [1])
def pay (coin dst amount : Nat) : Request × Reply :=
  (⟨coin,⟨"transfer",[.scalar .address,.scalar .uint],[.scalar .bool],false⟩,
      [dst,amount]⟩, .returned [1])
"""

MARKET = """
  let ctx := Surface.message j f
  ∃ first, first < 2^256 ∧ 0 < first ∧ ∃ reserve, reserve < 2^256 ∧
    ∃ last, last < 2^256 ∧ first ≤ last ∧
      (let net := (last - first) * 997
       let denom := first * 1000 + net
       let dy := net * reserve / denom
       net < 2^256 ∧ net * reserve < 2^256 ∧ first * 1000 < 2^256 ∧
        denom < 2^256 ∧ denom ≠ 0 ∧ (0 < dy ∧ Surface.word f 1 ≤ dy) ∧
        tr = [balance s.INPUT ctx.self first, balance s.OUTPUT ctx.self reserve,
          collect s.INPUT ctx.sender ctx.self (Surface.word f 0),
          balance s.INPUT ctx.self last, pay s.OUTPUT ctx.sender dy] ∧
        ({«state» := s} : DSL.Fixed.Result _) = result)
"""

SWAP = """
  let ctx := Surface.message j f
  ∃ first, first < 2^256 ∧ ∃ last, last < 2^256 ∧ first ≤ last ∧
      Surface.word f 1 ≤ last - first ∧ s.credited + (last - first) < 2^256 ∧
      tr = [balance s.asset ctx.self first, collect s.asset ctx.sender ctx.self (Surface.word f 0),
        balance s.asset ctx.self last, pay s.output ctx.sender (last - first)] ∧
      ({«state» := {s with credited := s.credited + (last - first)}} : DSL.Fixed.Result _) = result
"""


def sample(name, index, formula, calls):
    # Compare the inferred proposition to the fixture without proving
    # anything about the specific market by hand.
    selectors = ", ".join(f'"{x}"' for x in calls.split())
    formula = indent(formula.strip("\n"), "    ")
    return f"""
example {{code : Bytes}} {{p : Bucket.Plan}} {{encode : {name}.State → List Nat}}
    {{events : List Event}} {{gs : List (Group {name}.State)}}
    {{j : State}} {{f : World.Frame}} {{s : {name}.State}} {{tr : Transcript}}
    (router : Complete code p encode events {name}.methods gs)
    (selects : Hit f {name}.methods[{index}])
    (steps : ∃ e ∈ {name}.methods, Hit f e ∧ Allows f e ∧
        ∃ r, Dialogue.Shape (Remote.program e s j f) tr r) :
    ∃ result : DSL.Fixed.Result {name}.State,
{formula} := by
  select_dialogue result, details using router selects steps [{name}.methods]
  exact ⟨result, details.2⟩

-- Same form as a projected list of visits in a linked history.
example {{code : Bytes}} {{p : Bucket.Plan}} {{encode : {name}.State → List Nat}}
    {{events : List Event}} {{gs : List (Group {name}.State)}}
    {{j : State}} {{f : World.Frame}} {{s : {name}.State}}
    {{α : Type}} {{visits : List α}} {{entry : α → Request × Reply}}
    (router : Complete code p encode events {name}.methods gs)
    (selects : Hit f {name}.methods[{index}])
    (steps : ∃ e ∈ {name}.methods, Hit f e ∧ Allows f e ∧
        ∃ r, Dialogue.Shape (Remote.program e s j f) (visits.map entry) r) :
    (visits.map entry).map (fun pair => pair.1.method.name) = [{selectors}] := by
  open_dialogue result, trace using router selects steps [{name}.methods]
  rw [trace]
  rfl
"""


def check(folder, name, fixtures, calls):
    text = (ROOT / f"examples/fixed/{name}.lean").read_text()
    source = folder / f"{name}.lean"
    source.write_text("import FormalEVM.IR.Auto.SelectDialogue\n" + text + DEFINITIONS
                      + f"example : ∀ d ∈ {name}.methods, Dialogue.Ordered d := by verify_dialogues {name}.methods\n"
                      + "".join(sample(name, i, fixture, calls) for i, fixture in fixtures))
    lake_build.run(ROOT, "env", "lean", "--trust=0", source, check=True)
    print(f"{name} verified {len(fixtures)} exact dialogues")


if __name__ == "__main__":
    lake_build.build("FormalEVM.IR.Auto.SelectDialogue", "FormalEVM.DSL.Fixed.Contract",
                     "FormalEVM.DSL.Fixed.Peer", "FormalEVM.DSL.Fixed.CheckedMax")
    with TemporaryDirectory() as temp:
        check(Path(temp), "MeasuredMarket", [
            (0, MARKET.replace("INPUT", "coinX").replace("OUTPUT", "coinY")),
            (1, MARKET.replace("INPUT", "coinY").replace("OUTPUT", "coinX")),
        ], "balanceOf balanceOf transferFrom balanceOf transfer")
        check(Path(temp), "MeasuredSwap", [(1, SWAP)], "balanceOf transferFrom balanceOf transfer")
