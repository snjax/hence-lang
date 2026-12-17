import FormalEVM.IR.Auto.Stitch
import FormalEVM.CurveLP.IssueBlocks
import FormalEVM.CurveLP.Dispatch
import FormalEVM.CurveLP.RejectAddress
import FormalEVM.LP.Segments

open FormalEVM FormalEVM.EVM FormalEVM.IR
open FormalEVM.CurveLP (enter Accepts price)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

variable {i : Input} (e : Storage.Env) (st : Storage.State)

-- A different image. Compose SLOAD, SSTORE and the static exception without
-- an index, including the read's warm-slot effect.
example (key dst : Nat) :
    if e.static then ∀ gas, Storage.drive [0x54,0x55] i e st (gas+1) gas
        ⟨0,[key,dst],[]⟩ st = (.exception,st)
    else ReachedFrom ⟨0,[key,dst],[]⟩ [0x54,0x55] i e st 24200 ⟨2,[],[]⟩
      ((st.touch key).store e (st.current key) dst) := by
  have h : ReachedFrom ⟨0,[key,dst],[]⟩ [0x54,0x55] i e st 0 ⟨0,[key,dst],[]⟩ st :=
    .start (.refl _ _) .refl
  stitch_storage h using [] to [2]
  all_goals exact h

-- Enter at a non-numeric expression and take both branches of both guards.
example (ok : Accepts .set_minter i) :
    ∃ cap pc xs t, (pc = 48 ∨ pc = 785) ∧
      Reached FormalEVM.CurveLP.code i e st cap ⟨pc,xs,[]⟩ t := by
  have h := ReachedFrom.start (enter ok e st) (by decide +kernel : price .set_minter ≤ 512)
  stitch_storage h using [FormalEVM.CurveLP.IssueBlocks] to [48,785]
  all_goals exact ⟨_,_,_,_,by decide,h⟩

-- An entry PC alone is insufficient. A different image cannot inherit a block.
example (h : Reached [0] i e st 0 ⟨205,[],[]⟩ st) :
    Reached [0] i e st 0 ⟨205,[],[]⟩ st := by
  fail_if_success stitch_storage h using [FormalEVM.CurveLP.IssueBlocks] to [653]
  exact h

-- Stack underflow cannot yield a successful path, even at a real SSTORE.
example (h : Reached [0x55] i e st 0 ⟨0,[0],[]⟩ st) :
    Reached [0x55] i e st 0 ⟨0,[0],[]⟩ st := by
  fail_if_success stitch_storage h using [] to [1]
  exact h

-- Reuse from another macro on the independent LP image. No theorem names
-- or intermediate frames are supplied, and SLOAD is charged at its upper bound.
local macro "test_lp_route " path:ident : tactic =>
  `(tactic| stitch_storage $path using [FormalEVM.LP.Segments] to [52])

example :
    ReachedFrom ⟨146,[],[]⟩ LP.code i e st 2114 ⟨52,[st.current 1],[]⟩ (st.touch 1) := by
  have h : ReachedFrom ⟨146,[],[]⟩ LP.code i e st 0 ⟨146,[],[]⟩ st := .start (.refl _ _) .refl
  test_lp_route h
  exact h

-- With a Plain prefix the same route keeps the exact cold/warm price.
example :
    Storage.Plain LP.code i e ⟨146,[],[]⟩ st (3 + Storage.sloadCost (st.warm 1) + 11)
      ⟨52,[st.current 1],[]⟩ (st.touch 1) := by
  have h : Storage.Plain LP.code i e ⟨146,[],[]⟩ st 0 ⟨146,[],[]⟩ st := .refl _ _
  test_lp_route h
  exact h

-- Exact sums alone cannot discharge the SSTORE stipend.
example (_h : Storage.Plain [0x55] i e ⟨0,[0,0],[]⟩ st 0 ⟨0,[0,0],[]⟩ st) : True := by
  fail_if_success stitch_storage _h using [] to [1]
  trivial

-- Dirt in a different ABI word is insufficient to exclude the pass branch.
example (ok : Accepts .mint i) (_other : ¬ (read 32 (i.data.drop 36) < 2^160)) : True := by
  have h := enter ok e st
  fail_if_success
    have wrong : ∃ fee, ∀ gas, Storage.run CurveLP.code i e gas st = Region.denied st fee gas := by
      reject_width h using [FormalEVM.CurveLP.IssueBlocks] invalid _other via CurveLP.rejectValid
  trivial

-- Replay real bytecode with unused calldata past the header. The minimum
-- dirty word and the maximal EVM word both switch from OOG to REVERT.
#guard [CurveLP.Method.set_minter, .mint, .burnFrom].all fun m =>
  [2^160, 2^256-1].all fun word =>
    let call : Input := ⟨write 4 (CurveLP.selector m) ++ write 32 word ++ write 32 5 ++ [1], 0⟩
    let fee := price m + if m == .set_minter then 45 else 54
    decide (Accepts m call) && [fee-1, fee, fee+1].all fun gas =>
      (Storage.run CurveLP.code call {} gas {}).1 == (Region.denied {} fee gas).1
