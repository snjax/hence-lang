import Hence.ThreePool.Settlement

/-! The number of price entries alone cannot detect a skipped method. -/
open Hence.IR.Auto.Batch.JournalReplay.Participants
example : coversRows 3 [[2,0],[],[1]] = true := by decide +kernel
example : coversRows 3 [[2,0],[],[0]] = false := by decide +kernel
example : coversRows 3 [[2,0],[],[3]] = false := by decide +kernel
example : coversRows 3 [[2,0],[]] = false := by decide +kernel
example : coversRows 3 [[2,0],[0,1]] = false := by decide +kernel
example : ∀ x ∈ [5,6,4], x ≤ 6 := by
  refine allRows (parts := [[2,0],[],[1]]) (by decide +kernel) ?_
  simp [Hence.IR.Auto.FrameProof.pick] <;> grind
