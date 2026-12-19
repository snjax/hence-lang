import Hence.IR.Auto.Batch.Allowance
import Hence.LP.Binding
import Hence.CurveLP.Binding

/-! Regenerate delegation from blocks. Neither policy can be supplied as
a hint for the other image. The warm discount is local to the exact key. -/
namespace TestAllowance
open Hence EVM IR Auto.Allowance
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

example : Tail LP.fragment.toShared .metered := by
  fail_if_success
    have _ : Tail LP.fragment.toShared .issuerOrMax := by
      verify_spend LP.fragment.toShared using [Hence.LP.Segments]
  fail_if_success verify_spend LP.fragment.toShared using [Hence.CurveLP.Segments]
  verify_spend LP.fragment.toShared using [Hence.LP.Segments]

example : Tail CurveLP.fragment .issuerOrMax := by
  fail_if_success
    have _ : Tail CurveLP.fragment .metered := by
      verify_spend CurveLP.fragment using [Hence.CurveLP.Segments]
  fail_if_success verify_spend CurveLP.fragment using []
  verify_spend CurveLP.fragment using [Hence.CurveLP.Segments]

variable {i : Input} {e : Storage.Env} {st : Storage.State} {k v : Nat}
example (h : Reached [0x55] i e st 0 ⟨0,[k,v],[]⟩ (st.touch k)) (rw : e.static = false) :
    Reached [0x55] i e st 20000 ⟨1,[],[]⟩ ((st.touch k).store e k v) := by
  stitch_storage h using [] until [1]
  exact h

example (h : Reached [0x55] i e st 0 ⟨0,[k,v],[]⟩ (st.touch (k+1))) (rw : e.static = false) :
    Reached [0x55] i e st 22100 ⟨1,[],[]⟩ ((st.touch (k+1)).store e k v) := by
  stitch_storage h using [] until [1]
  fail_if_success
    have _ : Reached [0x55] i e st 20000 ⟨1,[],[]⟩
      ((st.touch (k+1)).store e k v) := h
  exact h

end TestAllowance
