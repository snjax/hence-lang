import FormalEVM.IR.Checked.Cursor
import FormalEVM.IR.GatedBucket

/-! Replay a bucket's selector comparisons from the table address in
    eleven-byte strides. The destination list still covers the whole image. -/
namespace FormalEVM.IR.Checked.Cursor
open EVM Bucket

def dispatch (p : Plan) (targets : List Nat) (endPC : Nat) : Bytes → Nat → List Method → Bool
  | _, pc, [] => decide (pc = endPC)
  | c, pc, m::ms =>
    sees c [.op 0x80,.lit 4 m.tag,.op 0x14,.lit 2 (GatedBucket.landing p m),.op 0x57] &&
    decide ((GatedBucket.landing p m) ∈ targets) && dispatch p targets endPC (c.drop 11) (pc+11) ms

theorem dispatch_eq (p : Plan) (c : Bytes) (endPC pc : Nat) (ms : List Method) :
    Region.dispatch Method.tag (GatedBucket.landing p) c endPC pc ms =
      dispatch p (jumpdests c) endPC (c.drop pc) pc ms := by
  induction ms generalizing pc with
  | nil => rfl
  | cons m ms ih =>
    rw [Region.dispatch, Region.branch, dispatch, sees_eq, ih, List.drop_drop]

theorem groups_eq (c : Bytes) (p : Plan) (guarded : Bool := true) :
    GatedBucket.validGroup c p guarded = fun k =>
      let a := GatedBucket.entry c k (GatedBucket.absolute p) (GatedBucket.startPC guarded)
      let ms := group p k
      let last := a+1+11*ms.length
      decide (a ∈ jumpdests c) &&
        if ms.isEmpty then decide (a = GatedBucket.miss p guarded)
        else dispatch p (jumpdests c) last (c.drop (a+1)) (a+1) ms &&
          sees (c.drop last) [.lit 1 (GatedBucket.miss p guarded),.op 0x56] := by
  funext k
  simp only [GatedBucket.validGroup, dispatch_eq, sees_eq]

end FormalEVM.IR.Checked.Cursor

macro "verify_gated_router " jumps:ident : tactic =>
  `(tactic| (
    simp only [FormalEVM.IR.GatedBucket.check, FormalEVM.IR.GatedBucket.admission,
      FormalEVM.IR.Packed.active, FormalEVM.IR.GatedBucket.selector,
      FormalEVM.IR.Checked.Cursor.groups_eq,
      FormalEVM.IR.GatedBucket.validMiss, FormalEVM.IR.Region.reject, $jumps:ident,
      FormalEVM.IR.Checked.Cursor.sees_eq]
    decide +kernel))
