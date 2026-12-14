import FormalEVM.Proof.Inventory.Handler

/- A nearby rollback target fits PUSH1. Both forms of slot zero are
   recognized from the body itself, with independently verified costs. -/
namespace FormalEVM.Proof.Inventory.Short
open EVM IR.Region
open DSL.Inventory (Scheme Entry)

def encoded (f : Encoding) (slot : String → Nat) (c : Bytes) (pc fail : Nat) (m : Entry) :=
  match m.op with
  | .read x => f.viewCode c pc (slot x)
  | .move x y => f.transfer c pc (slot x) (slot y) fail

def body (slot : String → Nat) (c : Bytes) (pc fail : Nat) (m : Entry) :=
  encoded ⟨true,true⟩ slot c pc fail m || encoded ⟨false,true⟩ slot c pc fail m

variable {d : Scheme} {slot : String → Nat} {c : Bytes} {pc paid fail : Nat}

theorem handleEncoded (f : Encoding) (ok : d.Valid) (l : Layout d slot) (m : Entry)
    (i : Input) (h : Accepts d i m) (p : Path c i {} paid ⟨pc,[sig i],[]⟩)
    (bad : reject c fail = true) (bytes : encoded f slot c pc fail m = true) :
    Handles d (direct d slot) c i m := by
  obtain ⟨name,op⟩ := m
  cases op with
  | read x =>
    exact fromViewWith (paid := paid) f ok h.1 fun _ _ =>
      Encoding.view (pc := pc) bytes (Storage.Path.ofPure p)
  | move x y =>
    exact fromMoveWith (paid := paid) f ok l h.1 fun _ _ fit sep room =>
      Encoding.execute (pc := pc) bytes bad fit sep room (Storage.Path.ofPure p)

theorem handler (ok : d.Valid) (l : Layout d slot) (m : Entry) (i : Input)
    (h : Accepts d i m) (p : Path c i {} paid ⟨pc,[sig i],[]⟩)
    (bad : reject c fail = true) (bytes : body slot c pc fail m = true) :
    Handles d (direct d slot) c i m := by
  rcases Bool.or_eq_true_iff.mp bytes with left | right
  · exact handleEncoded ⟨true,true⟩ ok l m i h p bad left
  · exact handleEncoded ⟨false,true⟩ ok l m i h p bad right

end FormalEVM.Proof.Inventory.Short
