import FormalEVM.IR.Auto.Batch.Meaning

/-! Speculative lowering for fixed, nonpayable constructors. Compare two
    successful marker runs, then set one argument to zero or make one
    pair equal at a time. No sample enters a Verified certificate. -/
namespace FormalEVM.IR.Auto.Batch.Timed
open DSL.Fixed

private def fieldType : Atom → Option DSL.Ty
  | .uint => some .uint
  | .address => some .address
  | _ => none

private def sample {σ : Type} (ctor : Constructor σ) (encode : σ → List Nat)
    (seed : Nat) (args : List Nat) : Option (List Nat) :=
  match ctor.init ⟨seed+1,seed+2,seed*10⟩ args with
  | .done a => some (encode a)
  | _ => none

private def order : Binding → Binding → Bool
  | ⟨_,.arg x⟩,⟨_,.arg y⟩ => x ≤ y
  | ⟨_,.arg _⟩,_ => true
  | _,⟨_,.arg _⟩ => false
  | _,_ => true

def infer {σ : Type} (ctor : Constructor σ) (encode : σ → List Nat) : Option (Plan × Nat) := do
  let types ← (ctor.inputs.flatMap Field.layout).mapM fieldType
  let ids := List.range types.length
  let inputs := fun n : Nat => ids.map (fun i => n + 10 + i)
  let a := inputs 100
  let b := inputs 900
  let x ← sample ctor encode 100 a
  let y ← sample ctor encode 900 b
  guard (x.length == y.length)
  let nonzero := ids.filter fun i => (sample ctor encode 100 (a.set i 0)).isNone
  let mut distinct := #[]
  for i in ids do
    for j in [i+1:types.length] do
      if (sample ctor encode 100 (a.set i a[j]!)).isNone then
        distinct := distinct.push (i,j)
  let mut deadline : Option (Nat × Nat) := none
  let mut writes : Array Binding := #[]
  for slot in List.range x.length, left in x, right in y do
    if left == 0 && right == 0 then continue
    let i := a.idxOf left
    if b[i]? == some right then
      writes := writes.push ⟨slot,.arg i⟩
    else if left == right then
      writes := writes.push ⟨slot,.lit left⟩
    else if left == 101 && right == 901 then
      writes := writes.push ⟨slot,.caller⟩
    else if left ≥ 1000 && right == left + 8000 && deadline.isNone then
      deadline := some (slot,left-1000)
    else return ← none
  let (slot,delay) := deadline.getD (0,0)
  let plan : Plan :=
    { types, nonzero, delay, slot, writes := writes.toList.mergeSort order,
      timed := deadline.isSome, distinct := distinct.toList }
  return (plan,x.length)

def propose {σ : Type} (ctor : Constructor σ) (encode : σ → List Nat) : Option Plan :=
  (infer ctor encode).map Prod.fst

end FormalEVM.IR.Auto.Batch.Timed
