import FormalEVM.IR.Auto.Export

/- A successful diagnostic checks a concrete discrepancy on the original
   source and the proposed runtime. Neither the producer's expression tree
   nor its predicted answers are supplied to Lean. Gas exhaustion or an
   unsupported effect is inconclusive. This never proves conformance. -/
namespace FormalEVM.Diagnostic
open EVM IR IR.Auto DSL

def differs (raw : List Nat) (code : Bytes) (idx : Nat) (args : List Nat) : Bool := Id.run do
  let .ok p := DSL.Source.parse raw | return false
  let d := p.contract
  let some m := d.methods[idx]? | return false
  unless d.valid && d.invariants.isEmpty && d.scalars.isEmpty && d.addresses.isEmpty &&
      m.mutability == .pure && m.body.isEmpty && m.output == .uint &&
      m.toSignature.accepts args do return false
  let tag := methodID m.toSignature.canonical
  unless d.methods.all (fun other =>
    other.name == m.name || methodID other.toSignature.canonical != tag) do return false
  let calldata := write 4 tag ++ args.flatMap (write 32)
  let i := Input.mk calldata 0
  return match m.execute (context [] {} {} m i) [], (Storage.run code i {} 4096 {}).1 with
  | some {result := .success n, ..}, .done reverted bs _ => reverted || bs != response m n
  | some {result := .failure .empty, ..}, .done reverted bs _ => !reverted || !bs.isEmpty
  | _, _ => false

end FormalEVM.Diagnostic
