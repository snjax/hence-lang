import Hence.IR.Auto.Batch.JournalReplay
import Hence.EVM.Keccak

/-! Successful ABI entries on a single journal, grouped by deployment.
    Only count kept transactions and branches whose ancestors all returned.
    A frame beneath a reverted parent remains observable for safety checks
    but does not witness a committed invocation. -/
namespace Hence.IR.Auto.Batch.JournalCoverage
open World World.Execution JournalReplay

abbrev Hit := Address × Nat
def payment := 2^32

def hit (sites : List Address) (body : Bytes) (j : State) (f : Frame) : List Hit :=
  if f.codeAt != f.owner || !sites.contains f.owner || body.isEmpty || j.ledger.code f.owner != body then []
  else if f.data.isEmpty && f.value > 0 then [(f.owner, payment)]
  else if f.data.length ≥ 4 then [(f.owner, EVM.read 4 f.data)]
  else []

def descendants (sites : List Address) (body : Bytes) : Nat → Kind × FrameReplay.Node → List Hit
  | 0, _ => []
  | n+1, (k, .frame j f o children _) =>
    if !o.exit.success then [] else
      (if k == .delegateCall then [] else hit sites body j f) ++
        children.flatMap (descendants sites body n)

def hits (sites : List Address) (body : Bytes) (samples : List Sample) :=
  let ok := samples.filter fun q => q.keep && q.receipt.result.exit.success
  ((ok.flatMap fun q => hit sites body q.entry q.frame).eraseDups,
    (ok.flatMap fun q => q.receipt.children.flatMap (descendants sites body (q.frame.gas+1))).eraseDups)

def missing (goals : List Nat) (observed : List Hit × List Hit) :=
  let seen := (observed.1 ++ observed.2).map Prod.snd
  goals.filter (!seen.contains ·)

/-- A fresh execution starting at the approved deployment. The caller of
    this rule supplies the ABI of the same model as the delivery theorem.
    One success anywhere among the installed instances witnesses an entry. -/
structure Report where
  sites : List Address
  required : List Nat
  direct : List Hit
  nested : List Hit

def Report.complete (r : Report) : Bool :=
  !r.sites.isEmpty && !r.required.isEmpty &&
  r.required.eraseDups.length == r.required.length &&
  (missing r.required (r.direct,r.nested)).isEmpty

def inspect (sites : List Address) (body : Bytes) (signatures : List String)
    (payableReceiver : Bool) (j : State) (xs : List ServiceReplay.Request) : Option Report := do
  let (samples,_) ← play j xs
  let goals := signatures.map EVM.methodID ++ if payableReceiver then [payment] else []
  let (direct,nested) := hits sites body samples
  return ⟨sites,goals,direct,nested⟩

end Hence.IR.Auto.Batch.JournalCoverage
