import FormalEVM.IR.Auto.Batch.LedgerClosure
import FormalEVM.LP.Catalog
import FormalEVM.CurveLP.Catalog

namespace TestLedgerClosure
open FormalEVM World IR.Auto.Batch Leaf
set_option maxRecDepth 16000

-- Deployment checks ABI headers before any approval has been observed.
example (slot : PairScope.Key → Nat) : PairScope.check slot [] = true := rfl

private def curve := Ledger.headers CurveLP.External.withKeys
private def ordinary := Ledger.headers FormalEVM.LP.External.withKeys

-- These checks are independent of the history, including the selected keys.
private theorem curveValid : Ledger.validHeaders curve = true := by native_decide
private theorem ordinaryValid : Ledger.validHeaders ordinary = true := by native_decide

variable {token : Address} {fs : List Frame} {d : Ledger.Domain}

example (keys : d.keys = Ledger.collect token fs)
    (hits : ∀ f ∈ fs, f.owner = token → ∃ h ∈ curve, matchesHeader h f = true) :
    (CurveLP.External.withKeys d).covers token fs = true :=
  Ledger.covers_of_entries curveValid rfl rfl keys hits

example (keys : d.keys = Ledger.collect token fs)
    (hits : ∀ f ∈ fs, f.owner = token → ∃ h ∈ ordinary, matchesHeader h f = true) :
    (FormalEVM.LP.External.withKeys d).covers token fs = true :=
  Ledger.covers_of_entries ordinaryValid rfl rfl keys hits

private def visit (caller : Address) (m : Token.Method) (args : List Nat) : Frame :=
  ⟨303,303,caller,0,EVM.write 4 (EVM.methodID (Ledger.simple m).canonical) ++
    args.flatMap (EVM.write 32),100000,false⟩

private def approve := visit 101 .approve [102,500]
private def trace := [approve,visit 404 .allowance [101,102],
  visit 102 .transferFrom [101,900,500],{approve with owner := 999, sender := 777}]

-- The direct write, third-party read and delegated move share a single pair.
#guard Ledger.collect 303 trace == [(101,102)]
#guard (CurveLP.External.withKeys ⟨[(101,102)],by native_decide⟩).covers 303 trace
#guard !(CurveLP.External.withKeys ⟨[],rfl⟩).covers 303 [approve]
#guard !Ledger.validHeaders [{Ledger.simple .approve with inputs := []}]
#guard !Ledger.compatible curve (FormalEVM.LP.External.withKeys ⟨[],rfl⟩)
#guard (Ledger.collect 303 [visit 101 .approve [2^160,500]]).isEmpty
#guard !(FormalEVM.LP.External.withKeys ⟨[],rfl⟩).covers 303 [visit 101 .approve [2^160,500]]

end TestLedgerClosure
