import Hence.IR.Auto.Batch.ReadPlan

/-! Regression for local gas bounds inside and after ERC-20 reads. The
    programs are byte windows starting after dispatch or lock acquisition. -/
namespace TestRemoteLocal
open Hence IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed FrameProof

private def prepare (tail : Remote.Trace) : Remote.Trace :=
  .op (.next (.push 4 0x18160ddd)) (.op (.next .zero) (.word 0 (.msize
    (.op (.next .zero) (.op (.next (.push 1 4)) (.op (.next (.push 1 28))
    (.op (.next .zero) (.op (.next .load) tail))))))))

private def request (reject : UInt8) : EVM.Bytes :=
  [99,24,22,13,221,95,82,89,95,96,4,96,28,95,84,90,250,61,89,20,22,21,96,reject,87]

private def getter := TokenPeer.interface .totalSupply
private def view := prepare (.direct 28 true (.msize (.op (.next .zero) .reply)))
private def code := request 28 ++ [89,95,243,91,95,95,253]

example : view.check code (EVM.jumpdests code) 0 = true := by decide +kernel
example : view.localLimit = some 2123 := by decide +kernel
example : Calls.readEstimate [getter] view =
    some (2123 + Calls.queryBudget getter (.direct 0 true) 4) := by decide +kernel

-- Two live call sites, each checked against the actual bytes. The
-- higher local estimate includes the landing instruction of the jump.
private def arm := prepare (.direct 58 true (.msize (.op (.next .zero) .reply)))
private def fork : Remote.Trace := .branch 29 arm (.op (.next .label) arm)
private def forkCode : EVM.Bytes :=
  [87] ++ request 58 ++ [89,95,243,91] ++ request 58 ++ [89,95,243,91,95,95,253]
private def broken := forkCode.set 29 0
example : fork.check forkCode (EVM.jumpdests forkCode) 0 = true := by decide +kernel
example : fork.check broken (EVM.jumpdests broken) 0 = false := by decide +kernel
example : Calls.readEstimate [getter] fork =
    some (2134 + Calls.queryBudget getter (.direct 0 true) 4) := by decide +kernel
example : Calls.readEstimate [getter] (.branch 0 view (.direct 0 false
    (.msize (.op (.next .zero) .reply)))) = none := by decide +kernel

-- EIP-150 absorbs the last two labels into the grant at the higher
-- tariff. The first path then wins by one gas instead of losing by one.
private def label := Remote.Trace.op (.next .label)
private def again (tail : Remote.Trace) := prepare (.direct 58 true tail)
private def reply := Remote.Trace.msize (.op (.next .zero) .reply)
private def early := again (label (again reply))
private def late := again (again (label (label reply)))
private def price (rate : Nat) (tr : Remote.Trace) :=
  Calls.priceSchedule (fun _ => rate) [getter, getter] tr
private def both := Remote.Trace.branch 29 early late

example : price 0 both = (price 0 late).map (· + 10) ∧ (price 0 late).getD 0 > (price 0 early).getD 0 :=
  by decide +kernel
example : price 76000 both = (price 76000 early).map (· + 10) ∧ (price 76000 early).getD 0 > (price 76000 late).getD 0 :=
  by decide +kernel

private def store : Remote.Trace :=
  .op (.next .zero) (.mload (.op (.next .zero) (.op .store .done)))
private def storeBytes : EVM.Bytes := [95,81,95,85,95,95,93,0,91,95,95,253]
private def two := prepare (.direct 58 true (prepare (.direct 58 true store)))
private def pairCode := request 58 ++ request 58 ++ storeBytes

example : two.check pairCode (EVM.jumpdests pairCode) 0 = true := by decide +kernel
example : store.localLimit = some 22110 := by decide +kernel
example : Calls.readEstimate [getter,getter] two = some (2123 +
    Calls.queryBudget getter (.direct 0 true) (2123 +
      Calls.queryBudget getter (.direct 0 true) (22110 + 104))) := by decide +kernel

-- A quoted price alone is never a certificate for a mutated image.
private def changed := request 58 ++ request 57 ++ storeBytes
example : two.check changed (EVM.jumpdests changed) 0 = false := by decide +kernel
example : Calls.readEstimate [getter] two = none := by decide +kernel
example : Calls.readEstimate [getter] (.branch 0 view two) = none := by decide +kernel
example : Calls.readEstimate [getter,getter] (.branch 0 two two) = some (2133 +
    Calls.queryBudget getter (.direct 0 true) (2123 +
      Calls.queryBudget getter (.direct 0 true) (22110 + 104))) := by decide +kernel

-- Both branches make two reads. Check the second guard too, including
-- when the cheaper suffix would otherwise be discarded by the maximum.
private def changedGuard := prepare (.direct 58 true (prepare (.direct 58 false store)))
private def slow := prepare (.direct 58 true (prepare (.direct 58 true (.op (.next .label) store))))
example : Calls.readEstimate [getter,getter] (.branch 0 two slow) = some (2133 +
    Calls.queryBudget getter (.direct 0 true) (2123 +
      Calls.queryBudget getter (.direct 0 true) (22111 + 104))) := by decide +kernel
example : Calls.readEstimate [getter,getter] (.branch 0 changedGuard slow) = none := by decide +kernel
example : Calls.readEstimate [getter,getter] (.branch 0 slow changedGuard) = none := by decide +kernel
example : Calls.readEstimate [getter,getter] view = none := by decide +kernel
example : Calls.readEstimate [TokenPeer.interface .transfer] view = none := by decide +kernel

-- Even if a model knows the runtime value, this numerical pass does
-- not assign an unproved universal bound to a dynamic memory offset.
example : (Remote.Trace.mload .done).localLimit = none := by decide +kernel
example : Calls.readEstimate [] (.mstore .reply) = none := by decide +kernel
example : Calls.readEstimate [] (.branch 1 .done .reply) = none := by decide +kernel
example : Calls.readEstimate [] (.branch 1 .reply (.branch 2 .reply .reply)) =
    some 20 := by decide +kernel
example : (Remote.Trace.branch 1 store .reply).localLimit = some (10 + 22110) := by decide +kernel

-- Realistic address input. Both the caller's high-bit check and the
-- callee's strict response guard lead to the same rejection at PC 46.
private def checkedCode : EVM.Bytes :=
  [96,4,53,96,160,28,96,46,87,
   99,112,160,130,49,95,82,96,4,53,96,32,82,96,32,95,96,36,96,28,95,84,
   90,250,61,96,32,20,22,21,96,46,87,96,32,95,243,91,95,95,253]
private def ops (xs : List WP.Op) (tail : Remote.Trace) :=
  xs.foldr (fun x => Remote.Trace.op (.next x)) tail
private def balance : Remote.Trace :=
  let read := Remote.Trace.direct 46 false (ops [.push 1 32,.zero] .reply)
  let site := ops [.push 1 32,.zero,.push 1 36,.push 1 28,.zero,.load] read
  let arg := ops [.push 1 4,.input,.push 1 32] (.word 1 site)
  let call := ops [.push 4 0x70a08231,.zero] (.word 0 arg)
  ops [.push 1 4,.input,.push 1 160,.shr,.push 1 46] (.branch 46 call .revert)

example : balance.check checkedCode (EVM.jumpdests checkedCode) 0 = true := by decide +kernel
example : Calls.readEstimate [TokenPeer.interface .balanceOf] balance =
    some (2167 + Calls.queryBudget (TokenPeer.interface .balanceOf) (.direct 0 false) 5)
    := by decide +kernel

-- A return address below the inputs, a shared helper at PC 20 and a
-- JUMPDEST at 38. The same pricing theorem validates this guard shape.
private def sharedCode : EVM.Bytes :=
  [96,38] ++ (request 0).take 15 ++
  [96,20,86,91,90,250,21,96,45,87,61,96,32,24,96,45,87,95,81,144,86,
   91,95,82,96,32,95,243,91,95,95,253]
private def shared : Remote.Trace :=
  let ret := ops [.label,.zero] (.word 0 (ops [.push 1 32,.zero] .reply))
  let target := ops [.label] (.invoke 45 38 ret)
  ops [.push 1 38] (prepare (ops [.push 1 20] (.op (.go 20) target)))

example : shared.check sharedCode (EVM.jumpdests sharedCode) 0 = true := by decide +kernel
example : Calls.readEstimate [getter] shared =
    some (2138 + Calls.queryBudget getter (.jump 38) 14) := by decide +kernel
example : Calls.readEstimate [] .revert = none := by decide +kernel

-- Both annotations match the very same bytes. The lower bound fails
-- the independent semantic obligation for the word at offset 32.
private def indexed (k : Nat) : Remote.Trace := .boundedLoad k .done
example : (indexed 0).check [81,95,95,93,0] [] 0 = true ∧
    (indexed 1).check [81,95,95,93,0] [] 0 = true := by decide +kernel
example : (indexed 1).localLimit = some 9 := by decide +kernel
example {σ : Type} (i : EVM.Input) (e : EVM.Storage.Env) (s : EVM.Storage.State)
    (r : DSL.Fixed.Result σ) :
    (indexed 1).eval (fun _ => 0) i e 0 true (fun _ _ _ => True) [32] s [] (.done r) ∧
    ¬ (indexed 0).eval (fun _ => 0) i e 0 true (fun _ _ _ => True) [32] s [] (.done r) := by
  simp [indexed,Remote.Trace.eval]

-- A client may reject before the next priced read. Its unexecuted tail
-- has no book obligations and cannot be mistaken for a success.
example {σ : Type} {hs peers keys book methods} :
    Calls.PredictedReads (σ := σ) hs peers keys book (.denied []) .fail methods := .fail

example {σ : Type} {hs peers keys book methods} (r : DSL.Fixed.Result σ) :
    ¬ Calls.PredictedReads hs peers keys book (.done r) .fail methods := by
  intro h
  cases h

-- Four gas can buy an exception but cannot buy the specified empty revert.
open World.Execution in
example {σ : Type} {p : Process} {j entry : State} {f : World.Frame} {held : Bool}
    {xs ws : List Nat} {pc : Nat} {t : EVM.Storage.State} {Q : Remote.Postcondition σ}
    (pt : Remote.Point j f held pc xs ws t p)
    (op : Gate.Deny (j.ledger.code f.codeAt) pc) (room : xs.length ≤ 1022) :
    let paid := fun n => Remote.Reserve.Runs (Remote.payment entry p) n
      (Calls.Disposition.matchesOutcome f.owner entry Q (.denied [])) false
    paid 5 ∧ ¬ paid 4 := by
  refine ⟨Calls.deniedRuns pt op room,?_⟩
  dsimp only
  rw [pt.billRevert entry op room]
  intro h
  obtain ⟨o,ran,_,_,rev⟩ := h 4 (by decide)
  simp [Remote.debit] at ran
  subst o
  contradiction

#print axioms Hence.IR.Auto.Batch.Timed.Calls.readEstimateRuns
end TestRemoteLocal
