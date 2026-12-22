import Hence.ThreePool.LocalFrames

/-! All local methods after any executed direct prefix in the address book. -/
namespace Hence.TestLocalFrames
open IR.Auto IR.Auto.Batch FrameProof ProjectReplay JournalReplay
open DSL.ThreePool ThreePool ThreePool.LocalFrames
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def expected : List (String × Nat) := [
  ("coins(uint256)", 2410),
  ("balances(uint256)", 2372),
  ("fee()", 2324),
  ("admin_fee()", 2324),
  ("owner()", 2324),
  ("initial_A()", 2324),
  ("future_A()", 2324),
  ("initial_A_time()", 2324),
  ("future_A_time()", 2324),
  ("admin_actions_deadline()", 2324),
  ("transfer_ownership_deadline()", 2324),
  ("future_fee()", 2324),
  ("future_admin_fee()", 2324),
  ("future_owner()", 2346),
  ("A()", 8827),
  ("get_dy(int128,int128,uint256)", 277682),
  ("get_dy_underlying(int128,int128,uint256)", 277653),
  ("revert_new_parameters()", 24665),
  ("revert_transfer_ownership()", 24687),
  ("kill_me()", 26790),
  ("unkill_me()", 24665),
  ("apply_new_fee()", 76491),
  ("apply_transfer_ownership()", 52124),
  ("commit_new_fee(uint256,uint256)", 72743),
  ("commit_transfer_ownership(address)", 50451),
  ("stop_ramp_A()", 100906),
  ("ramp_A(uint256,uint256)", 103863)]

example : listed.map (fun b => (b.signature,b.frame)) = expected := by native_decide

-- A permutation, a missing row, an aligned duplicate or a changed write mode
-- must fail even though the original individual estimates pass.
private def valid := Timed.Calls.Local.valid methods groups
example : valid selected listed.reverse = false ∧ valid selected.tail listed.tail = false ∧
    valid (selected ++ selected) (listed ++ listed) = false ∧
    valid selected (listed.map fun b => {b with write := !b.write}) = false := by
  native_decide

-- Matching signatures alone cannot justify an arbitrary advertised price.
example : priced (listed.map fun b => {b with frame := b.frame - 1}) = false := by native_decide

example {scope : Type} {token : World.Address} {catalog : Catalogs} {initial : DSL.State}
    {p : Dynamic.TextSource scope} {accepts : ExceptionSet} {rejection : Rejects catalog accepts}
    {peers : Images} {txs : List Transaction} {roots : List Root}
    {books : List Book} {requests : List ServiceReplay.Request}
    {targets : Pool → List Nat} {codes : List EVM.Bytes} {accounted : Accounting}
    (active : FromActivation ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds
      plan methods groups Ready targets codes accounted peers txs)
    (past : Participants.Certified ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds
      plan methods groups Ready peers txs roots token books catalog initial p accepts rejection requests) :
    Participants.LocalAfter ThreePool.init code methods groups storage Ready peers txs roots
      token books requests selected listed :=
  afterPrefix active past (by native_decide)

-- A certificate for one sample must price the next method on any
-- ready domain, at any cut of a separately admitted history.
open Participants ServiceReplay World.Execution in
example {scope : Type} {token : World.Address} {catalog : Catalogs} {initial : DSL.State}
    {p : Dynamic.TextSource scope} {accepts : ExceptionSet} [DecidablePred accepts]
    {rejection : Rejects catalog accepts} {policy : Participants.Admission}
    {peers : Images} {txs : List Transaction} {roots : List Root} {books : List Book}
    {sample xs ys : List Request} {a : Deployment} {who : List Nat}
    (table : LocalAfter ThreePool.init code methods groups storage Ready peers txs roots
      token books sample selected listed)
    (complete : Participants.Closed ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds
      plan methods groups Ready peers txs roots token books catalog initial p accepts rejection policy)
    (image : deploy ((ThreePool.init,code)::peers) txs roots = some a)
    (domain : ready who books = true)
    (accepted : policy.check a who token books p.key accepts (xs ++ ys) = true) :
    ∃ qs rs k z, driveJournal a.entry (xs ++ ys) = some (qs ++ rs,z) ∧
      driveJournal a.entry xs = some (qs,k) ∧ qs.length = xs.length ∧
      driveJournal k ys = some (rs,z) ∧
      ∃ s, Ready s (project k a.client.target) ∧
        Timed.Exact (storage s) (project k a.client.target) ∧
        obligations (NextLocal a.client.target k s) (pick methods selected) listed :=
  PrefixResult.admitted table.2 complete image domain accepted

-- Every local denial, including an address word with dirty high bits, must
-- revert with gas left according to the exact charge at the advertised cap.
open Participants ServiceReplay World.Execution in
example {owner : World.Address} {k : State} {s : Pool} {d : DSL.Fixed.Endpoint Pool}
    {b : Timed.Calls.Local.Budget} {i : Request}
    (row : NextLocal owner k s d b)
    (direct : Coverage.Direct owner i.frame) (opened : i.opening.isSome = true) (pay : i.payable k)
    (write : (!d.header.view) = true → i.frame.readOnly = false)
    (hit : Coverage.Hit i.frame d) (allow : Coverage.Allows i.frame d)
    (enough : b.frame ≤ i.frame.gas) (denied : Remote.program d s (i.credit k) i.frame = .fail) :
    ∃ cost ≤ b.frame, let o : Outcome := ⟨i.credit k,.reverted [],i.frame.gas-cost,[]⟩
      driveJournal k [i] = some ([i.record k o],i.settle k o) := by
  obtain ⟨t,e,cost,need,bill,result,cap,actual⟩ := row i direct opened pay write hit allow
  rw [denied] at result
  obtain ⟨rfl,rfl⟩ : t = i.credit k ∧ e = .reverted [] := result
  dsimp only at actual
  rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_trans cap enough))] at actual
  exact ⟨cost,Nat.le_trans bill.1 cap,actual⟩

#print axioms Participants.nextLocalRows
end Hence.TestLocalFrames
