import FormalEVM.Market.Funded
import FormalEVM.IR.Auto.Batch.FrameReplay

namespace FormalEVM.TestServiceFunds
open World World.Execution IR.Auto IR.Auto.ServiceReplay IR.Auto.ServiceReplay.Funds

-- Reject opcodes, not immediate data. Truncated PUSH is safe here too.
#guard noDelegate [0x60,0xf4,0x00]
#guard noDelegate [0x61,0xf4]
#guard !noDelegate [0x60,0xf4,0xf4]

-- A plan needs both checks. Neither an admissible supply nor an otherwise
-- clean runtime can compensate for failure of the other check.
private def site (code : Bytes) : Proof.Bundle.Item where
  target := 100
  init := []
  image := code
  limit := 10000
  paid := 1000

#guard Market.Replay.fundingCheck [site [0x60,0xf4]] [(0,2^256-1)]
#guard !Market.Replay.fundingCheck [site [0x60,0xf4,0xf4]] [(0,1)]
#guard !Market.Replay.fundingCheck [site []] [(0,2^256-1),(1,1)]

private def allocation : List (Address × Nat) := [(60,1000000)]
private def initial (code : Bytes) : State :=
  {ledger := {state := {}, balance := fun a => (allocation.lookup a).getD 0
              code := fun a => if a = 100 then code else []}}

private def funded : Request :=
  {frame := ⟨100,100,60,1,[],150000,false⟩,opening := some {},fee := some 2}

-- CALL to self pays the value from an already funded balance, with no
-- double credit. Gas is zero before the transfer stipend, so no recursion.
private def self : Bytes := [0x5f,0x5f,0x5f,0x5f,0x60,1,0x30,0x5f,0xf1,0x00]
private def send : Bytes := [0x5f,0x5f,0x5f,0x5f,0x60,1,0x60,101,0x5f,0xf1]
private def cancel : Bytes := send ++ [0x5f,0x5f,0xfd]

private def valid : Bool :=
  match driveJournal (initial self) [funded] with
  | some ([q],k) => q.receipt.exit.success && k.ledger.balance 100 == 1 &&
    q.receipt.observed.map (·.kind) == [.call 1]
  | _ => false

-- Parent revert must roll back both transfers. The caller still pays the
-- actual gas bill and recovers the unspent part.
private def rolledBack : Bool :=
  match driveJournal (initial cancel) [funded] with
  | some ([q],k) =>
    let cost := funded.used q.receipt (funded.before (initial cancel))
    q.receipt.exit == .reverted [] && cost > 0 && cost < funded.limit &&
      k.ledger.balance 60 == 1000000 - cost * 2 && k.ledger.balance 100 == 0 &&
      k.ledger.balance 101 == 0 && q.receipt.observed.map (·.exit) == [.returned []]
  | _ => false

-- A delegate to the same code address inherits msg.value even after
-- the caller has already paid away all its ETH. SELFBALANCE routes
-- the empty account to a successful STOP in the delegate.
private def delegate : Bytes := [0x47,0x15,0x60,23,0x57] ++ send ++
  [0x5f,0x5f,0x5f,0x5f,0x30,0x5a,0xf4,0x00,0x5b,0x00]
private def inherited : Bool :=
  let j := initial delegate
  match Batch.FrameReplay.run (funded.credit j) funded.frame with
  | some r =>
    match r.children with
    | [(.call 1,_),(.delegateCall,.frame child f out _ _)] =>
      r.result.exit.success && out.exit.success && f.codeAt == f.owner && f.value == 1 &&
        child.ledger.balance f.owner == 0
    | _ => false
  | _ => false

#guard valid
#guard rolledBack
#guard inherited
#guard !noDelegate delegate

-- The checks are on the initial allocation and the image only. Requests,
-- receipts, final state and descendants remain universally quantified.
example {xs qs k} (played : driveJournal (initial self) xs = some (qs,k)) :
    ∀ q ∈ qs, ∀ ⦃s f⦄, Coverage.Descendant q.entry q.frame s f →
      f.value ≤ s.ledger.balance f.owner ∧ s.ledger.balance f.owner < EVM.modulus := by
  have small : total (initial self).ledger.balance < EVM.modulus :=
    Nat.lt_of_le_of_lt (total_lookup_le allocation) (by decide)
  exact (history small (by intro a; show noDelegate (if a = 100 then self else []) = true
                           split <;> decide) played).2

end FormalEVM.TestServiceFunds
