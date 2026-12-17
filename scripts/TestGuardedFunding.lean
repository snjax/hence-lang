import FormalEVM.IR.Auto.Batch.GuardedFunding
import FormalEVM.IR.Auto.Batch.GuardedUniversal

namespace FormalEVM.TestGuardedFunding
open World World.Execution IR.Auto IR.Auto.Batch IR.Auto.ServiceReplay PairProxy Proof.Account.Proxy

-- Concrete funding checks supply the same admission rule as the symbolic
-- case. They cannot be replayed against a different starting ledger.
example {α β : Type} {left : Model α} {right : Model β} {extend : α → β}
    {d : Config} {addr : Address} {j _k : State} {xs : List Request} {origin : α}
    (h : Delivers left right d extend)
    (code : Implementations d addr left.code right.code j.ledger)
    (host : j.ledger.code addr = d.gatedRuntime)
    (ok : apart (footprint left right xs) = true) (funds : funding addr j xs = true)
    (initial : Tracks left right (PairScope.scope (footprint left right xs)) (.inl origin) (project j addr))
    (ready : ReadySeries left right extend d addr (footprint left right xs) j xs origin) :
    GatedExecutes left right extend d addr (footprint left right xs) j xs (.inl origin) := by
  have admitted := PayableRequests.ofFunding funds
  fail_if_success have _ : PayableRequests addr _k xs := admitted
  fail_if_success have _ : Requests addr xs := admitted
  exact h.payableSeries code host ok (admitted.inputs left right) initial DSL.Fixed.History.nil ready

-- Return (SELFBALANCE << 8) + CALLVALUE from the delegated implementation.
private def observe : Bytes :=
  [0x47,0x60,8,0x1b,0x34,0x01,0x5f,0x52,0x60,32,0x5f,0xf3]

private def host : Address := 201
private def admin : Address := 202
private def initial (wide : Bool) (amount : Nat) : State :=
  let cfg : Config := ⟨admin,601,602,wide⟩
  {ledger := {state := {}
              balance := fun a => if a == admin then amount else if a == host then 50 else 0
              code := fun a => if a == host then cfg.gatedRuntime else if a == cfg.first then observe else []}}

private def upgrade : Request :=
  {frame := ⟨host,host,admin,20,[0xd5,0x5e,0xc6,0x97],30000,false⟩
   opening := some {}, fee := some 2}

private def probe (n : Nat) : Request :=
  {frame := ⟨host,host,admin,n,[],30000,false⟩, opening := some {}}

private def check (wide : Bool) : Bool := Id.run do
  let amount := upgrade.limit * 2 + upgrade.frame.value
  let j := initial wide amount
  let some ([u,p],k) := driveJournal j [upgrade,probe 11] | return false
  let fee := upgrade.used u.receipt (upgrade.before j) * 2
  let left := amount - fee
  -- The administrator can fund this invocation but cannot attach ETH
  -- to upgrade(). Revert rolls back the credit while retaining the fee.
  return u.receipt.exit == .reverted [] && u.entry.ledger.balance host == 70 &&
    u.entry.ledger.balance admin == 0 && fee > 0 && fee < upgrade.limit * 2 &&
    p.entry.ledger.balance host == 61 && p.entry.ledger.balance admin == left - 11 &&
    p.receipt.exit == .returned (EVM.write 32 (61 * 256 + 11)) &&
    k.ledger.balance host == 61 && k.ledger.balance admin == left - 11 &&
    k.ledger.state.current host tag == 0 &&
    funding host j [upgrade,probe left] && !funding host j [upgrade,probe (left + 1)] &&
    funding host j [probe (left + 1)] && !funding host (initial wide (amount - 1)) [upgrade] &&
    !funding host (initial wide 0) [probe 1] &&
    funding host j [{probe 1 with keep := false},probe amount] &&
    !funding host j [probe 1,probe amount] &&
    !funding host j [{upgrade with keep := false}] &&
    !funding host j [{upgrade with opening := none, fee := none}] &&
    !funding host j [{probe 1 with frame := {(probe 1).frame with readOnly := true}}] &&
    !funding host j [{probe 1 with frame := {(probe 1).frame with codeAt := admin}}]

#guard check false
#guard check true

end FormalEVM.TestGuardedFunding
