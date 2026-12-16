import FormalEVM.DSL.Fixed.Balances
import FormalEVM.DSL.Fixed.Peer
import FormalEVM.IR.Auto.ActionTable
import FormalEVM.IR.Auto.Batch.AddressMoves
import FormalEVM.IR.Auto.InferSends

open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer IR.Auto Batch FrameProof

interface Collateral {
  external transferFrom(address, address, uint256) : bool
}

contract MoveVault (s, msg) {
  state asset, manager : address
  state issued, cap : Nat
  state tickets : Nat[address]
  invariant sumsTo s.tickets s.issued

  constructor(token : address) => return { asset := token, manager := msg.sender }
  external deposit(n : uint256) => do
    requireTrue s.asset Collateral.transferFrom(msg.sender, msg.self, n)
    update s { tickets[msg.sender] += n, issued += n }
  external transfer(dst : address, n : uint256) : bool =>
    update s { tickets[msg.sender] -= n, tickets[dst] += n }
  view balanceOf(holder : address) : uint256 => s.tickets holder
  external configure(operator : address, n : uint256) => do
    require (msg.sender = s.manager)
    update s { manager = operator, cap = n }
}

namespace MoveVault
def accountBase := address_field MoveVault.State
def scalarSlots := address_prefix MoveVault.State
def moves := infer_address_moves methods using accountBase with_events events
#guard moves == [1]
def plans := infer_move_plans (pick methods moves) using accountBase with_events events
#guard plans.map (·.header.canonical) == ["transfer(address,uint256)"]
#guard plans.map (·.header.outputs) == [[.scalar .bool]]
#guard plans.all (fun r => r.writes.isEmpty && r.tests.isEmpty && r.logs.isEmpty)
#guard (infer_sends methods using scalarSlots with_book accountBase).map (·.name) == ["deposit"]
#guard (infer_updates (pick methods [3]) using scalarSlots).map (·.writes) ==
  [[(1, .arg 0), (3, .arg 1)]]

-- A self-payment still checks the debit. The credit must observe that debit
-- even at the uint256 limit, and no unrelated account may change.
def runMove (dst n : Nat) :=
  let s : State := { issued := 2^256 - 1, tickets := fun k => if k = 5 then 2^256 - 2 else if k = 7 then 1 else 0 }
  match methods[1].admit s ⟨5,9,0⟩ [dst,n] with
  | .done r => some (r.values, r.state.issued, r.state.tickets 5, r.state.tickets 6, r.state.tickets 7)
  | _ => none
#guard runMove 5 (2^256 - 2) == some ([1], 2^256 - 1, 2^256 - 2, 0, 1)
#guard runMove 5 (2^256 - 1) == none
#guard runMove 6 (2^256 - 2) == some ([1], 2^256 - 1, 0, 2^256 - 2, 1)
#guard runMove (2^160) 0 == none
end MoveVault

-- The book may precede the prefix fields. Neither the method names nor
-- the order of the two deltas identify which field is debited.
contract CertificateLedger (s, msg) {
  state units : Nat[address]
  state total : Nat
  invariant sumsTo s.units s.total
  event Moved(indexed address, indexed address, uint256)

  external send(to : address, amount : uint256) =>
    update s { units[to] += amount, units[msg.sender] -= amount }
      emit Moved(msg.sender, to, amount)
  external give(who : address, x : uint256) =>
    update s { units[msg.sender] -= x, units[who] += x }
  external pay(to : address, amount : uint256) : bool =>
    update s { units[to] += amount, units[msg.sender] -= amount }
      emit Moved(msg.sender, to, amount)
}

namespace CertificateLedger
def book := address_field CertificateLedger.State
def ids := infer_address_moves methods using book with_events events
#guard ids == [0,1,2]
def routes := infer_move_plans (pick methods ids) using book with_events events
#guard routes.map (·.header.name) == ["send", "give", "pay"]
#guard routes.map (·.header.outputs) == [[], [], [.scalar .bool]]
#guard routes.map (·.logs.map (·.event.name)) == [["Moved"], [], ["Moved"]]
#guard routes.map (·.logs.map (·.values)) ==
  [[[.caller, .arg 0, .arg 1]], [], [[.caller, .arg 0, .arg 1]]]
#guard (infer_address_moves methods using book with_events []) == [1]

-- Identical moves in one API keep their own ABI success data and events.
def outcomes (dst n : Nat) :=
  let s : State := { total := 7, units := fun k => if k = 5 then 7 else 0 }
  methods.map fun d =>
    match d.admit s ⟨5,9,0⟩ [dst,n] with
    | .done r => some (r.values, r.state.units 5, r.state.units 6, r.logs.map DSL.Fixed.Log.values)
    | _ => none
#guard outcomes 5 7 == [some ([],7,0,[[5,5,7]]), some ([],7,0,[]), some ([1],7,0,[[5,5,7]])]
#guard outcomes 6 7 == [some ([],0,7,[[5,6,7]]), some ([],0,7,[]), some ([1],0,7,[[5,6,7]])]
#guard outcomes 5 8 == [none, none, none]

def invalid : List (Endpoint State) := api (s, msg) {
  external explicitValue(to : address, n : uint256) : bool => do
    let moved ← transferUnits s.units msg.sender to n
    return {«state» := {s with units := moved}, values := [0]}
  external backwards(to : address, n : uint256) =>
    update s { units[to] -= n, units[msg.sender] += n }
  external wrongType(to : uint256, n : uint256) =>
    update s { units[msg.sender] -= n, units[to] += n }
  external wrongAmount(to : address, _n : uint256) =>
    update s { units[msg.sender] -= 1, units[to] += 1 }
  external changed(to : address, n : uint256) : bool =>
    update s { units[msg.sender] -= n, units[to] += n, total = n }
  external ignored(to : address, n : uint256) => do
    let _ ← transferUnits s.units msg.sender to n
    return {«state» := s}
  external extra(to : address, n : uint256) => do
    require (0 < n)
    update s { units[msg.sender] -= n, units[to] += n }
}
#guard (infer_address_moves invalid using book with_events events).isEmpty
#guard_msgs (drop info) in
#check_failure (infer_move_plans (pick invalid [4]) using book with_events events)
#guard_msgs (drop info) in
#check_failure (infer_move_plans methods using book with_events [])
#guard_msgs (drop info) in
#check_failure (infer_move_plans methods using CertificateLedger.State.total with_events events)
end CertificateLedger
