import FormalEVM.DSL.Fixed.Balances
import FormalEVM.DSL.Fixed.Peer
import FormalEVM.IR.Auto.ActionTable
import FormalEVM.IR.Auto.Batch.AddressMoves
import FormalEVM.IR.Auto.Batch.PairLayout
import FormalEVM.IR.Auto.Batch.PairMoves
import FormalEVM.IR.Auto.InferSends

open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer IR.Auto Batch FrameProof

interface Collateral {
  external transferFrom(address, address, uint256) : bool
}

-- Put the pair field first and interleave the book with scalars. The ABI
-- includes external calls and scalar updates alongside both kinds of moves.
contract Tickets (s, msg) {
  state permits : Nat[address, address]
  state asset : address
  state issued : Nat
  state tickets : Nat[address]
  state cap : Nat
  invariant sumsTo s.tickets s.issued
  event Moved(indexed address, indexed address, uint256)
  event Granted(indexed address, indexed address, uint256)

  constructor(token : address) => do
    require (token ≠ msg.self)
    return { asset := token }
  external deposit(n : uint256) => do
    requireTrue s.asset Collateral.transferFrom(msg.sender, msg.self, n)
    update s { tickets[msg.sender] += n, issued += n }
  view budget(who : address, delegate : address) : uint256 => s.permits who delegate
  external grant(delegate : address, n : uint256) : bool =>
    update s { permits[msg.sender, delegate] = n }
    emit Granted(msg.sender, delegate, n)
  external give(dst : address, n : uint256) =>
    update s { tickets[dst] += n, tickets[msg.sender] -= n }
  external spend(owner : address, dst : address, n : uint256) : bool =>
    update s { tickets[owner] -= n, tickets[dst] += n, permits[owner, msg.sender] -= n unless max }
    emit Moved(owner, dst, n)
  view quantity(holder : address) : uint256 => s.tickets holder
  external spendAlways(owner : address, dst : address, n : uint256) =>
    update s { permits[owner, msg.sender] -= n, tickets[dst] += n, tickets[owner] -= n }
  external pay(dst : address, n : uint256) : bool =>
    update s { tickets[msg.sender] -= n, tickets[dst] += n }
    emit Moved(msg.sender, dst, n)
  external authorize(delegate : address, n : uint256) =>
    update s { permits[msg.sender, delegate] = n }
  external configure(n : uint256) => update s { cap = n }
}

namespace Tickets
def book := pair_book Tickets.State
def limits := pair_field Tickets.State
def scalarSlots := pair_prefix Tickets.State
def sample : State := {
  asset := 7, issued := 9, cap := 19
  permits := fun u v => 10 * u + v
  tickets := fun i => if i = 2 then 9 else 0 }
#guard scalarSlots sample == [7, 9, 19]
#guard book sample 2 == 9
#guard limits sample 2 3 == 23
-- Partition the same way as the compiler, with indices local to each group.
def sends := infer_sends methods using scalarSlots with_book book
#guard sends.map (·.name) == ["deposit"]
def locals := methods.filter fun d => !(sends.any fun r => r.name == d.header.name)
def reads := locals.filter fun d => d.header.view
def getters := infer_pair_reads reads using limits
#guard getters == [0]
#guard (pick reads getters).map (·.header.name) == ["budget"]
#guard (infer_address_read_rows reads using scalarSlots with_book book) == [1]

def actions := locals.filter fun d => !d.header.view
def ids := infer_pair_moves actions using book with_pairs limits with_events events
#guard ids == [0, 2, 3, 5]
def plans := infer_pair_plans (pick actions ids) using book with_pairs limits with_events events
#guard plans.map (·.header.name) == ["grant", "spend", "spendAlways", "authorize"]
#guard plans.map (·.header.outputs) == [[.scalar .bool], [.scalar .bool], [], []]
-- Column 2 in a pair plan is the permission, independent of scalar layout.
#guard plans.map (·.writes) == [[(2, .arg 1)], [(2, .temp 0)], [(2, .temp 0)], [(2, .arg 1)]]
#guard plans.map (·.tests) ==
  [[], [.subFinite (.slot 2) (.arg 2)], [.sub (.slot 2) (.arg 2)], []]
#guard plans.map (·.logs.map (·.event.name)) == [["Granted"], ["Moved"], [], []]
#guard plans.map (·.logs.map (·.values)) ==
  [[[.caller, .arg 0, .arg 1]], [[.arg 0, .arg 1, .arg 2]], [], []]
#guard (infer_pair_moves actions using book with_pairs limits with_events []) == [3, 5]

def direct := infer_address_moves actions using book with_events events
#guard direct == [1, 4]
def routes := infer_move_plans (pick actions direct) using book with_events events
#guard routes.map (·.header.name) == ["give", "pay"]
#guard routes.map (·.header.outputs) == [[], [.scalar .bool]]
#guard routes.map (·.logs.map (·.values)) == [[], [[.caller, .arg 0, .arg 1]]]
def ordinary := actions.zipIdx.filterMap fun (d, i) =>
  if (direct ++ ids).contains i then none else some d
#guard ordinary.map (·.header.name) == ["configure"]
#guard (infer_updates ordinary using scalarSlots).map (·.writes) == [[(2, .arg 0)]]

-- Observe the semantic difference between the two debit modes at max.
def runSpend (always : Bool) (dst n budget : Nat) :=
  let d := if always then methods[6] else methods[4]
  let s := {sample with permits := fun x y => if x = 2 ∧ y = 3 then budget else 0}
  match d.admit s ⟨3, 9, 0⟩ [2, dst, n] with
  | .done r => some (r.values, r.state.tickets 2, r.state.tickets 4, r.state.permits 2 3)
  | _ => none
#guard runSpend false 4 5 (2^256 - 1) == some ([1], 4, 5, 2^256 - 1)
#guard runSpend true 4 5 (2^256 - 1) == some ([], 4, 5, 2^256 - 6)
#guard runSpend false 2 5 7 == some ([1], 9, 0, 2)
#guard runSpend false 2 5 4 == none
#guard runSpend true 2 10 10 == none

def invalid : List (Endpoint State) := api (s, msg) {
  view reversed(x : address, y : address) : uint256 => s.permits y x
  view wrongType(x : uint256, y : address) : uint256 => s.permits x y
  view shifted(x : address, y : address) : uint256 => s.permits x y + 1
  external inverted(dst : address, n : uint256) =>
    update s { permits[dst, msg.sender] = n }
  external wrongKeys(owner : address, dst : address, n : uint256) : bool =>
    update s { tickets[owner] -= n, tickets[dst] += n, permits[msg.sender, owner] -= n unless max }
  external changed(dst : address, n : uint256) =>
    update s { permits[msg.sender, dst] = n, cap = n }
  external corrupted(owner : address, dst : address, n : uint256) =>
    update s { tickets[owner] -= n, tickets[dst] += n, permits[owner, msg.sender] -= n, issued = n }
  external changedBook(dst : address, n : uint256) =>
    update s { permits[msg.sender, dst] = n, tickets[dst] = n }
  external changedPairs(dst : address, n : uint256) =>
    update s { tickets[msg.sender] -= n, tickets[dst] += n, permits[msg.sender, dst] = n }
  external wiped(dst : address, n : uint256) =>
    return {«state» := {s with permits := fun x y => if x = msg.sender ∧ y = dst then n else 0}}
}
#guard (infer_pair_reads invalid using limits).isEmpty
#guard (infer_pair_moves invalid using book with_pairs limits with_events events).isEmpty
#guard (infer_address_moves invalid using book with_events events).isEmpty
#guard_msgs (drop info) in
#check_failure (infer_pair_plans (pick invalid [3]) using book with_pairs limits with_events events)
#guard_msgs (drop info) in
#check_failure (infer_pair_plans (pick invalid [9]) using book with_pairs limits with_events events)

-- The ordinary layout must reject the pair field. The extended layout
-- requires exactly one table of each arity.
structure Ambiguous where
  funds : Nat → Nat
  grants : Nat → Nat → Nat
  other : Nat → Nat → Nat

#guard_msgs (drop info) in
#check_failure (address_prefix Tickets.State)
#guard_msgs (drop info) in
#check_failure (pair_prefix Ambiguous)
end Tickets
