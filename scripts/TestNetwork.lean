import FormalEVM.World.CodeNetwork

namespace FormalEVM.TestNetwork
open World World.Execution World.Execution.Coverage

private def host : Address := 123
private def peer : Address := 66

-- CALL(address(this)) with no value and empty data.
private def self : Bytes := [0x5f, 0x5f, 0x5f, 0x5f, 0x5f, 0x30, 0x5a, 0xf1, 0]
private def call (target : UInt8) : Bytes :=
  [0x5f, 0x5f, 0x5f, 0x5f, 0x5f, 0x60, target, 0x5a, 0xf1]
private def view : Bytes := [0x5f, 0x5f, 0x5f, 0x5f, 0x60, 66, 0x5a, 0xfa, 0]
private def delegate : Bytes := [0x5f, 0x5f, 0x5f, 0x5f, 0x60, 123, 0x5a, 0xf4, 0]

private def execute (code : Bytes) (gas : Nat) (remote : Bytes := []) :=
  let j : State := {ledger := {state := {}, code := fun a => if a = host then code else remote},
                    warm := fun _ => true}
  let f : Frame := ⟨host, host, 12, 0, [], gas, false⟩
  (run j f).map fun o => (o.exit, o.observed.map fun v =>
    (v.kind, v.frame.owner, v.frame.codeAt, v.exit))

-- A self-call costs 114 gas before forwarding. With 128 gas the child
-- enters, runs the setup, and faults before it can enter a grandchild.
example : catalog [(host, self)] = true := by native_decide
example : execute self 0 = some (.exception, []) := by native_decide
example : execute self 128 = some (.returned [], [(.call 0, host, host, .exception)]) := by
  native_decide
example : execute self 244 = some (.returned [],
    [(.call 0, host, host, .returned []), (.call 0, host, host, .exception)]) := by
  native_decide

-- The callback executes the host's code on the peer's storage.
example : catalog [(host, call 66), (peer, delegate)] = true := by native_decide
example : execute (call 66) 245 delegate = some (.returned [],
    [(.call 0, peer, peer, .returned []), (.delegateCall, peer, host, .exception)]) := by
  native_decide

-- A reverted child still produces a receipt for this static call.
example : execute view 240 [0x5f, 0x5f, 0xfd] =
    some (.returned [], [(.staticCall, peer, peer, .reverted [])]) := by native_decide

-- Reaching a second target after an earlier child returned also matters.
example : execute (call 66 ++ call 67) 500 [0] = some (.returned [],
    [(.call 0, peer, peer, .returned []), (.call 0, 67, 67, .returned [])]) := by native_decide
-- Coverage of the delegate's bytes at the wrong address cannot discharge
-- the membership requirement for the callback at the host.
example : (host, call 66) ∉ [(peer, call 66), (host, delegate)] := by native_decide
example : catalog [(host, call 66), (peer, [0x41])] = false := by native_decide
example : execute (call 66) 245 [0x41] = none := by native_decide
example : catalog [(host, call 66), (peer, [0xfe])] = true := by native_decide
example : execute (call 66) 245 [0xfe] =
    some (.returned [], [(.call 0, peer, peer, .exception)]) := by native_decide
example : catalog [(host, call 1), (1, [0])] = false := by native_decide
example : execute (call 66 ++ call 1) 500 [0] = none := by native_decide
example : execute (call 1) 0 [0] = some (.exception, []) := by native_decide

example {j f table} (cert : catalog table = true)
    (bound : ∀ ⦃k g⦄, Descendant j f k g → (g.codeAt, j.ledger.code g.codeAt) ∈ table) :
    (∃ a, run j f = some a) ∧ Children j f :=
  let covered := Network.of_catalog cert bound
  ⟨network_total covered, network_children covered⟩

end FormalEVM.TestNetwork
