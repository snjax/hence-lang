import FormalEVM.IR.Auto.Batch.ProjectReceipts

namespace TestProjectNetwork
open FormalEVM DSL.Fixed IR.Auto.Batch ProjectReplay
open World.Execution

-- Minimal approve(address,uint256) fixture. Save the amount at the spender's slot.
-- The relay copies the same calldata and calls the fixture at 303 (0x012f).
private def code := EVM.write 8 0x6024356004355500
private def relay := EVM.write 15 0x365f5f375f5f365f5f61012f5af100
private def image (rt : EVM.Bytes) : EVM.Bytes × EVM.Bytes :=
  ([0x60,rt.length.toUInt8,0x60,0x0a,0x5f,0x39,0x60,rt.length.toUInt8,0x5f,0xf3] ++ rt,rt)
private def images : Images := [image code, image code, image relay]
private def deploy : Transaction :=
  ⟨some 0,101,202,[],100000,54900,20,.returned code,[],[],[],[]⟩
private def token : Transaction := {deploy with deploy := some 1, target := 303, now := 10}
private def router : Transaction := {token with deploy := some 2, target := 404, used := 56412, result := .returned relay}
private def data := EVM.write 4 0x095ea7b3 ++ EVM.write 32 202 ++ EVM.write 32 12
private def approve : Transaction := ⟨none,101,303,data,100000,43456,15,.returned [],[],[],[],[]⟩
private def forward : Transaction := {approve with
    target := 404, used := 46098
    children := [⟨.call 0,404,303,data,.returned []⟩]}

private def go (xs : List Transaction) (roles : List (Nat × World.Address) := [(1,303)])
    (is : Images := images) := (locate is xs).any (ProjectNetwork.check is roles)
private def xs := [token,approve,deploy]
private def second := {token with target := 505}

#guard go xs
#guard binds (boot [] fun _ => .done 303) (fun a => [a]) [(1,303)] xs
#guard !binds (boot [] fun _ => .done 505) (fun a => [a]) [(1,303)] xs
#guard !binds (boot [] fun _ => .done 303) (fun a => [a]) [(2,303)] xs
#guard go [token,deploy]
#guard go [token,second,approve,deploy] [(1,303),(1,505)]
#guard go [token,second,approve,deploy] [(1,505)]
#guard (locate images xs).any fun d => d.peers.state.current 303 202 == 12
#guard !go [token,{approve with used := approve.used+1},deploy]
#guard !go [token,approve]
#guard !go xs [(0,303)]
#guard !go xs [(1,202)]
#guard !go xs [(1,303),(1,303)]
#guard !go xs [(3,303)]
#guard !go xs [(1,304)]
#guard !go xs [(1,303)] (images ++ [image [0xf0]])
#guard !go xs [(2,303)]
#guard !go xs [(3,304)] (images ++ [image []])

-- Only direct calls to this token before client creation become its opening history.
private def interleaved := [token,second,{approve with target := 505},approve,deploy,
  {approve with sender := 106,now := 30,input := EVM.write 4 0x095ea7b3 ++ EVM.write 32 106 ++ EVM.write 32 12}]
#guard go interleaved
#guard firstFailure images interleaved == none
#guard Bootstrap.starts 1 303 interleaved
#guard Bootstrap.starts 1 505 interleaved
#guard Bootstrap.before 303 interleaved == [(setup approve).frame]
#guard Bootstrap.before 505 interleaved == [(setup {approve with target := 505}).frame]
#guard !Bootstrap.starts 0 303 xs
#guard !Bootstrap.starts 2 303 xs
#guard !Bootstrap.starts 1 505 xs
#guard !Bootstrap.starts 1 303 [approve,token,deploy]
#guard !Bootstrap.starts 1 303 [deploy,token]
#guard !Bootstrap.starts 1 303 [token,token,deploy]
#guard !Bootstrap.starts 1 303 [token,{deploy with target := 303}]
#guard !Bootstrap.starts 1 303 [token,approve]

-- A real forwarding call is valid in the network and changes the token's storage.
-- The linear provider history rejects it. Hiding the child fails receipt replay.
private def nested := [token,router,forward,deploy]
#guard go nested
#guard (locate images nested).any fun d => d.peers.state.current 303 202 == 12
#guard !Bootstrap.starts 1 303 nested
#guard !go [token,router,{forward with children := []},deploy]

-- A second instance sees a valid direct call and a disjoint nested tree.
private def secondApprove := {approve with target := 505}
private def disjoint := [token,second,router,forward,secondApprove,deploy]
#guard go disjoint [(1,303),(1,505)]
#guard Bootstrap.starts 1 505 disjoint
#guard Bootstrap.before 505 disjoint == [(setup secondApprove).frame]
#guard !Bootstrap.starts 1 303 disjoint
#guard !go [token,second,router,{forward with children := []},deploy] [(1,505)]

-- A second relay reaches 303 only at depth two. Both levels appear in the
-- checked flat receipt, so checking only immediate children would be unsafe.
private def outerCode := EVM.write 15 0x365f5f375f5f365f5f6101945af100
private def extended := images ++ [image outerCode]
private def outer := {router with deploy := some 3,target := 606,result := .returned outerCode}
private def twice := {forward with
  target := 606,used := 48740
  children := ⟨.call 0,606,404,data,.returned []⟩ :: forward.children}
private def deep (call : Transaction) := [token,second,router,outer,call,deploy]
#guard go (deep twice) [(1,303),(1,505)] extended
#guard (locate extended (deep twice)).any fun d =>
  d.peers.state.current 303 202 == 12 && d.peers.state.current 505 202 == 0
#guard Bootstrap.starts 1 505 (deep twice)
#guard !Bootstrap.starts 1 303 (deep twice)
#guard !go (deep {twice with children := twice.children.take 1}) [(1,303)] extended

-- The same executable test used on the generated client and provider proofs.
private def executed (ts : List Transaction) (test : ProjectNetwork.Test := fun _ _ => true)
    (roles : List (Nat × World.Address) := [(1,303),(2,404)]) :=
  ProjectNetwork.replay (image code).1 code [image code,image relay] roles ts test
private def live (t : Transaction) := [token,router,deploy,t]
#guard executed (live forward)
#guard executed interleaved (roles := [(1,303),(1,505)])
#guard !executed (live forward) (roles := [(1,303)])
#guard !executed (live forward) (fun _ _ => false)
#guard !executed (live {forward with children := []})
#guard !executed (live {forward with used := forward.used + 1})
#guard !executed (live {forward with result := .reverted []})
#guard !executed (live {forward with limit := 20000})
#guard !executed (live {forward with deploy := some 1})
#guard !executed (live {forward with input := []})
#guard !executed (live {forward with target := 202})

-- A successful child can be visible to evidence gathering without its
-- storage write surviving a failed ancestor. Use the actual CALL opcodes.
open IR.Auto IR.Auto.ServiceReplay
private def aborting := relay.dropLast ++ [0x5f,0x5f,0xfd]
private def staged (middle : EVM.Bytes) : State := {ledger := {
  «state» := {current := fun a i => if a = 303 ∧ i = 202 then 7 else 0}
  code := fun a => if a = 303 then code else if a = 404 then middle else outerCode}}

private def rollback (middle : EVM.Bytes) (outermost keep outerOk midOk : Bool)
    (expected : Nat) := Id.run do
  let req : ServiceReplay.Request := {toInvocation := setup (if outermost then twice else forward),keep}
  let next : ServiceReplay.Request := {toInvocation := setup approve,keep := false}
  let some ([q,r],_) := driveJournal (staged middle) [req,next] | return false
  let visits := q.receipt.observed
  let some child := visits.getLast? | return false
  return q.receipt.exit.success == outerOk && visits.length == (if outermost then 2 else 1) &&
    (visits.head?.map (·.exit.success)) == some midOk && child.frame.owner == 303 &&
    child.exit.success && ServiceRoots.Checks.footprint 303 [q] == [child.frame] &&
    r.entry.ledger.state.current 303 202 == expected

#guard rollback relay true true true true 12
#guard rollback relay true false true true 7
#guard rollback aborting true true true false 7
#guard rollback aborting false true false true 7
#guard !rollback aborting true true true false 12
#guard !rollback relay true false true true 12

-- The same two rollback rules are available for every source model.
example {α : Type} {l : LeafSpec α} {j p o s u v} (flow : l.Flow j p o s u v)
    (fail : o.exit.success = false) : o.pending = j ∧ v = s := by
  fail_if_success exact (show o.pending = j ∧ v = u from flow.rollback fail)
  exact flow.rollback fail

example {α : Type} {l : LeafSpec α} {q : RecordedCall} {qs s t}
    (h : Sequence l s (q :: qs) t) (drop : q.keep = false) : Sequence l s qs t :=
  h.discard (.inl drop)

#print axioms PairNetwork.visits
#print axioms Bootstrap.result
#print axioms Bootstrap.created
#print axioms ProjectNetwork.linked
#print axioms ProjectNetwork.complete
end TestProjectNetwork
