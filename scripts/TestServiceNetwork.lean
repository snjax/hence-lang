import Hence.IR.Auto.ServiceNetwork
import Hence.Proof.Bundle
import Hence.Market.InputBook
import Hence.Market.StateHistory

namespace Hence.TestServiceNetwork
open World World.Execution IR.Auto.ServiceReplay Proof

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

private def sender : Address := 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266
private def owner : Address := 0xe7f1725e7734ce288f8367e1bb143e90bb3f0512
private def boot (bs : Bytes) : Bytes :=
  [52,96,13,87,96,bs.length.toUInt8,128,96,17,95,57,95,243,91,95,95,253] ++ bs
private def leaf : Bundle.Item :=
  {target := 0x5fbdb2315678afecb367f032d93f642f64180aa3, init := boot [0],
   image := [0], limit := 53515, paid := 53515}
private def host : Bundle.Item :=
  let code := [0x5f,0x5f,0x5f,0x5f,0x5f,0x73] ++ EVM.write 20 leaf.target.val ++ [0x5a,0xf1,0]
  {target := owner, init := boot code, image := code, limit := 59565, paid := 59565}
private def initial : Bundle.Ledger := {state := {}}

private theorem direct : Bundle.Certified sender 0 [leaf,host] := by certify_bundle

-- Arbitrary calldata, sender, gas, static flag, opening and outer discard.
-- No run, child or receipt assumption, including for an empty request list.
example {xs : List Request} (fit : ∀ i ∈ xs, i.free ∧
    i.frame.owner = owner ∧ i.frame.codeAt = owner) :
    ∃ qs k last, driveJournal (Bundle.result initial [leaf,host]) xs = some (qs,k) ∧
      qs.map (fun q => (q.frame,q.keep)) = xs.map (fun i => (i.frame,i.keep)) ∧
      Recorded host.image owner (fun _ _ => True) host.post qs last ∧
      k.ledger.state.current owner = last.current ∧ ServiceNetwork.Observed [leaf,host] qs k :=
  (show ServiceNetwork host [leaf,host] (Bundle.result initial [leaf,host]) (fun _ _ => True)
    from by link_service direct).recorded
    (ServiceNetwork.freeCalls fun i h => ⟨(fit i h).1,(fit i h).2.1,(fit i h).2.2,fun _ => trivial⟩)

-- Omitting the real child, entering a precompile or allowing an unsupported
-- extra image must fail. A dynamic CALL cannot use the direct rule.
example : Bundle.Closed [host] = false := by native_decide
example : Bundle.Closed [{leaf with target := 1}] = false := by native_decide
example : ([host.image, leaf.image, [0xf0]] : List Bytes).all Coverage.accepts = false := by
  native_decide
private def market : Bundle.Item :=
  {target := owner, init := Market.init, image := Market.code, limit := Market.creationGas, paid := Market.creationGas}
example : Bundle.Closed [leaf,market] = false := by native_decide

private theorem deployed : Bundle.Certified sender 0 [leaf,market] := by
  have receipt : market.Receipt sender :=
    (Market.deploy sender.val owner.val [] Market.creationGas (by decide) (fun _ _ => False)).1
  certify_bundle

-- The alternate deployment exercises the gate, empty data, a selector
-- miss and every named group. With 114 gas the 115-gas gate itself fails.
open Market.Replay in
private def nextPartition : Bool := Id.run do
  let j := Bundle.result initial [leaf,market]
  let call := fun data => ({frame := ⟨owner,owner,sender,0,data,114,false⟩} : Request)
  let observedAs := fun (k : State) (data : Bytes) (expected : Next.Group) =>
    let i := call data
    Next.classify (i.credit k) i.frame == expected && Next.checkNext [] owner k i &&
      match Next.interaction [] owner k i, driveJournal k [i] with
      | some (some o), some ([q],_) =>
        o.exit == .exception && o.gasLeft == 0 && o.exit == q.receipt.exit && q.receipt.gasLeft == 0
      | _, _ => false
  if Next.selectors.length != 34 || !observedAs j [] .receive || !observedAs j [0] .miss ||
      !observedAs {j with ledger.state.transient := fun _ _ => 1} [] .locked then return false
  for (tag,kind) in Next.selectors do
    let data := EVM.write 4 tag
    if !observedAs j data kind || !observedAs j (data ++ [0xaa,0xbb]) kind ||
        Next.classify j (call (data.take 3)).frame != .miss then return false
  let i := call (EVM.write 4 (Exchange.entry .approve).tag ++ EVM.write 32 leaf.target.val ++ EVM.write 32 7)
  return !Next.checkNext [] owner j i && Next.checkNext [sender.val,leaf.target.val] owner j i

example : nextPartition = true := by native_decide

-- Use the standalone theorem on a different deployment from the receipt fixture.
-- Any finite input list is allowed, including one with an inadmissible suffix.
example : ServiceRoots.Prefixes [leaf,market] (Bundle.result initial [leaf,market])
    (Market.Replay.Results Market.serviceSpec.result [market] [leaf,market] sender []
      (Bundle.result initial [leaf,market])) ∧
    Market.Replay.Book.Participants Market.serviceSpec.result [market] [leaf,market] sender []
      (Bundle.result initial [leaf,market]) ∧
    Market.Replay.Next.AfterPrefixes [market] [leaf,market] sender []
      (Bundle.result initial [leaf,market]) ∧
    Market.Replay.Next.Sequences Market.serviceSpec.result [market] [leaf,market] sender []
      (Bundle.result initial [leaf,market]) ∧
    Market.Replay.Next.Mixed Market.serviceSpec.result [market] [leaf,market] sender []
      (Bundle.result initial [leaf,market]) := by
  have free : Bundle.Free initial [leaf,market] := fun _ _ => ⟨rfl,rfl⟩
  have dep := deployed.deployed initial free
  have linked (d : Bundle.Item) (m : d ∈ [leaf,market]) :
      ServiceNetwork d [leaf,market] (Bundle.result initial [leaf,market]) Coverage.Ordinary :=
    ServiceNetwork.dynamic deployed free m (extra := []) (fun _ _ => .inl rfl) (by native_decide)
  have h := Market.delivery.networks (roots := [market]) (creator := sender) (tokens := [])
    dep.installed linked (List.subset_cons_of_subset _ (List.Subset.refl _))
    (List.forall_mem_cons.mpr ⟨⟨rfl,rfl⟩,List.forall_mem_nil _⟩) (List.forall_mem_nil _)
  have small : Funds.total (Bundle.result initial [leaf,market]).ledger.balance < EVM.modulus := by
    rw [dep.balances]
    exact Nat.lt_of_le_of_lt (Funds.total_lookup_le []) (by decide)
  exact (h.2.2 small (Funds.of_plan dep (fun _ => rfl) (by native_decide))).2.2

-- Input-only tests. Accept all twelve local endpoints, support token calls
-- and discard, reject every other market selector and the receive path.
private def addresses := [sender.val,owner.val,leaf.target.val]
private def coin : Bundle.Item := {leaf with image := Token.code, init := Token.init}
private def sample (m : Exchange.Method) (x : Nat := owner.val) (target : Address := owner) : Request :=
  {frame := ⟨target,target,sender,0,EVM.write 4 (Exchange.entry m).tag ++
    [x,sender.val,1].flatMap (EVM.write 32),100000,false⟩}
private def accepts (xs : List Request) :=
  Market.Replay.Book.preflight addresses [market] [coin,market] [coin.target] xs

-- Only well-typed ABI addresses enter the candidate book. A discarded
-- approval still requires its spender. Padding does not add addresses.
open Market.Replay.Book in
example :
    let data := fun words : List Nat =>
      EVM.write 4 (EVM.methodID "ethToTokenTransferInput(uint256,uint256,address)") ++
        words.flatMap (EVM.write 32)
    let discarded := {sample .approve 567 coin.target with keep := false}
    let who := fromInputs sender [coin,market] [discarded]
    addressArgs (data [5,11,33,44]) = [33] ∧ addressArgs (data [5,11]) = [] ∧
    addressArgs (data [5,11,2^160]) = [] ∧ addressArgs [0,0,0] = [] ∧
    who = [0,sender.val,coin.target.val,owner.val,567] ∧
    admitsInputs [market] [coin,market] sender [coin.target] (Bundle.result initial [coin,market])
      [discarded] = true := by native_decide

example : Market.Replay.Book.ready addresses sender = true := by native_decide
example : accepts ((Exchange.rows.take 12).map (fun m => sample m) ++
    [{sample .approve with keep := false},sample .transferFrom owner.val coin.target]) = true := by
  native_decide
example : (Market.Operation.all.countP fun m =>
    let data := EVM.write 4 m.row.tag ++ [owner.val,sender.val,1,1,1,1].flatMap (EVM.write 32)
    Market.Replay.localInput {(sample .name).frame with data := data}) = 12 := by native_decide
example :
    let i := sample .approve
    [sample .approve 567,sample .approve 567 coin.target,sample .approve (2^160),
     {i with frame.sender := 567},{i with frame.value := 1},{i with fee := some 0},
     {i with frame.codeAt := coin.target},{i with frame.data := []},{i with frame.data := [0]},
     sample .getEthToTokenInputPrice].all (fun r => !accepts [r]) = true := by native_decide

-- An unlisted token key can only pass the execution-only check at the
-- last step. Auditing also checks discarded frames and runs out of fuel
-- on nonlocal code if there is no budget for the probe.
open Market.Replay in
private def schedules : Bool := Id.run do
  let j := Bundle.result initial [coin,market]
  let pool := {sample .approve with frame.gas := 114}
  let token := {sample .approve owner.val coin.target with keep := false}
  let missing := sample .approve 567 coin.target
  let series := Series.checks (fun _ _ => none) (fun _ _ => true) (fun _ => false) j
  let admit := fun who k =>
    Next.checkSchedule who [market] [coin,market] sender [coin.target] k
  let check := admit addresses j
  let full := Next.checkCovered addresses [market] [coin,market] sender [coin.target] j
  return series [pool] && !series [pool,token] && check [] && check [pool,token,pool] &&
    check [pool,missing] && !check [pool,missing,pool] &&
    full [] && full [pool,token,pool] && full [pool,token] &&
    !full [missing] && !full [pool,missing] && !full [{missing with keep := false}] &&
    !full [pool,missing,pool] && !Book.checkFrames addresses [market] [coin.target] 0 j pool &&
    !admit [owner.val] j [pool] && !check [token,{pool with frame.value := 1}] &&
    !check [pool,{token with frame.value := 1}] && !check [pool,{token with frame.codeAt := owner}] &&
    !check [pool,sample .approve owner.val sender] &&
    !admit addresses {j with ledger.code := fun _ => [0xf0]} [token]

example : schedules = true := by native_decide

open Market.Replay in
-- A peer approves a hard-coded spender on the token and then reverts.
-- Checking execution alone passes. Both audits see the rolled-back approval.
private def hiddenSpender : Bool := Id.run do
  let key := EVM.write 4 (EVM.methodID "approve(address,uint256)")
  let code := [0x63] ++ key ++ [0x60,224,0x1b,0x5f,0x52,0x61,2,55,0x60,4,0x52,
    0x60,1,0x60,36,0x52,0x5f,0x5f,0x60,68,0x5f,0x5f,0x73] ++
    EVM.write 20 coin.target.val ++ [0x5a,0xf1,0x50,0x5f,0x5f,0xfd]
  let peer := {coin with target := owner, image := code}
  let plan := [coin,peer]
  let j := Bundle.result initial plan
  let request : Request := {frame := ⟨owner,owner,sender,0,[],150000,false⟩}
  let shown := {request with frame.data := key ++ EVM.write 32 567 ++ EVM.write 32 1}
  let who := Book.fromInputs sender plan [request]
  let some ([q],_) := driveJournal j [request] | return false
  let [child] := q.receipt.observed | return false
  return q.receipt.exit == .reverted [] && child.frame.owner == coin.target &&
    child.exit == .returned (EVM.write 32 1) && !who.contains 567 &&
    Next.checkSchedule who [] plan sender [coin.target] j [request] &&
    !Book.covers who [] [coin.target] [q] &&
    !Book.admitsInputs [] plan sender [coin.target] j [request] &&
    Book.admitsInputs [] plan sender [coin.target] j [shown]

example : hiddenSpender = true := by native_decide

-- Synthetic observations test footprint extraction, including a discarded
-- parent and reverted child. An actual audit also requires driveJournal.
private def nested (i : Request) :=
  let j := Bundle.result initial []
  let q : RecordedCall := ⟨j,(sample .name).frame,⟨j,.reverted [],0,
    [⟨.call 0,i.frame,.reverted [],0⟩]⟩,false⟩
  Market.Replay.Book.covers addresses [market] [coin.target] [q]

example : [owner,coin.target].all (fun x =>
    nested (sample .approve owner.val x) && !nested (sample .approve 567 x)) = true := by native_decide

-- Real dynamic code and a second linked runtime. The only descendant
-- premise concerns native precompiles. No images or outcomes are supplied.
example {scope : LP.Scope} {xs : List Request} (sep : LP.Separate scope)
    (fit : Eligible owner (Market.Replay.Inputs scope) Coverage.Ordinary
      (Bundle.result initial [leaf,market]) xs) :
    ∃ qs k last u, driveJournal (Bundle.result initial [leaf,market]) xs = some (qs,k) ∧
      Market.Audit scope DSL.empty (qs.map (RecordedCall.pack Exchange.Invocation.mk)) u ∧
      DSL.Exchange.Valid u ∧ DSL.Ambient.Clean u ∧ Exchange.Represents scope last u ∧
      k.ledger.state.current owner = last.current ∧ ServiceNetwork.Observed [leaf,market] qs k := by
  have net : ServiceNetwork market [leaf,market]
      (Bundle.result initial [leaf,market]) Coverage.Ordinary := by link_service deployed
  obtain ⟨qs,k,last,ran,_,record,slots,history⟩ := net.recorded fit
  have recorded : Market.Recorded scope owner market.post
      (qs.map (RecordedCall.pack Exchange.Invocation.mk)) last := by repack_service record
  obtain ⟨u,audit,valid,clean,post⟩ :=
    (Market.delivery.many sender.val market.limit [] (by decide) sep recorded).2
  exact ⟨qs,k,last,u,ran,audit,valid,clean,post,slots,history⟩

-- An independent historical certificate has a different admission shape.
example {scope : LP.Scope} {st qs last}
    (record : Recorded Exchange.code owner
      (fun j f => j.ledger.balance f.owner < EVM.modulus ∧
        ∀ m, Exchange.Decodes m (Pure.input f) →
          Exchange.Uses scope (context j f) (Pure.input f) m) st qs last) :
    Exchange.Recorded scope owner st (qs.map (RecordedCall.pack Exchange.Invocation.mk)) last := by
  repack_service record

-- Neither an omitted domain proof nor a change to the outer rollback bit
-- can be supplied by repacking a structurally similar receipt.
example {scope : LP.Scope} {st qs last}
    (_record : Recorded Market.code owner (fun _ _ => True) st qs last)
    (_full : Recorded Market.code owner (Market.Replay.Inputs scope) st qs last) : True := by
  fail_if_success
    have : Market.Recorded scope owner st (qs.map (RecordedCall.pack Exchange.Invocation.mk)) last :=
      by repack_service _record
  fail_if_success
    have : Market.Recorded scope owner st (qs.map (RecordedCall.pack
        (fun j f a keep => Exchange.Invocation.mk j f a (!keep)))) last :=
      by repack_service _full
  trivial

end Hence.TestServiceNetwork
