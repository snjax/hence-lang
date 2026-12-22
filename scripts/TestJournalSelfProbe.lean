import Hence.CurveLP.Arguments
import Hence.IR.Auto.Batch.JournalClosed
import Hence.DSL.ThreePool.Contract
import Hence.CurveLP.Headers
import Hence.CurveLP.Text
import Hence.IR.Auto.Batch.ProjectInputs
import Hence.CurveLP.Replay
import Hence.CurveLP.Code
import Hence.Token.Image
import Hence.ThreePool.Code

/-! Probe the live issuer at the boundary between a recursive STATICCALL,
    an ordinary rejected request, and a native child outside World.Execution.run. -/
namespace Hence.TestJournalSelfProbe
open World World.Execution IR.Auto IR.Auto.Batch ServiceReplay JournalReplay

private def boot : Except String Deployment := do
  let images := [(ThreePool.init,ThreePool.code),(Token.init,Token.code),(CurveLP.init,CurveLP.code)]
  let args := [111,401,402,403,303,100,4000000,0].flatMap (EVM.write 32)
  let coins : List Address := [401,402,403]
  let tokens := coins.map fun a => ProjectReplay.CreateInput.mk 1 101 a [] 12000000 0 []
  let some txs := ProjectReplay.materialize images
      (tokens ++ [⟨2,101,303,[],12000000,0,[]⟩,⟨0,101,202,args,12000000,0,[]⟩]) | throw "creation failed"
  if !ProjectReplay.validated images txs then throw "invalid images"
  let lp := CurveLP.Replay.model 2 txs "Curve.fi DAI/USDC/USDT".toUTF8.toList "3Crv".toUTF8.toList 18 0
  let roots := ProjectReplay.Root.mk 303 CurveLP.code (some (LeafReplay.tags lp)) ::
    coins.map fun a => ⟨a,Token.code,none⟩
  let some a := deploy images txs roots | throw "activation failed"
  if !ProjectReplay.publicRoles roots a.entry.ledger.code then throw "invalid peer roles"
  return a

private def renameID := EVM.methodID "set_name(string,string)"
private def rename := EVM.write 4 renameID ++ EVM.write 32 64 ++ EVM.write 32 96 ++
  EVM.write 32 0 ++ EVM.write 32 0
private def req (data : EVM.Bytes) (keep := true) (gas := 500000) (caller : Address := 101) :=
  call caller 303 data gas 1 keep
private def change (issuer : Nat) (keep := true) (caller : Address := 101) :=
  req (EVM.write 4 (EVM.methodID "set_minter(address)") ++ EVM.write 32 issuer) keep (caller := caller)
private def short := req (EVM.write 4 renameID ++ EVM.write 32 64)
private def getter := req (EVM.write 4 (EVM.methodID "name()"))

private def outcome (q : RecordedCall) :=
  (q.keep,q.frame,q.receipt.exit,q.receipt.gasLeft,q.receipt.observed)

private def checkPrefix (a : Deployment) (xs : List Request) (n issuer : Nat) :
    Except String (List Sample) := do
  let (qs,k) := JournalReplay.inspect a.entry xs
  let past := xs.take n
  if !direct a xs || qs.length != n || !complete a past || complete a xs != (n == xs.length) then
    throw s!"unexpected probe length {qs.length} vs {n}"
  let some (rs,k') := driveJournal a.entry past | throw "prefix failed"
  let some (tree,k'') := play a.entry past | throw "tree replay failed"
  if qs.map outcome != rs.map outcome || qs.map outcome != tree.map (outcome ·.record) then
    throw "probe disagrees with EVM journal or frame tree"
  for state in [k,k',k''] do
    if (project state 303).current 0 != issuer then throw "wrong issuer after settlement"
  if let some i := xs[n]? then
    if obstruction a xs 303 0 != some (n,303,renameID,issuer) ||
        issuer == a.client.target.val || !Calls.precompile (Fin.ofNat _ issuer) ||
        (World.Execution.run (i.credit k) i.frame).isSome || (play a.entry xs).isSome then
      throw "incorrect native-call obstruction"
  else if (obstruction a xs 303 0).isSome then throw "false obstruction"
  return tree

private def checkQuery (q : Sample) (issuer : Address) (reply result : Exit) :
    Except String Unit := do
  let [(.staticCall,.frame entry f out [] writes)] := q.receipt.children
    | throw "expected exactly one static leaf"
  let expected : Frame := ⟨issuer,issuer,303,0,EVM.write 4 (EVM.methodID "owner()"),f.gas,true⟩
  let some replay := World.Execution.run entry expected | throw "unsupported owner()"
  if f != expected || out.exit != reply || replay.exit != reply || replay.gasLeft != out.gasLeft ||
      !writes.persistent.isEmpty || !writes.transient.isEmpty || q.receipt.result.exit != result ||
      q.receipt.result.observed != [⟨.staticCall,f,reply,out.gasLeft⟩] then
    throw "wrong owner() frame, response or parent exit"

-- Every ABI entry with a complete zero-filled payload, before any handoff.
-- Switching the issuer to a precompile is safe until an exceptional LP
-- request actually needs to reach it. The input check excludes even a
-- discarded writer and a writer with no gas, but permits the short head.
private def ordinary (a : Deployment) : Except String Unit := do
  let books : List ProjectReplay.Book := [⟨401,101⟩,⟨402,101⟩,⟨403,101⟩]
  let pool := DSL.ThreePool.methods.map fun d =>
    let data := EVM.write 4 (EVM.methodID d.header.canonical) ++ List.replicate (d.header.size - 4) 0
    call 101 202 data 500000 1 true
  let mixed := pool ++ [getter,change 1,short,change 202,call 101 401 [] 500000 1 false]
  let who := Participants.derive 303 books mixed
  let check := Participants.admitOrdinary a who 303 books (CurveLP.Accepts .set_name)
  if !Participants.ready who books || !check [] || !check pool || !check mixed ||
      Participants.admit a who 303 books CurveLP.textSource.key (CurveLP.Accepts .set_name) mixed then
    throw "ordinary history should be admitted without a handoff"
  for bad in [req rename false, req rename true 0, call 101 404 [] 400000 1 true,
      {getter with frame.sender := 777}, {getter with frame.codeAt := 202}] do
    if check (mixed ++ [bad]) then throw "invalid envelope or exceptional writer admitted"
  let cost := CurveLP.price .set_name + 214
  let checked := Participants.admitDecoded (Dynamic.fields DSL.CurveLP.rename.params) cost
    a who 303 books (CurveLP.Accepts .set_name)
  -- A retained call moved the issuer to a system address. Both invalid
  -- tails and valid data below the reader cost must stop before STATICCALL.
  let broken := [rename.take 68,rename.take 131,
    EVM.write 4 renameID ++ EVM.write 32 (2^64) ++ rename.drop 36,
    EVM.write 4 renameID ++ EVM.write 32 64 ++ EVM.write 32 64 ++ EVM.write 32 65 ++ List.replicate 65 65]
  let early := [req rename true (cost-1),req rename false 0] ++ broken.map (fun bs => req bs)
  if cost != 290 || !checked (mixed ++ early) then throw "early exits excluded"
  let some (history,_) := driveJournal a.entry (mixed ++ early) | throw "early exits failed to complete"
  let suffix := history.drop mixed.length
  unless suffix.length == early.length && suffix.all (fun q =>
      q.receipt.observed.isEmpty && !q.receipt.exit.success) do throw "unexpected child or success"
  for r in [req rename true cost,req rename false,req (rename ++ [0]),
            req (EVM.write 4 renameID ++ EVM.write 32 64 ++ EVM.write 32 64 ++ EVM.write 32 0)] do
    if checked (mixed ++ [r]) then throw "potential dynamic call admitted"
  let some (qs,k) := driveJournal a.entry mixed | throw "ordinary history stopped"
  let rs := qs.take pool.length
  if pool.length != 38 || qs.length != mixed.length || (project k 303).current 0 != 1 ||
      (rs.filter (·.receipt.exit.success)).length != 16 || (rs.flatMap (·.receipt.observed)).length != 8 then
    throw "unexpected ordinary execution"

private def test : Except String Unit := do
  let a ← boot
  ordinary a
  -- The LP has no owner() selector. Both root attempts reach a real child
  -- revert, unlike the truncated calldata rejected by the same parent.
  let self := [getter,change 303,short,req rename,req rename false,getter]
  let [before,setup,bad,first,second,after] ← checkPrefix a self self.length 303
    | throw "lost a self-call"
  if setup.receipt.result.exit != .returned [] || bad.receipt.result.exit != .reverted [] ||
      !bad.receipt.children.isEmpty || !first.keep || second.keep ||
      !before.receipt.result.exit.success || before.receipt.result.exit != after.receipt.result.exit then
    throw "incorrect self-call settlement"
  for q in [first,second] do
    checkQuery q 303 (.reverted []) (.reverted [])
    if !q.receipt.writes.persistent.isEmpty then throw "failed rename wrote storage"

  -- Discard both a successful change of issuer and an authorized rename.
  -- The next committed rename must still see the original name.
  let writer := req rename true 500000 111
  let mixed := [change 303 false,req rename,change 202,{writer with keep := false},getter,writer,getter]
  let [dropped,ordinary,_,dry,read,live,last] ← checkPrefix a mixed mixed.length 202
    | throw "lost a discarded attempt"
  checkQuery ordinary 101 (.returned []) (.reverted [])
  for q in [dry,live] do checkQuery q 202 (.returned (EVM.write 32 111)) (.returned [])
  let empty := Exit.returned (EVM.write 32 32 ++ EVM.write 32 0)
  if dropped.keep || dropped.receipt.result.exit != .returned [] || dry.keep || !live.keep ||
      dry.receipt.writes.persistent.isEmpty || read.receipt.result.exit != before.receipt.result.exit ||
      read.receipt.result.exit == empty || last.receipt.result.exit != empty then
    throw "discard leaked writes or erased observations"

  -- Check the executable clauses of probed's Diagnosed guarantee. An
  -- unsupported child stops inspect even when the root would be discarded.
  for addr in [1,10] do
    let dropped := [change addr false,change 303,req rename]
    let [_,_,seen] ← checkPrefix a dropped dropped.length 303 | throw "lost issuer after discard"
    checkQuery seen 303 (.reverted []) (.reverted [])
    for keep in [false,true] do
      let xs := [change addr,short,req rename true 0,req rename keep,getter]
      let [_,truncated,poor] ← checkPrefix a xs 3 addr | throw "invalid native-call prefix"
      if truncated.receipt.result.exit != .reverted [] || poor.receipt.result.exit != .exception ||
          !truncated.receipt.children.isEmpty || !poor.receipt.children.isEmpty then
        throw "mistook early failure for native call"
  -- A successful handoff does not freeze the issuer under the direct
  -- envelope. The old issuer loses permission, but a root whose sender is
  -- the pool itself can still hand off to any address. Exercise both sides
  -- of the native range and check the first unsupported call after settlement.
  for addr in List.range 12 do
    let xs := [change 202,change addr,writer,change addr (caller := 202),writer]
    let native := 1 ≤ addr && addr ≤ 10
    let samples ← checkPrefix a xs (if native then 4 else 5) addr
    let [handoff,denied,authorized,reassigned] := samples.take 4
      | throw "missing handoff prefix"
    if handoff.receipt.result.exit != .returned [] || denied.receipt.result.exit != .reverted [] ||
        reassigned.receipt.result.exit != .returned [] then throw "unexpected reassignment"
    checkQuery authorized 202 (.returned (EVM.write 32 111)) (.returned [])
    if !native then
      let some emptyIssuer := samples[4]? | throw "unexpected native obstruction"
      checkQuery emptyIssuer (Fin.ofNat _ addr) (.returned []) (.reverted [])

  -- A zero-price transaction still has to come from an EOA and be retained.
  if !complete a [{writer with fee := some 0}] ||
      complete a [{writer with fee := some 0,keep := false}] ||
      complete a [{writer with fee := some 0,frame := {writer.frame with sender := 303}}] then
    throw "malformed payment envelope admitted"

example : test.toOption.isSome = true := by native_decide
end Hence.TestJournalSelfProbe
