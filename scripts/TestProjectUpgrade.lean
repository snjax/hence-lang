import FormalEVM.IR.Auto.Batch.ProjectUpgrade
import FormalEVM.DSL.Fixed.Balances

namespace TestProjectUpgrade
open FormalEVM EVM DSL.Fixed DSL.Fixed.Concise IR IR.Auto Batch ProjectReplay ProjectNetwork
open World.Execution ServiceReplay

contract Earlier (s, msg) {
  state grants : Nat[address,address]
  external approve(spender : address, n : uint256) =>
    update s { grants[msg.sender,spender] = n }
}
set_option linter.unusedVariables false in
contract Later (s, msg) {
  state grants : Nat[address,address]
  view allowance(owner : address, spender : address) : uint256 =>
    s.grants owner spender
  external approve(spender : address, n : uint256) =>
    update s { grants[msg.sender,spender] = n }
}

-- Exercise the executable key test on a real journal. The slot counter is
-- a fixture for the projection only. It is not an Earlier certificate.
private def counter := write 8 0x5f546001015f5500
private def relay := write 15 0x365f5f375f5f365f5f61012f5af100
private def world : World.Execution.State :=
  {ledger := {«state» := {}, code := fun x => if x = 303 then counter else if x = 404 then relay else []}}
private def item := ProjectReplay.peer world ⟨303,counter,none⟩
private def tx (x sender : World.Address) (keep := true) : ServiceReplay.Request :=
  {frame := ⟨x,x,sender,0,write 4 0x095ea7b3 ++ write 32 42 ++ write 32 100,100000,false⟩, keep}
private def requests := [tx 303 41, tx 404 51 false, tx 404 52]
private def future := PairScope.collect Later.methods [0] [1]
  [PairScope.probe ⟨51,0,write 4 0xdd62ed3e ++ write 32 42 ++ write 32 41⟩]
private def check (xs : List ServiceReplay.Request) (extra : List PairScope.Key) :=
  (driveJournal world xs).map fun (qs,k) =>
    (prefixKeys Earlier.methods [] [0] item qs,k.ledger.state.current 303 0,
      upgradeKeys Earlier.methods [] [0] extra item qs)
#guard future == [(42,41)]
#guard check [] future == some ([],0,true)
#guard check requests future == some ([(41,42),(404,42),(404,42)],2,true)
#guard check requests [(41,42)] == some ([(41,42),(404,42),(404,42)],2,true)
-- Deliberately malformed extra keys alias 32-byte encodings. They are
-- separate in isolation but collide with a direct or a nested entry.
#guard check [] [(41+2^256,42)] == some ([],0,true)
#guard (check requests [(41+2^256,42)]).map (·.2.2) == some false
#guard (check requests [(404,42+2^256)]).map (·.2.2) == some false

-- The same combinator works with a client-only proof or with independent
-- provider checks. The replay variant closes the extra key condition.
variable {σ τ : Type} {init rt : Bytes} {peers : Images} {roles : List (Nat × World.Address)}
    {txs : List Transaction} {p0 : Timed.Plan} {ctor : Constructor σ} {slots : σ → List Nat}
    {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop} {p : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {gs : List (IR.Auto.Coverage.Group σ)}
    {r w : List Nat} {migrate : σ → τ} {previous current : List String}
    {slots' : τ → List Nat} {pairs' : τ → Nat → Nat → Nat} {safe' : τ → Prop}
    {x y : ProjectNetwork.Audit} {extra : List PairScope.Key}

example
    (prior : ProjectNetwork.Certified init rt peers roles txs
      (combine (combine (main init rt p0 ctor slots pairs safe p events ds gs r w) x) y))
    (cert : PairCertificate init rt p0 ctor slots pairs safe p events ds gs r w)
    (m : PairHistory.Migration previous current slots slots' pairs pairs' safe safe' migrate)
    (ok : replay init rt peers roles txs (upgradeKeys ds r w extra) = true) :
    Replayed init rt peers roles txs
      (migrationAt init p0 ctor slots pairs safe p events ds gs r w migrate slots' pairs' safe' extra) :=
  ProjectNetwork.recorded (prior.left.left.upgrade cert m) ok resolveUpgrade

#print axioms ProjectNetwork.Certified.upgrade
#print axioms ProjectNetwork.resolveUpgrade
end TestProjectUpgrade
