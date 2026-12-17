import FormalEVM.IR.Auto.Batch.ProjectProviders
import FormalEVM.DSL.Fixed.Balances

namespace TestProjectProviders
open FormalEVM EVM DSL.Fixed DSL.Fixed.Concise IR IR.Auto Batch ProjectReplay ProjectNetwork
open World.Execution ServiceReplay

set_option linter.unusedVariables false in
contract Grants (s, msg) {
  state grants : Nat[address,address]
  view allowance(owner : address, spender : address) : uint256 =>
    s.grants owner spender
  external approve(spender : address, n : uint256) =>
    update s { grants[msg.sender,spender] = n }
}

-- Check the executable journals, projection and keys on small EVM fixtures.
-- Only the ABI comes from Grants. The provider stores the second word at
-- the first word's slot, and the new relay also increments its own counter.
private def code := write 8 0x6024356004355500
private def relay := write 15 0x365f5f375f5f365f5f61012f5af100
private def updated := write 7 0x5f546001015f55 ++ relay
private def image (rt : Bytes) : Bytes × Bytes :=
  ([0x60,rt.length.toUInt8,0x60,0x0a,0x5f,0x39,0x60,rt.length.toUInt8,0x5f,0xf3] ++ rt,rt)
private def images := [image relay, image code]
private def grant (amount : Nat) := write 4 0x095ea7b3 ++ write 32 42 ++ write 32 amount
private def read := write 4 0xdd62ed3e ++ write 32 42 ++ write 32 41
private def deploy : Transaction :=
  ⟨some 1,77,303,[],100000,54900,10,.returned code,[],[],[],[]⟩
private def approval : Transaction := ⟨none,77,303,grant 12,100000,43456,15,.returned [],[],[],[],[]⟩
private def clientTx : Transaction :=
  ⟨some 0,77,404,[],100000,56412,20,.returned relay,[],[],[],[]⟩
private def txs := [deploy,{deploy with target := 505},approval,clientTx]
private def tx (x : World.Address) (data : Bytes) (keep := true) : ServiceReplay.Request :=
  {frame := ⟨x,x,41,0,data,180000,false⟩,keep}

#guard Bootstrap.starts 1 303 txs && Bootstrap.starts 1 505 txs
#guard !Unlocked.image [0x60,1,0x5f,0x5d]

private def play (ys : List ServiceReplay.Request) (replacement : Bytes := updated)
    (discard : Bool := false) : Option (Nat × Nat × List PairScope.Key) := do
  let some d := locate images txs | none
  guard (ProjectNetwork.check images [(1,303),(1,505)] d)
  let .ok j := checkTx images {ledger := d.peers} clientTx | none
  guard (j.ledger.state.current 303 42 == 12)
  let provider := roleItem images j (1,303)
  let net := [ProjectReplay.peer j ⟨404,relay,none⟩,provider,roleItem images j (1,505)]
  let xs := [tx 303 (grant 13),tx 404 (grant 14) (!discard)]
  guard (Unlocked.check [provider] j && ServiceRoots.admission net j xs)
  let some (qs,k) := driveJournal j xs | none
  let start := PairHistory.replaceImage 404 replacement k {}
  guard (start.ledger.state.current 303 42 == (if discard then 13 else 14) && start.ledger.code 303 == code)
  guard (Unlocked.check [snapshot start provider] start)
  guard (ServiceRoots.admission (net.map (snapshot start)) start ys)
  let some (rs,z) := driveJournal start ys | none
  if discard then
    guard (qs[1]?.any fun q => !q.keep && q.receipt.exit.success &&
      q.receipt.observed.any fun child => child.frame.owner == 303 && child.exit.success)
    guard (rs.head?.any fun q => q.keep && !q.receipt.exit.success &&
      q.receipt.observed.any fun child => child.frame.owner == 303 && child.exit.success)
  let keys := Provider.keys txs 303 Grants.methods [0] [1] qs rs
  guard (PairScope.check (fun k => LP.limit k.1 k.2) keys)
  guard (Provider.keys txs 505 Grants.methods [0] [1] qs rs).isEmpty
  some (z.ledger.state.current 303 42,z.ledger.state.current 404 0,keys)

private def initial := [(77,42),(41,42),(404,42)]
#guard play [] == some (14,0,initial)
-- A discarded foreign root contributes keys, but its writes are rolled back.
#guard play [tx 404 read false] == some (14,0,initial ++ [(42,41)])
#guard play [tx 404 read false,tx 303 read,tx 404 (grant 99)] ==
  some (99,1,initial ++ [(42,41),(42,41),(404,42)])
#guard play [tx 404 read,tx 303 (grant 55)] == some (55,1,initial ++ [(42,41),(41,42)])
#guard play [tx 999 read] == none
-- A discarded write before migration and a child write inside a reverting
-- parent afterwards both contribute keys. Neither survives the boundary.
private def aborting := updated.dropLast ++ [0x5f,0x5f,0xfd]
#guard World.Execution.Coverage.localOnly code
#guard !World.Execution.Coverage.localOnly aborting
#guard play [tx 404 read] updated true == none
#guard play [tx 404 read] aborting true == some (13,0,initial ++ [(42,41)])
#guard play [tx 404 read] aborting true != some (14,1,initial ++ [(42,41)])
#guard play [tx 404 read, tx 303 (grant 63)] aborting true ==
  some (63,0,initial ++ [(42,41),(41,42)])

-- Generator API for two instances of one local image and one shared client audit.
variable {σ : Type} {init rt next boot code : Bytes} {peers : Images} {roles : List (Nat × World.Address)}
    {txs : List Transaction} {p0 : Timed.Plan} {ctor : Constructor σ} {slots : σ → List Nat}
    {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop} {p : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {gs : List (IR.Auto.Coverage.Group σ)}
    {r w : List Nat} {i : Nat} {x y : World.Address} {a : ProjectNetwork.Audit}

example (prior : ProjectNetwork.Certified init rt peers roles txs a)
    (checked : World.Execution.Coverage.accepts next = true)
    (cert : PairCertificate boot code p0 ctor slots pairs safe p events ds gs r w false)
    (localProof : IR.Auto.Coverage.localRows gs = true) (safeImage : Unlocked.image code = true)
    (quiet : World.Execution.Coverage.localOnly code = true)
    (hit : ((init,rt)::peers)[i]? = some (boot,code))
    (mx : (i,x) ∈ roles) (my : (i,y) ∈ roles)
    (ax : Bootstrap.starts i x txs = true) (ay : Bootstrap.starts i y txs = true) :
    ProjectNetwork.Certified init rt peers roles txs (combine a (combine
      (through next txs x boot code p0 ctor slots pairs safe p events ds gs r w false)
      (through next txs y boot code p0 ctor slots pairs safe p events ds gs r w false))) :=
  prior.attach (Applies.both
    (throughRule checked cert (fun _ => localProof) (fun _ => safeImage) quiet hit mx ax)
    (throughRule checked cert (fun _ => localProof) (fun _ => safeImage) quiet hit my ay))

#print axioms ProjectNetwork.Provider.preserves
#print axioms ProjectNetwork.throughRule
#print axioms ProjectNetwork.Certified.attach
end TestProjectProviders
