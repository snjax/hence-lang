import FormalEVM.CurveLP.Catalog
import FormalEVM.CurveLP.Text
import FormalEVM.IR.Auto.Batch.JournalWriter

namespace FormalEVM.TestJournalWriter
open World World.Execution IR.Auto IR.Auto.Batch IR.Auto.Batch.ProjectReplay
open JournalReplay ServiceReplay
set_option maxRecDepth 8192

-- Generated adapter obligations, independent of the sample requests below.
example {init rt : Bytes} {peers : Images} {txs : List Transaction} {roots : List Root}
    {token : Address} {books : List Book} {s : DSL.State}
    (start : ∀ d, installed init rt peers txs token (CurveLP.External.withKeys d) = true ∧
      Initialized init rt peers txs roots token (CurveLP.External.withKeys d) [] () s) :
    Writable (deploy ((init,rt)::peers) txs roots) token books CurveLP.External.withKeys s
      CurveLP.textSource (CurveLP.Accepts .set_name) := by
  have cert := CurveLP.installedText
  unfold CurveLP.InstalledText at cert
  refine writable Leaf.Ledger.Domain.live (fun _ => rfl) (fun _ _ _ => Iff.rfl)
    (fun _ => cert.success) ?_
  exact start

-- A real LP runtime with an owner() stub returning address 50.
private def token : Address := 100
private def owner : Bytes := [0x60,50,0x5f,0x52,0x60,32,0x5f,0xf3]
private def boot (provider : Bytes) : State :=
  {ledger := {code := fun a => if a = token then CurveLP.code else if a = 101 then provider else []
              state := {current := fun a k => if a = token && k = 0 then 101 else 0}}}

private def getName : Bytes := EVM.write 4 (CurveLP.selector .name)
private def rename : Bytes := EVM.write 4 (CurveLP.selector .set_name) ++
  EVM.write 32 64 ++ EVM.write 32 64 ++ EVM.write 32 3 ++ [97,98,99]
private def req (sender : Address) (data : Bytes) (keep : Bool := true) (gas : Nat := 200000) :=
  JournalReplay.call sender token data gas 1 keep

private def inputs := [req 50 getName,req 50 rename false,req 50 getName,req 51 rename,
  req 50 rename,req 50 getName,req 50 (rename.dropLast),req 50 rename true 50,req 50 getName]

private def domain : Leaf.Ledger.Domain := ⟨[],by decide⟩
private def allowed := coversWriter (CurveLP.External.withKeys domain) token (CurveLP.Accepts .set_name)
private def valid : Bool :=
  match driveJournal (boot owner) inputs with
  | some (qs@([a,b,c,d,e,f,g,h,i]),_) =>
    allowed qs && !(CurveLP.External.withKeys domain).covers token (visits qs) &&
    b.receipt.exit.success && !b.keep && a.receipt.exit == c.receipt.exit &&
    !d.receipt.exit.success && d.receipt.observed.length == 1 && e.receipt.exit.success &&
    e.receipt.observed.map (·.kind) == [.staticCall] &&
    f.receipt.exit == .returned (EVM.write 32 32 ++ EVM.write 32 3 ++ [97,98,99] ++ List.replicate 29 0) &&
    !g.receipt.exit.success && g.receipt.observed.isEmpty && h.receipt.exit == .exception &&
    i.receipt.exit == f.receipt.exit
  | _ => false

example : valid = true := by native_decide

-- The owner implementation makes a nested STATICCALL into LP. Even a
-- reverted subcall must remain visible to the writer coverage check.
private def reenter : Bytes := [0x5f,0x5f,0x5f,0x5f,0x60,100,0x5a,0xfa,0x50] ++ owner

private def rejected : Bool :=
  match driveJournal (boot reenter) [req 50 rename] with
  | some (qs@([q]),_) => q.receipt.observed.length == 2 && !allowed qs
  | _ => false

example : rejected = true := by native_decide

-- A foreign root forwards its calldata unchanged via STATICCALL. This is
-- inside the domain for ordinary getters, outside it for the non-leaf writer.
private def forward : Bytes :=
  [0x36,0x5f,0x5f,0x37,0x5f,0x5f,0x36,0x5f,0x60,100,0x5a,0xfa,0x50]
private def indirect (data : Bytes) (expected : Bool) :=
  let j := boot owner
  let net := {j with ledger := {j.ledger with code := fun a => if a = 102 then forward else j.ledger.code a}}
  match driveJournal net [JournalReplay.call 50 102 data 200000 1 true] with
  | some (qs@([q]),_) =>
    q.receipt.observed.head?.any (fun (obs : Observation) =>
      obs.frame.owner == token && obs.frame.data == data) &&
      allowed qs == expected
  | _ => false

example : indirect getName true && indirect rename false := by native_decide

-- The selected-history checker replays the requests on the installed state.
private def sample : Option Deployment :=
  some ⟨boot owner,[],[],⟨none,50,token,[],0,0,0,.returned [],[],[],[],[]⟩⟩

example : checkWriter sample inputs token CurveLP.External.withKeys
    (CurveLP.Accepts .set_name) = true := by native_decide

-- A short head reaches the dispatch guard, which reverts without a query.
private def short := req 50 (rename.take 67)

example : checkWriter sample [req 50 rename,short,req 50 (rename.take 4),req 50 getName]
    token CurveLP.External.withKeys (CurveLP.Accepts .set_name) = true := by native_decide

-- Bad implementations of this rejection must not qualify, even on discard.
private def incorrect (image : Bytes) : Bool :=
  let j := boot owner
  let net := {j with ledger := {j.ledger with code := fun a => if a = token then image else j.ledger.code a}}
  match driveJournal net [{short with keep := false}] with
  | some (qs,_) => !allowed qs
  | _ => false

example : incorrect [0x00] && incorrect [0x50] && incorrect [0x60,1,0x5f,0xfd] &&
    incorrect ([0x5f,0x5f,0x5f,0x5f,0x60,101,0x5a,0xfa,0x50,0x5f,0x5f,0xfd]) := by native_decide

end FormalEVM.TestJournalWriter
