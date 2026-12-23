import Hence.IR.Auto.Batch.ProjectInputs
import Hence.ThreePool.Linked
import Hence.ThreePool.Settlement
import Hence.ThreePool.ReadSuccess
import Hence.CurveLP.Replay
import Hence.CurveLP.Bootstrap
import Hence.CurveLP.Catalog

/-! Linked launch from inputs alone. The caller supplies five CREATE
envelopes, opening balances and optional gas prices. No subsequent call,
receipt or post-state is part of the input. -/
namespace Hence.ThreePool.Launch
open IR.Auto IR.Auto.Batch IR.Auto.Batch.ProjectReplay

structure Input where
  creates : List CreateInput
  opening : Funds
  prices : List (Option Nat)

structure Start where
  txs : List Transaction
  token : World.Address
  issuer : World.Address
  books : List Book

def lpName := "Curve.fi DAI/USDC/USDT".toUTF8.toList
def lpSymbol := "3Crv".toUTF8.toList
def tags := LeafReplay.tags (CurveLP.Replay.model 2 [] lpName lpSymbol 18 0)
def peers : Images := [(Token.init,Token.code),(CurveLP.init,CurveLP.code)]
def images : Images := (ThreePool.init,ThreePool.code)::peers

def Start.roots (s : Start) : List Root :=
  ⟨s.token,CurveLP.code,some tags⟩ :: s.books.map (fun b => ⟨b.token,Token.code,none⟩)

def Start.deployment (s : Start) := JournalReplay.deploy images s.txs s.roots

def Start.initial (s : Start) := DSL.CurveLP.initial s.issuer.val lpName lpSymbol 18 0

/-- The three coin roles follow the pool constructor, even when the
contracts were deployed in a different order. Each role has a distinct
address. The constructors and fee settlement supply the opening ledger. -/
def prepare (i : Input) : Option Start := do
  guard (i.creates.length == 5 && i.creates.getLast?.any (·.index == 0))
  guard ((i.creates.map (·.target)).eraseDups.length == 5)
  let txs ← materialize images i.creates
  let balances ← (settleCreates i.opening i.prices txs).toOption
  let txs := withFunds balances txs
  let d ← locate images txs
  let .done a := Timed.invoke DSL.ThreePool.init d.request (decode creationPlan.types.length d.tx.input) | none
  let token :: coins := peerAddresses a | none
  guard (coins.length == 3 && (token :: coins).eraseDups.length == 4)
  let lp ← i.creates.find? fun x => x.index == 2 && x.target.val == token
  let books ← coins.mapM fun c => do
    let x ← i.creates.find? fun x => x.index == 1 && x.target.val == c
    return (⟨x.target,x.sender⟩ : Book)
  return ⟨txs,lp.target,lp.sender,books⟩

/-- A check on the installation alone. The empty journal establishes
a separated initial participant domain without using any trade receipts. -/
def Start.check (s : Start) :=
  activation ThreePool.init ThreePool.code creationPlan DSL.ThreePool.init peerAddresses
      [CurveLP.code,Token.code,Token.code,Token.code] peers s.txs &&
  access ThreePool.init ThreePool.code peers s.txs s.roots &&
  validated images s.txs &&
  seeds images s.txs s.books &&
  ProjectReplay.installed ThreePool.init ThreePool.code peers s.txs s.token CurveLP.External.catalog &&
  (permitted s.roots [] && Shield.check CurveLP.Bootstrap.protectedKeys s.token
    (CurveLP.Bootstrap.metadata s.issuer lpName lpSymbol 18) ThreePool.init ThreePool.code peers s.txs []) &&
  queryImage images s.txs s.token CurveLP.code &&
  JournalReplay.localPeers s.roots s.token &&
  MoveFrames.separated peers s.txs s.token s.books &&
  s.deployment.any (fun a => JournalReplay.complete a []) &&
  JournalReplay.admits s.deployment (JournalReplay.Participants.tested s.token s.books) []

def check (i : Input) : Bool :=
  (prepare i).any fun s =>
    s.check && s.deployment.any fun a => creationPaid i.opening i.prices s.txs a.entry


/-- Initial network and both input-only admission laws. The next-call
guarantees below also hold for an empty witness journal. PrefixResult
quantifies over other prefixes and their own participant sets. -/
def Start.Law (s : Start) : Prop :=
  ProjectReplay.FromActivation ThreePool.init ThreePool.code creationPlan DSL.ThreePool.init ThreePool.storage Bounds
    plan DSL.ThreePool.methods groups Ready ThreePool.peerAddresses [CurveLP.code,Token.code,Token.code,Token.code]
    (Timed.Calls.AssetsAccounted CurveLP.External.profile) peers s.txs ∧
  ProjectReplay.MixedFromActivation ThreePool.init ThreePool.code creationPlan DSL.ThreePool.init ThreePool.storage Bounds
    plan DSL.ThreePool.methods groups Ready ThreePool.peerAddresses [CurveLP.code,Token.code,Token.code,Token.code]
    ThreePool.effects peers s.txs s.roots ∧
  ProjectReplay.NetworkFromActivation ThreePool.init ThreePool.code creationPlan DSL.ThreePool.init ThreePool.storage Bounds
    plan DSL.ThreePool.methods groups Ready peers s.txs s.roots ∧
  ProjectReplay.QueriesFromActivation ThreePool.init ThreePool.code creationPlan DSL.ThreePool.init ThreePool.storage Bounds
    plan DSL.ThreePool.methods groups Ready peers s.txs s.roots s.token CurveLP.code
    ThreePool.authorized ∧
  ProjectReplay.BooksFromActivation ThreePool.init ThreePool.code peers s.txs s.books ∧
  JournalReplay.Participants.Closed ThreePool.init ThreePool.code creationPlan DSL.ThreePool.init ThreePool.storage Bounds
    plan DSL.ThreePool.methods groups Ready peers s.txs s.roots
    s.token s.books CurveLP.External.withKeys s.initial CurveLP.textSource
    (CurveLP.Accepts .set_name) (fun _ => CurveLP.External.rejection) ∧
  JournalReplay.Participants.Closed ThreePool.init ThreePool.code creationPlan DSL.ThreePool.init ThreePool.storage Bounds
    plan DSL.ThreePool.methods groups Ready peers s.txs s.roots
    s.token s.books CurveLP.External.withKeys s.initial CurveLP.textSource
    (CurveLP.Accepts .set_name) (fun _ => CurveLP.External.rejection)
    (.decoded (Dynamic.fields DSL.CurveLP.rename.params) (CurveLP.price .set_name + 214)) ∧
  (JournalReplay.Participants.Certified ThreePool.init ThreePool.code creationPlan DSL.ThreePool.init ThreePool.storage Bounds
    plan DSL.ThreePool.methods groups Ready peers s.txs s.roots
    s.token s.books CurveLP.External.withKeys s.initial CurveLP.textSource
    (CurveLP.Accepts .set_name) (fun _ => CurveLP.External.rejection) [] ∧
    JournalReplay.Participants.LocalAfter ThreePool.init ThreePool.code DSL.ThreePool.methods groups
      ThreePool.storage Ready peers s.txs s.roots s.token s.books []
      ThreePool.LocalFrames.selected ThreePool.LocalFrames.listed ∧
    (∀ d ∈ DSL.ThreePool.methods, JournalReplay.Participants.RowSettles ThreePool.init ThreePool.code
        ThreePool.storage Ready peers s.txs s.roots s.token s.books [] d) ∧
    ThreePool.MoveFrames.After peers s.txs s.roots s.token s.books []
      s.initial ThreePool.MoveFrames.listed ∧
    ThreePool.MoveForecast.FundedAfter peers s.txs s.roots s.token s.books []
      s.initial ThreePool.MoveFrames.listed ∧
    (∃ prices fees, ThreePool.ReadForecast.FundedAfter peers
      s.txs s.roots s.token s.books [] s.initial prices fees) ∧
    ThreePool.MoveForecast.After peers s.txs s.roots s.token s.books []
      s.initial ∧
    ThreePool.ReadForecast.After peers s.txs s.roots s.token s.books []
      s.initial ∧
    (∃ prices, JournalReplay.Participants.ReadAfter ThreePool.init ThreePool.code plan DSL.ThreePool.methods
      ThreePool.storage Ready peers s.txs s.roots s.token s.books []
      ThreePool.coinMethods ThreePool.remoteRows ThreePool.ReadGas.Coins.traces prices) ∧
    ∃ prices, JournalReplay.Participants.LeafAfter ThreePool.init ThreePool.code plan DSL.ThreePool.methods
      ThreePool.storage Ready peers s.txs s.roots s.token s.books []
      CurveLP.External.withKeys s.initial CurveLP.textSource (CurveLP.Accepts .set_name)
      (fun _ => CurveLP.External.rejection) ThreePool.ReadGas.Shares.peer Leaf.Ledger.Domain.live
      ThreePool.ReadGas.Shares.selected ThreePool.ReadGas.Shares.hints prices)

/-- The concrete creation images, including both peers, and the
universal law refer to exactly the same deployed system. -/
def Supports (boot body token lp : EVM.Bytes) : Prop :=
  boot = ThreePool.init ∧ body = ThreePool.code ∧ token = Token.init ∧ lp = CurveLP.init ∧
  ∀ i, check i = true → ∃ s, prepare i = some s ∧
    (s.deployment.any fun a => creationPaid i.opening i.prices s.txs a.entry) = true ∧
    s.Law

def witness (txs : List Transaction) (opening : Funds) (prices : List (Option Nat)) : Input :=
  ⟨(txs.take 5).map fun t =>
    ⟨t.deploy.getD 3, t.sender, t.target, t.input, t.limit, t.now, t.access⟩, opening, prices⟩

theorem supports {boot body token lp : EVM.Bytes}
    (imagesOK : boot = ThreePool.init ∧ body = ThreePool.code ∧ token = Token.init ∧ lp = CurveLP.init)
    (derive : ∀ s : Start, s.check = true → s.Law) : Supports boot body token lp := by
  refine ⟨imagesOK.1,imagesOK.2.1,imagesOK.2.2.1,imagesOK.2.2.2,?_⟩
  intro i ok
  unfold check at ok
  cases prepared : prepare i with
  | none => simp [prepared] at ok
  | some s =>
    rw [prepared,Option.any_some] at ok
    obtain ⟨start,paid⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨s,rfl,paid,derive s start⟩

end Hence.ThreePool.Launch
