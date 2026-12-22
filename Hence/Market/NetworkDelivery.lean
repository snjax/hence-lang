import Hence.Market.Delivery
import Hence.Market.NextSeries
import Hence.Market.PurchaseProgress
import Hence.Market.RouteOrderProgress

/-! Lift the full bytecode delivery to input histories on any linked installation.
    The standalone and concrete CREATE-plan verifiers share the same pool rule. -/
namespace Hence.Market
open IR.Auto IR.Auto.ServiceReplay Proof World World.Execution

/-- The installation certificate determines the initial DSL state. A direct
    deployment starts empty. A factory can publish a pool after setup. -/
def serviceSpecAt (initial : Bundle.Item → DSL.State) : ServiceRoots.Interface LP.Scope :=
  Replay.historyInterface fun scope d qs last =>
    ∃ u, Audit scope (initial d) (qs.map (RecordedCall.pack Exchange.Invocation.mk)) u ∧
      DSL.Exchange.Valid u ∧ DSL.Ambient.Clean u ∧ Exchange.Represents scope last u

def serviceSpec := serviceSpecAt fun _ => DSL.empty

variable {lp base actions : List Nat} {boot body : EVM.Bytes}

theorem Delivery.rootRuleAt (h : Delivery lp base actions boot body)
    (initial : Bundle.Item → DSL.State) (d : Bundle.Item) (same : d.image = body)
    (valid : DSL.Exchange.Valid (initial d)) (clean : DSL.Ambient.Clean (initial d))
    (repr : ∀ scope, Exchange.Represents scope d.post (initial d)) :
    (serviceSpecAt initial).Rule d := by
  intro scope sep qs last record
  rw [same,h.image.2] at record
  have recorded : Market.Recorded scope d.target d.post
      (qs.map (RecordedCall.pack Exchange.Invocation.mk)) last := by repack_service record
  exact iterate h.one valid clean (repr scope) sep recorded

theorem Delivery.rootRule (h : Delivery lp base actions boot body)
    (d : Bundle.Item) (same : d.image = body)
    (fresh : d.post = EVM.Deployment.initial d.target.val d.access) : serviceSpec.Rule d := by
  refine h.rootRuleAt (fun _ => DSL.empty) d same DSL.Exchange.Valid.empty
    DSL.Ambient.clean_empty (fun scope => (Exchange.Represents.empty scope).same ?_)
  rw [fresh]
  rfl

namespace Replay.Next

/-- For the longest executable prefix, every covered pool has one audited
    state for the local and interacting methods, including quotes. -/
def AfterPrefixesAt (initial : Bundle.Item → DSL.State) (roots plan : List Bundle.Item) (creator : Address)
    (tokens : List Address) (j : State) : Prop :=
  ∀ xs, let (qs,k) := ServiceRoots.inspect plan j xs
    ∀ who, Book.ready who creator = true → Book.covers who roots tokens qs = true →
      ∀ d ∈ roots, ∃ calls s,
        ServiceRoots.Projection.Extracts d.target qs calls ∧
        Audit (fun a b => (a,b) ∈ AddressBook.pairs who) (initial d)
          (calls.map (RecordedCall.pack Exchange.Invocation.mk)) s ∧
        DSL.Exchange.Valid s ∧
        Exchange.Represents (fun a b => (a,b) ∈ AddressBook.pairs who) (project k d.target) s ∧
        Direct who d.target k s ∧ Swaps who d.target k ∧ Routes who d.target k ∧
        LiquidityCalls who d.target k ∧ Quotes who d.target k ∧
        Priced who tokens d.target k ∧ Purchases who tokens d.target k ∧
        Sales who tokens d.target k ∧ Transfers who d.target k ∧ Positions who d.target k ∧
        Changes who tokens d.target k ∧ RouteOrders who tokens d.target k ∧
        Routed who d.target k ∧ Definite who d.target k ∧ Series.Sound k (interaction who d.target k)

abbrev AfterPrefixes := AfterPrefixesAt fun _ => DSL.empty

theorem afterPrefixesAt {initial : Bundle.Item → DSL.State} {roots plan : List Bundle.Item} {creator : Address} {tokens : List Address}
    {j : State} (ordinary : ∀ d ∈ roots, Calls.precompile d.target = false)
    (subset : roots ⊆ plan) (images : ∀ d ∈ roots, d.image = code)
    (origins : ∀ x ∈ tokens, TokenPeers.Origin x creator j)
    (participants : Book.Executed (serviceSpecAt initial).result roots plan creator tokens j) :
    AfterPrefixesAt initial roots plan creator tokens j := by
  intro xs
  generalize seen : ServiceRoots.inspect plan j xs = pair
  obtain ⟨qs,k⟩ := pair
  obtain ⟨past,rest,joined,ran,_⟩ := Batch.JournalReplay.inspect.sound seen
  have ok : (past ++ rest).all (ServiceRoots.inPlan plan) = true := joined ▸ List.all_takeWhile
  rw [List.all_append,Bool.and_eq_true] at ok
  intro who ready covers d mem
  have audit := participants who ready past qs k ran ok.1 covers
  obtain ⟨calls,last,extract,_,⟨s,proof,valid,clean,rep⟩,slots⟩ := audit.1.history d mem
  have atSite := rep.same (u := project k d.target) slots
  have img := (audit.1.observed.1 d (subset mem)).trans (images d mem)
  have native := ordinary d mem
  have sep := audit.1.admitted.valid d mem
  have trades := swaps img native valid clean atSite sep
  have forecasts := routes img native valid clean atSite sep
  have liquidity := liquidityCalls img native valid clean atSite sep
  have prices := quotes img native valid clean atSite sep
  have sufficient : Priced who tokens d.target k := by
    refine priced img native valid clean atSite ?_
    intro owner x present
    exact (audit.2 x present).backed (origins x present).2.1
      (List.mem_append_left _ (List.mem_map.mpr ⟨_,owner,rfl⟩))
  have t := transfers trades
  have l := positions liquidity
  have routesCovered := routed img native valid clean atSite sep
  have sound := combined img native trades forecasts liquidity prices
  exact ⟨calls,s,extract,proof,valid,atSite,direct img native valid atSite sep,
    trades,forecasts,liquidity,prices,sufficient,purchases trades,sales trades,t,l,changes l,
    routeOrders forecasts,routesCovered,
    definite img native prices t routesCovered l sound,sound⟩

theorem installSeriesAt {initial : Bundle.Item → DSL.State} {roots plan : List Bundle.Item} {tokens : List Address}
    {creator : Address} {j : State}
    (sub : roots ⊆ plan) (after : AfterPrefixesAt initial roots plan creator tokens j)
    (participants : Book.Executed (serviceSpecAt initial).result roots plan creator tokens j) :
    Sequences (serviceSpecAt initial).result roots plan creator tokens j ∧
    Mixed (serviceSpecAt initial).result roots plan creator tokens j := by
  suffices h : SoundPrefixes roots plan creator tokens j from
    ⟨sequences sub h participants, mixedSequences h participants⟩
  intro xs
  have h := after xs
  generalize ServiceRoots.inspect plan j xs = pair at h ⊢
  cases pair with
  | mk qs k =>
    intro who ready covers d mem
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,done⟩ := h who ready covers d mem
    exact done

theorem AfterPrefixesAt.schedule {initial : Bundle.Item → DSL.State} {roots plan : List Bundle.Item} {tokens : List Address}
    {creator : Address} {j : State} (h : AfterPrefixesAt initial roots plan creator tokens j) :
    Schedule roots plan creator tokens j := by
  apply Next.schedule
  intro xs
  have facts := h xs
  generalize ServiceRoots.inspect plan j xs = pair at facts ⊢
  cases pair with
  | mk qs k =>
    intro who ready covers d mem
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,done,_⟩ := facts who ready covers d mem
    exact done

end Replay.Next

/-- The pool roots use the delivered runtime and fresh storage. A token audit
    requires its own origin. With bounded ETH and no delegation every finite
    list has a verified prefix and a reason for any first unexecuted request.
    A separated book also admits histories without a storage conflict branch. -/
def NetworkHistories (body : EVM.Bytes) : Prop :=
  ∀ {roots plan : List Bundle.Item} {creator : Address} {tokens : List Address} {j : State},
    Bundle.Installed plan j → (∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary) →
    roots ⊆ plan → (∀ d ∈ roots, d.image = body ∧ d.post = EVM.Deployment.initial d.target.val d.access) →
    (∀ x ∈ tokens, TokenPeers.Origin x creator j) →
    Replay.Universal serviceSpec.result roots plan creator tokens j ∧
    ServiceRoots.Decides plan j ∧
    (Funds.total j.ledger.balance < EVM.modulus → (∀ a, Funds.noDelegate (j.ledger.code a) = true) →
      Replay.Funded serviceSpec.result roots plan creator tokens j ∧
      Replay.CheckedInputs serviceSpec.result roots plan creator tokens j ∧
      ServiceRoots.Prefixes plan j (Replay.Results serviceSpec.result roots plan creator tokens j) ∧
      Replay.Book.Participants serviceSpec.result roots plan creator tokens j ∧
      Replay.Next.AfterPrefixes roots plan creator tokens j ∧
      Replay.Next.Sequences serviceSpec.result roots plan creator tokens j ∧
      Replay.Next.Mixed serviceSpec.result roots plan creator tokens j)

theorem Delivery.networks (h : Delivery lp base actions boot body) : NetworkHistories body := by
  intro roots plan creator tokens j installed linked subset images origins
  have models (d) (mem : d ∈ roots) := h.rootRule d (images d mem).1 (images d mem).2
  have all := Replay.universal (result := serviceSpec.result) installed linked subset models origins
  refine ⟨all, ServiceRoots.decideAdmission installed linked, fun small safe => ?_⟩
  have funded := all.funded installed linked small safe
  have codeAt (d) (mem : d ∈ roots) := (images d mem).1.trans h.image.2
  have participants : Replay.Book.Participants serviceSpec.result roots plan creator tokens j := by
    refine Replay.Book.participants installed linked subset models origins codeAt ?_ small safe
    rintro _ _ _ _ ⟨s,_,valid,_,rep⟩
    exact ⟨s,valid,rep⟩
  have audited : Replay.Book.Executed serviceSpec.result roots plan creator tokens j :=
    fun who ready => (participants who ready).2.2
  have next := Replay.Next.afterPrefixesAt (initial := fun _ => DSL.empty)
    (fun d hd => (linked d (subset hd)).native) subset codeAt origins audited
  exact ⟨funded,funded.checkedInputs installed linked,ServiceRoots.prefixes installed linked funded,
    participants,next,Replay.Next.installSeriesAt subset next audited⟩

/-- Specialize the same network guarantee at the verified CREATE boundary.
    No new installation, balance, origin or funding proof is needed per input. -/
def NetworkHistories.Deployed (roots plan : List Bundle.Item) (creator : Address)
    (tokens : List Address) (j : State) : Prop :=
  (Replay.Universal serviceSpec.result roots plan creator tokens j ∧
   Replay.Funded serviceSpec.result roots plan creator tokens j ∧
   Replay.CheckedInputs serviceSpec.result roots plan creator tokens j) ∧
  ServiceRoots.Prefixes plan j (Replay.Results serviceSpec.result roots plan creator tokens j) ∧
  Replay.Book.Participants serviceSpec.result roots plan creator tokens j ∧
  Replay.Next.AfterPrefixes roots plan creator tokens j ∧
  Replay.Next.Sequences serviceSpec.result roots plan creator tokens j ∧
  Replay.Next.Mixed serviceSpec.result roots plan creator tokens j

theorem NetworkHistories.deployed (h : NetworkHistories body)
    {roots plan : List Bundle.Item} {creator : Address} {tokens : List Address} {j : State}
    {l : Bundle.Ledger} (dep : Bundle.Deployed creator l plan j)
    (linked : ∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary) (subset : roots ⊆ plan)
    (images : ∀ d ∈ roots, d.image = body ∧ d.post = EVM.Deployment.initial d.target.val d.access)
    (origins : ∀ x ∈ tokens, TokenPeers.Origin x creator j)
    (empty : ∀ a, l.code a = []) (rows : List (Address × Nat))
    (balances : l.balance = fun a => (rows.lookup a).getD 0)
    (checked : Replay.fundingCheck plan rows = true) :
    NetworkHistories.Deployed roots plan creator tokens j := by
  obtain ⟨small,safe⟩ := Replay.fundingCheck.sound dep empty rows balances checked
  obtain ⟨all,_,rest⟩ := h dep.installed linked subset images origins
  obtain ⟨funded,inputs,others⟩ := rest small safe
  exact ⟨⟨all,funded,inputs⟩,others⟩

/-- Every admitted schedule from the CREATE boundary settles in full. -/
theorem NetworkHistories.Deployed.schedule {roots plan : List Bundle.Item} {tokens : List Address}
    {creator : Address} {j : State} (h : NetworkHistories.Deployed roots plan creator tokens j) :
    Replay.Next.Schedule roots plan creator tokens j :=
  Replay.Next.AfterPrefixesAt.schedule h.2.2.2.1

/-- Check the entire participant footprint, including the final step, from inputs. -/
theorem NetworkHistories.Deployed.covered {roots plan : List Bundle.Item} {tokens : List Address}
    {creator : Address} {j : State} (h : NetworkHistories.Deployed roots plan creator tokens j) :
    Replay.Next.Covered serviceSpec.result roots plan creator tokens j :=
  h.schedule.covered (fun who ready => (h.2.2.1 who ready).2.2)

end Hence.Market
