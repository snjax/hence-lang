import Hence.IR.Auto.FactoryStart
import Hence.IR.Auto.FactorySeries
import Hence.Market.NetworkDelivery

/-! Compose the factory certificate with root and child replay on the very
ledger left by setup. The registry has executable code but is never admitted
as a trading root. No caller-supplied storage snapshot enters the proof. -/
namespace Hence.Market.FactoryHistory
open IR.Auto IR.Auto.ServiceReplay Proof World World.Execution Replay
open FactorySeries (Profile Issue Published)

/-- Bundle items here select accounts for replay. Their creation receipts
    are proved separately in the deployment and publication phases. -/
def account (j : State) (a : Address) : Bundle.Item :=
  ⟨a,[],j.ledger.code a,0,0,project j a,[]⟩

def roots (k : State) (xs : List Issue) :=
  xs.map fun x => account k x.pool

def plan (k : State) (xs : List Issue) (tokens : List Address) :=
  roots k xs ++ tokens.map (account k)

def initial (net : Profile) (d : Bundle.Item) :=
  DSL.Exchange.installed DSL.empty net.owner.val (d.post.current 0)

variable {net : Profile} {j k : State} {xs : List Issue} {tokens : List Address}
  {creator : Address} {lp base actions : List Nat}

theorem installed (k : State) (xs : List Issue) (tokens : List Address) :
    Bundle.Installed (plan k xs tokens) k := by
  intro d mem
  rcases List.mem_append.mp mem with h | h <;>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h <;> rfl

theorem models (h : Delivery lp base actions net.boot net.runtime)
    (published : Published net j xs k) (nz : ∀ x ∈ xs, x.asset.val ≠ 0) :
    ∀ d ∈ roots k xs, (serviceSpecAt (initial net)).Rule d := by
  intro d mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  obtain ⟨image,_,asset,_,repr⟩ := published.pools x hx
  have start : initial net (account k x.pool) =
      DSL.Exchange.installed DSL.empty net.owner.val x.asset.val :=
    congrArg (DSL.Exchange.installed DSL.empty net.owner.val) asset
  apply h.rootRuleAt (initial net) _ image <;> rw [start]
  · exact DSL.Exchange.Valid.empty.installed net.owner.isLt x.asset.isLt (nz x hx)
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact repr

theorem kept (published : Published net j xs k) (apart : net.owner ∉ tokens)
    (origins : ∀ x ∈ tokens, TokenPeers.Origin x creator j)
    (live : ∀ x ∈ tokens, j.ledger.code x ≠ []) :
    ∀ x ∈ tokens, TokenPeers.Origin x creator k := by
  intro x mem
  have same := published.keeps x (fun eq => apart (eq ▸ mem)) (live x mem)
  obtain ⟨nz,native,code,state⟩ := origins x mem
  exact ⟨nz,native,same.code.trans code,same.current.trans state⟩

open Batch.ValueReplay

/-- Only the two certified images may be chosen for the initial deployments. -/
def images (boot : EVM.Bytes) (net : Profile) : Images :=
  [(Token.init,Token.code),(boot,net.code)]

/-- All inputs known before choosing participants or trades. -/
structure Start where
  opening : Balances
  launches : List Transaction
  creator : Address
  tokens : List Address
  issues : List Issue

structure Input extends Start where
  participants : List Nat
  requests : Option (List Request)

/-- Pass the computed ledger directly to any subsequent checks. -/
def withStart (boot : EVM.Bytes) (net : Profile) (i : Start) (next : State → Bool) :=
  FactoryStart.check (images boot net) i.opening i.launches i.creator i.tokens net.owner net.code
    fun j => Funds.noDelegate net.runtime &&
      i.issues.all (fun x => decide (x.asset.val ≠ 0 ∧ x.asset ∈ i.tokens)) &&
      FactorySeries.check net j i.issues next

def acceptsStart (boot : EVM.Bytes) (net : Profile) (i : Start) :=
  withStart boot net i fun _ => true

def withTrades (boot : EVM.Bytes) (net : Profile) (i : Input) (next : State → List Request → Bool) :=
  withStart boot net i.toStart fun k =>
    Book.ready i.participants i.creator && i.requests.any (next k)

def accepts (boot : EVM.Bytes) (net : Profile) (i : Input) :=
  withTrades boot net i fun k =>
    Book.check i.participants (roots k i.issues) (plan k i.issues i.tokens) i.tokens k

/-- A fresh participant set and a new input sequence may be chosen after
    publication. The schedule needs only the proper prefixes to forecast
    settlement. Full cell accounting additionally checks the last footprint. -/
structure Progress (net : Profile) (k : State) (xs : List Issue)
    (tokens : List Address) (creator : Address) : Prop where
  participants : Book.Participants (serviceSpecAt (initial net)).result
    (roots k xs) (plan k xs tokens) creator tokens k
  prefixes : Next.AfterPrefixesAt (initial net) (roots k xs) (plan k xs tokens) creator tokens k
  sequence : Next.Sequences (serviceSpecAt (initial net)).result
    (roots k xs) (plan k xs tokens) creator tokens k
  mixed : Next.Mixed (serviceSpecAt (initial net)).result
    (roots k xs) (plan k xs tokens) creator tokens k
  schedule : Next.Schedule (roots k xs) (plan k xs tokens) creator tokens k
  covered : Next.Covered (serviceSpecAt (initial net)).result
    (roots k xs) (plan k xs tokens) creator tokens k
  journal : ∀ who (trades : Option (List Request)), Book.ready who creator = true →
    trades.any (Book.check who (roots k xs) (plan k xs tokens) tokens k) = true →
    Book.Certified (serviceSpecAt (initial net)).result (roots k xs) (plan k xs tokens)
      creator tokens k who trades

def FromStart (boot : EVM.Bytes) (net : Profile) (i : Start) (post : State → Prop) : Prop :=
  ∃ j, FactoryStart.run (images boot net) i.opening i.launches i.creator i.tokens
      net.owner net.code = some j ∧
    FactoryStart.Ready (images boot net) i.opening i.launches i.creator i.tokens net.owner net.code j ∧
    (∀ x ∈ i.issues, x.asset ∈ i.tokens) ∧
    ∃ k, FactorySeries.run net j i.issues = some k ∧ Published net j i.issues k ∧
      Progress net k i.issues i.tokens i.creator ∧ post k

def Started (boot : EVM.Bytes) (net : Profile) (i : Start) :=
  FromStart boot net i fun _ => True

def Verified (boot : EVM.Bytes) (net : Profile) (i : Input) :=
  FromStart boot net i.toStart fun k =>
    Book.Certified (serviceSpecAt (initial net)).result (roots k i.issues)
      (plan k i.issues i.tokens) i.creator i.tokens k i.participants i.requests

private theorem progress (h : Delivery lp base actions net.boot net.runtime)
    (apart : net.owner ∉ tokens)
    (origins : ∀ x ∈ tokens, TokenPeers.Origin x creator j)
    (live : ∀ x ∈ tokens, j.ledger.code x ≠ [])
    (small : Funds.total j.ledger.balance < EVM.modulus)
    (safe : Funds.noDelegate net.runtime = true)
    (nz : ∀ x ∈ xs, x.asset.val ≠ 0)
    (published : Published net j xs k) : Progress net k xs tokens creator := by
  have subset : roots k xs ⊆ plan k xs tokens := fun _ mem => List.mem_append_left _ mem
  have start : ∀ d ∈ roots k xs, k.ledger.state.current d.target = d.post.current := by
    intro d mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl
  have ordinary : ∀ d ∈ roots k xs, Calls.precompile d.target = false := by
    intro d mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact published.native x hx
  have image : ∀ d ∈ roots k xs, d.image = net.runtime := by
    intro d mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact (published.pools x hx).1
  have atRoot := models h published nz
  have atToken := kept published apart origins live
  have audit := Book.executedAt (result := (serviceSpecAt (initial net)).result)
    (installed k xs tokens) start subset atRoot atToken (published.small small)
    (fun d hd => (image d hd).symm ▸ safe)
  have native : ∀ d ∈ plan k xs tokens, Calls.precompile d.target = false := by
    intro d mem
    rcases List.mem_append.mp mem with root | tok
    · exact ordinary d root
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp tok
    exact (atToken x hx).2.1
  have participants := Book.participantsAt (result := (serviceSpecAt (initial net)).result) (installed k xs tokens) native subset
    (fun d hd => (image d hd).trans h.image.2)
    (by rintro _ _ _ _ ⟨s,_,valid,_,rep⟩; exact ⟨s,valid,rep⟩) audit
  have after := Next.afterPrefixesAt (initial := initial net) ordinary subset
    (fun d hd => (image d hd).trans h.image.2) atToken audit
  have series := Next.installSeriesAt subset after audit
  exact ⟨participants,after,series.1,series.2,after.schedule,after.schedule.covered audit,
    fun _ _ => Book.certifyAt (installed k xs tokens) start subset atRoot atToken⟩

private theorem certify {boot : EVM.Bytes} {i : Start} {next : State → Bool}
    (h : Delivery lp base actions net.boot net.runtime) (cert : FactorySeries.Valid net)
    (ok : withStart boot net i next = true) :
    FromStart boot net i (fun k => next k = true) := by
  obtain ⟨j,created,r,pass⟩ := FactoryStart.certify ok
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨safe,assets⟩,more⟩ := pass
  obtain ⟨k,ran,published,used⟩ := FactorySeries.certify cert more
  exact ⟨j,created,r,fun x hx => (assets x hx).2,k,ran,published,
    progress h r.apart r.origins r.live r.small safe (fun x hx => (assets x hx).1) published,used⟩

/-- Deployment and publication establish progress for future workloads.
    No participants, requests or sample journal are prerequisites. -/
def SupportsStart (boot : EVM.Bytes) (cfg : DSL.AtomicFactory.Config)
    (factory poolBoot poolRuntime : EVM.Bytes) (make : FactoryEntry.Site) : Prop :=
  ∀ (owner : Address) (i : Start),
    let profile : Profile := ⟨cfg,factory,poolBoot,poolRuntime,make,owner⟩
    acceptsStart boot profile i = true → Started boot profile i

/-- An arbitrary number of tokens, successful registrations and subsequent
    requests. The result includes replay for every accepted continuation. -/
def Supports (boot : EVM.Bytes) (cfg : DSL.AtomicFactory.Config)
    (factory poolBoot poolRuntime : EVM.Bytes) (make : FactoryEntry.Site) : Prop :=
  ∀ (owner : Address) (i : Input),
    let profile : Profile := ⟨cfg,factory,poolBoot,poolRuntime,make,owner⟩
    accepts boot profile i = true → Verified boot profile i

variable {boot factory poolBoot poolRuntime : EVM.Bytes} {make : FactoryEntry.Site}
    {cfg : DSL.AtomicFactory.Config} (h : Delivery lp base actions poolBoot poolRuntime)
    (cert : FactoryLink.Refines cfg factory poolBoot poolRuntime make)

include h cert in
theorem supportsStart : SupportsStart boot cfg factory poolBoot poolRuntime make := by
  intro owner i profile ok
  simpa only [Started,eq_self] using certify (net := profile) (next := fun _ => true) h cert ok

include h cert in
theorem supports : Supports boot cfg factory poolBoot poolRuntime make := by
  intro owner i profile ok
  unfold accepts withTrades at ok
  obtain ⟨j,created,r,assets,k,ran,published,p,used⟩ := certify (net := profile) h cert ok
  obtain ⟨ready,checked⟩ := Bool.and_eq_true_iff.mp used
  exact ⟨j,created,r,assets,k,ran,published,p,p.journal _ _ ready checked⟩

end Hence.Market.FactoryHistory
