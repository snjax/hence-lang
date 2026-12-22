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
  {creator : Address} {lp base actions who : List Nat} {trades : Option (List Request)}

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

def check (net : Profile) (j : State) (xs : List Issue) (tokens : List Address)
    (creator : Address) (who : List Nat) (trades : Option (List Request)) : Bool :=
  xs.all (fun x => decide (x.asset.val ≠ 0 ∧ x.asset ∈ tokens)) &&
    Book.ready who creator &&
    FactorySeries.check net j xs fun k =>
      trades.any (Book.check who (roots k xs) (plan k xs tokens) tokens k)

def Result (net : Profile) (j : State) (xs : List Issue) (tokens : List Address)
    (creator : Address) (who : List Nat) (trades : Option (List Request)) : Prop :=
  (∀ x ∈ xs, x.asset ∈ tokens) ∧
  ∃ k, FactorySeries.run net j xs = some k ∧ Published net j xs k ∧
    Book.Certified (serviceSpecAt (initial net)).result (roots k xs) (plan k xs tokens)
      creator tokens k who trades

theorem certify (h : Delivery lp base actions net.boot net.runtime)
    (cert : FactorySeries.Valid net) (apart : net.owner ∉ tokens)
    (origins : ∀ x ∈ tokens, TokenPeers.Origin x creator j)
    (live : ∀ x ∈ tokens, j.ledger.code x ≠ [])
    (ok : check net j xs tokens creator who trades = true) :
    Result net j xs tokens creator who trades := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨assets,ready⟩,pass⟩ := ok
  obtain ⟨k,ran,published,used⟩ := FactorySeries.certify cert pass
  refine ⟨fun x hx => (assets x hx).2,k,ran,published,Book.certifyAt
    (installed k xs tokens) ?_ (fun _ mem => List.mem_append_left _ mem)
    (models h published (fun x hx => (assets x hx).1))
    (kept published apart origins live) ready used⟩
  intro d mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  rfl

open Batch.ValueReplay

/-- Only the two certified images may be chosen for the initial deployments. -/
def images (boot : EVM.Bytes) (net : Profile) : Images :=
  [(Token.init,Token.code),(boot,net.code)]

structure Input where
  opening : Balances
  launches : List Transaction
  creator : Address
  tokens : List Address
  issues : List Issue
  participants : List Nat
  requests : Option (List Request)

def accepts (boot : EVM.Bytes) (net : Profile) (i : Input) :=
  FactoryStart.check (images boot net) i.opening i.launches i.creator i.tokens net.owner net.code
    fun j => check net j i.issues i.tokens i.creator i.participants i.requests

def Verified (boot : EVM.Bytes) (net : Profile) (i : Input) :=
  ∃ j, FactoryStart.run (images boot net) i.opening i.launches i.creator i.tokens
      net.owner net.code = some j ∧
    FactoryStart.Ready (images boot net) i.opening i.launches i.creator i.tokens net.owner net.code j ∧
    Result net j i.issues i.tokens i.creator i.participants i.requests

/-- An arbitrary number of tokens, successful registrations and subsequent
    requests. The result includes replay for every accepted continuation. -/
def Supports (boot : EVM.Bytes) (cfg : DSL.AtomicFactory.Config)
    (factory poolBoot poolRuntime : EVM.Bytes) (make : FactoryEntry.Site) : Prop :=
  ∀ (owner : Address) (i : Input),
    let profile : Profile := ⟨cfg,factory,poolBoot,poolRuntime,make,owner⟩
    accepts boot profile i = true → Verified boot profile i

theorem supports {boot factory poolBoot poolRuntime : EVM.Bytes} {make : FactoryEntry.Site}
    {cfg : DSL.AtomicFactory.Config} (h : Delivery lp base actions poolBoot poolRuntime)
    (cert : FactoryLink.Refines cfg factory poolBoot poolRuntime make) :
    Supports boot cfg factory poolBoot poolRuntime make := by
  intro owner i profile ok
  obtain ⟨j,ran,r,pass⟩ := FactoryStart.certify ok
  exact ⟨j,ran,r,certify (net := profile) h cert r.apart r.origins r.live pass⟩

end Hence.Market.FactoryHistory
