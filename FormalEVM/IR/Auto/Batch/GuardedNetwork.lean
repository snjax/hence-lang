import FormalEVM.IR.Auto.Batch.ProjectAfter
import FormalEVM.IR.Auto.Batch.GuardedRoles
import FormalEVM.IR.Auto.Batch.GuardedFunding

/-! Infer deployed images, provider coverage and child histories for the
    exact same receipts as the proxy. Failures of the key checks have
    witnesses in the input or in the executed provider frames. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectSymbolic
open World World.Execution Proof ServiceReplay DSL.Fixed FrameProof ProjectNetwork
open Proof.Account.Proxy

attribute [local irreducible] World.Execution.run Creation.run driveJournal
set_option maxRecDepth 5000
set_option maxHeartbeats 650000
variable {α β : Type} {left : PairProxy.Model α} {right : PairProxy.Model β}
    {extend : α → β} {cfg : Config} {boot : Bytes} {other images : Images}
    {peers : List (Nat × Address)} {i n : Nat} {j : State} {item : Bundle.Item}
    {p : Timed.Plan} {ctor : Constructor α} {targets : α → List Nat}
    {codes : List Bytes} {domains : Domains} {a b : ProjectNetwork.Audit}

def includeImpl (peers : List (Nat × Address)) (cfg : Config) (i n : Nat) :=
  peers ++ [(i,cfg.first),(n,cfg.second)]

def withImpl (cfg : Config) (targets : α → List Nat) (z : α) :=
  targets z ++ [cfg.first.val,cfg.second.val]

/-- The two implementation addresses are code targets only. Ordinary root
    transactions address the proxy or one of the declared token instances. -/
def NetworkInputs (addr : Address) (peers : List (Nat × Address)) (j : State)
    (xs : List ServiceReplay.Request) :=
  (∀ i ∈ xs, i.opening.isSome = true ∧ i.frame.codeAt = i.frame.owner ∧
    i.frame.owner ∈ addr :: peers.map Prod.snd) ∧
  ∀ before i after qs k, xs = before ++ i :: after →
    driveJournal j before = some (qs,k) → i.payable k

/-- Check pure call shape first. Requests without ETH or fees are funded in
    every state, so the common path does not replay any execution prefix. -/
def networkFunding (addr : Address) (peers : List (Nat × Address)) (j : State)
    (xs : List ServiceReplay.Request) : Bool :=
  xs.all (fun i => i.opening.isSome && i.frame.codeAt == i.frame.owner &&
    (addr :: peers.map Prod.snd).contains i.frame.owner) &&
  (xs.all (fun i => i.frame.value == 0 && i.fee.isNone) || ServiceReplay.funded j xs)

theorem NetworkInputs.ofFunding {addr : Address} {xs : List ServiceReplay.Request}
    (checked : networkFunding addr peers j xs = true) : NetworkInputs addr peers j xs := by
  simp only [networkFunding,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    beq_iff_eq,List.contains_iff_mem,Option.isNone_iff_eq_none] at checked
  refine ⟨fun i mem => ⟨(checked.1 i mem).1.1,(checked.1 i mem).1.2,(checked.1 i mem).2⟩,?_⟩
  intro before t after qs k eq ran
  rcases checked.2 with free | enough
  · have mem : t ∈ xs := eq.symm ▸ List.mem_append_right _ (.head _)
    exact ServiceReplay.Request.free.payable (free t mem) k
  · exact funded.payable (after := after) (eq ▸ enough) ran

private theorem installedImpl {d : Start} {s : EVM.Storage.State} {fee : Nat} {l r : Bytes}
    (different : cfg.first ≠ cfg.second) (first : images[i]? = some (l,left.code))
    (second : images[n]? = some (r,right.code))
    (ready : Ready images (includeImpl peers cfg i n)
      (Creation.activate d.request.addr cfg.gatedRuntime s d.peers {})
      (client d boot cfg.gatedRuntime s fee)) :
    PairProxy.Implementations cfg d.request.addr left.code right.code d.peers := by
  have one : (i,cfg.first) ∈ includeImpl peers cfg i n := List.mem_append_right _ (.head _)
  have two : (n,cfg.second) ∈ includeImpl peers cfg i n := List.mem_append_right _ (.tail _ (.head _))
  obtain ⟨_,x,nx,lx⟩ := ready.role one first
  obtain ⟨_,y,ny,ly⟩ := ready.role two second
  exact ⟨x.symm,y.symm,different,(ready.linked _ (.head _)).native,nx,ny,
    (Creation.others x).1.symm.trans lx,(Creation.others y).1.symm.trans ly⟩

def Alias (ks : List PairScope.Key) :=
  (∃ k ∈ ks, slot k = tag) ∨ Collision ks

theorem aliasOfFailure {ks : List PairScope.Key} (fail : PairProxy.apart ks = false) : Alias ks := by
  rcases Bool.and_eq_false_iff.mp fail with admin | pair
  · obtain ⟨k,mem,hit⟩ := List.all_eq_false.mp admin
    exact .inl ⟨k,mem,by simpa [slot] using hit⟩
  · exact .inr (PairScope.conflict pair)

/-- The provider witnesses are calculated on exactly the `qs` for the
    proxy and use its finalized state. No user-supplied receipts. -/
def GuardedNetwork (cfg : Config) (boot : Bytes) (other : Images) (p : Timed.Plan)
    (ctor : Constructor α) (left : PairProxy.Model α) (right : PairProxy.Model β)
    (extend : α → β) (ps : List Deploy) (c : Deploy) (peers : List (Nat × Address)) (i n : Nat)
    (targets : α → List Nat) (domains : Domains) (result : ProjectNetwork.Audit) : Prop :=
  let images := (boot,cfg.gatedRuntime)::other
  let declared := includeImpl peers cfg i n
  Valid images ps c → roles ps = declared → Selects ctor (withImpl cfg targets) ps c →
  ∃ d s fee, locate images (history images ps c) = some d ∧
    Creation.run (boot ++ d.tx.input) d.request = .created cfg.gatedRuntime s fee ∧
    let start := Creation.activate d.request.addr cfg.gatedRuntime s d.peers {}
    let root := client d boot cfg.gatedRuntime s fee
    let net := plan images declared start root
    ∃ z, Timed.invoke ctor d.request (decode p.types.length d.tx.input) = .done z ∧
      Timed.Exact (left.slots z) s ∧
      ∀ xs, NetworkInputs d.request.addr peers start xs →
        let ks := PairProxy.mixedKeys d.request.addr left right xs
        if PairProxy.apart ks then
          PairProxy.GatedExecutes left right extend cfg d.request.addr ks start xs (.inl z) ∧
          ∃ qs k, driveJournal start xs = some (qs,k) ∧ ServiceNetwork.Observed net qs k ∧
            if passes domains root qs then result start root net xs qs k else Conflict domains root qs
        else Alias ks

theorem guardedNetwork {ps : List Deploy} {c : Deploy} {l r : Bytes}
    (project : PairProxy.GuardedProject cfg boot p ctor left right extend targets codes)
    (verified : Timed.Verified boot cfg.gatedRuntime p ctor left.slots
      (fun z => left.safe z ∧ left.pairs z = fun _ _ => 0))
    (different : cfg.first ≠ cfg.second)
    (first : ((boot,cfg.gatedRuntime)::other)[i]? = some (l,left.code))
    (second : ((boot,cfg.gatedRuntime)::other)[n]? = some (r,right.code))
    (matchCodes : providerCodes ((boot,cfg.gatedRuntime)::other) peers = codes)
    (leaves : codes.all World.Execution.Coverage.localOnly = true)
    (family : Family boot cfg.gatedRuntime other ctor (withImpl cfg targets) ps c
      (includeImpl peers cfg i n) a)
    (resolve : ResolvesAll domains a b) :
    GuardedNetwork cfg boot other p ctor left right extend ps c peers i n targets domains b := by
  intro valid order selected
  obtain ⟨bound,d,s,fee,found,made,ready,run⟩ := family valid order selected
  have impl := installedImpl different first second ready
  obtain ⟨_,z,src,exactSlots,works⟩ := project _ _ _ _ _ _ made impl
  have width := congrArg List.length verified.abi
  simp only [List.length_map] at width
  have chosen := selectedAt bound found (z := z) (by rw [← width]; exact src)
  simp only [withImpl,includeImpl,List.map_append,List.map_cons,List.map_nil,
    List.append_cancel_right_eq] at chosen
  obtain ⟨loaded,localCodes⟩ := pinnedRoles (declared := peers) ready
    (fun _ mem => List.mem_append_left _ mem)
  rw [matchCodes,← chosen] at loaded
  refine ⟨d,s,fee,found,made,z,src,exactSlots,?_⟩
  intro xs pay
  dsimp only
  split
  next ok =>
    have inputs : PairProxy.LocalRequests d.request.addr
        (Creation.activate d.request.addr cfg.gatedRuntime s d.peers {}) xs := by
      refine ⟨?_,pay.2⟩
      intro t mem
      obtain ⟨fresh,direct,inside⟩ := pay.1 t mem
      refine ⟨fresh,direct,?_⟩
      intro away
      rw [direct]
      obtain ⟨ordinary,member⟩ := localCodes _ ((List.mem_cons.mp inside).resolve_left away)
      rw [matchCodes] at member
      exact ⟨ordinary,List.all_eq_true.mp leaves _ member⟩
    have live := works loaded xs inputs ok
    refine ⟨live,?_⟩
    obtain ⟨qs,k,_,ran,_⟩ := live
    have adm : ServiceRoots.admission _ _ xs = true :=
      (ready.decides xs).mpr (ServiceRoots.Admits.of_run ran (by
        intro t mem
        obtain ⟨_,code,own⟩ := pay.1 t mem
        refine ⟨code,?_⟩
        simp only [plan,Bundle.sites,List.map_cons,List.map_map]
        change t.frame.owner ∈ d.request.addr :: (includeImpl peers cfg i n).map Prod.snd
        rcases List.mem_cons.mp own with eq | peer
        · exact List.mem_cons.mpr (.inl eq)
        · obtain ⟨role,mem,eq⟩ := List.mem_map.mp peer
          exact .tail _ (List.mem_map.mpr ⟨role,List.mem_append_left _ mem,eq⟩)))
    obtain ⟨rs,t,played,_,_,seen,_,audit⟩ := run xs adm
    cases Option.some.inj (played.symm.trans ran)
    refine ⟨_,_,played,seen,?_⟩
    split
    · exact resolve (by assumption) audit
    · exact conflict (Bool.eq_false_iff.mpr (by assumption))
  next bad => exact aliasOfFailure (Bool.eq_false_iff.mpr bad)

theorem withNetwork {P Q : Prop} (project : P) (network : P → Q) : P ∧ Q :=
  ⟨project,network project⟩

end FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectSymbolic
