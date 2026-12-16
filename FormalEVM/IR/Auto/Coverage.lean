import FormalEVM.IR.Auto.ActionTable
import FormalEVM.IR.Auto.Remote.Sequence.Link
import FormalEVM.IR.Auto.QueryLink
import FormalEVM.IR.Auto.Narrow
import FormalEVM.IR.Auto.EventfulHeader

/-! Coverage of a fixed ABI by independently checked, heterogeneous entry paths.
Only the row numbers enter the permutation check. Endpoint closures and proof terms stay opaque.
A new proof mode must provide concrete bytecode semantics here. -/
namespace FormalEVM.IR.Auto.Coverage
open EVM World.Execution DSL.Fixed FrameProof
set_option maxHeartbeats 500000

/-- The storage projection and list of allowed events are shared by all modes. -/
inductive Mode (σ : Type) where
  | getter (fields : List (Surface.FieldRead σ))
  | query (bounds : σ → Prop) (slots : Query.Reads σ)
  | write
  | emit (bounds : σ → Prop)
  | narrow
  | guarded (bounds : σ → Prop)
  | acknowledged (bounds : σ → Prop)
  | remote (bounds : σ → Prop)
  | sequence (bounds : σ → Prop)

def Mode.calls : Mode σ → Bool
  | .remote _ | .sequence _ => true
  | .getter _ | .query .. | .write | .emit _ | .narrow | .guarded _ | .acknowledged _ => false

structure Group (σ : Type) where
  indices : List Nat
  mode : Mode σ

variable {gated : Bool} {σ : Type} {c : Bytes} {p : Bucket.Plan} {ds : List (Endpoint σ)}
  {events : List Event} {encode : σ → List Nat} {gs : List (Group σ)} {rows : List FixedEntry.Row}

def Linked (c : Bytes) (p : Bucket.Plan) (encode : σ → List Nat) (events : List Event)
    (mode : Mode σ) (d : Endpoint σ) (gated : Bool := true) : Prop :=
  match mode with
  | .getter fields => Surface.View c p d (Surface.Represents fields) gated
  | .query inv slots => Query.Linked c p (Eventful.Ready inv encode) slots d
  | .write => FrameProof.Linked c p encode d
  | .emit inv => Eventful.Linked events inv c p encode d
  | .narrow => WidthGuard.Linked c p (Fits encode) (Eventful.Agrees events encode) d
  | .guarded inv => WidthGuard.Linked c p (Eventful.Ready inv encode) (Eventful.Agrees events encode) d
  | .acknowledged inv =>
    WidthGuard.LinkedHeader c p (Eventful.Ready inv encode) (Eventful.WithReply events encode) d gated
  | .remote inv => Remote.Linked c p (Eventful.Ready inv encode) encode d
  | .sequence inv => Remote.Sequence.Linked c p (Eventful.Ready inv encode) encode d

def Proofs (c : Bytes) (p : Bucket.Plan) (encode : σ → List Nat) (events : List Event)
    (ds : List (Endpoint σ)) (gs : List (Group σ)) (gated : Bool := true) : Prop :=
  match gs with
  | [] => True
  | g :: more =>
    (∀ d ∈ pick ds g.indices, Linked c p encode events g.mode d gated) ∧ Proofs c p encode events ds more gated

theorem Proofs.member (certs : Proofs c p encode events ds gs gated)
    {g : Group σ} (mem : g ∈ gs) :
    ∀ d ∈ pick ds g.indices, Linked c p encode events g.mode d gated := by
  induction gs with
  | nil => simp at mem
  | cons a gs ih =>
    rw [Proofs] at certs
    rcases List.mem_cons.mp mem with rfl|rest
    · exact certs.1
    · exact ih certs.2 rest

def Proved (c : Bytes) (p : Bucket.Plan) (encode : σ → List Nat) (events : List Event)
    (ds : List (Endpoint σ)) (gs : List (Group σ)) (d : Endpoint σ) (gated : Bool := true) :=
  ∃ g ∈ gs, d ∈ pick ds g.indices ∧ Linked c p encode events g.mode d gated

structure Complete (c : Bytes) (p : Bucket.Plan) (encode : σ → List Nat) (events : List Event)
    (ds : List (Endpoint σ)) (gs : List (Group σ)) : Prop where
  routed : ∃ rows, FixedEntry.Checked c p (ds.map Endpoint.header) rows
  partition : (gs.flatMap Group.indices).Perm (List.range ds.length)
  covered : ∀ d ∈ ds, Proved c p encode events ds gs d

theorem verify (router : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (partition : (gs.flatMap Group.indices).Perm (List.range ds.length))
    (certs : Proofs c p encode events ds gs) : Complete c p encode events ds gs := by
  refine ⟨⟨rows,router⟩,partition,?_⟩
  intro d mem
  obtain ⟨k,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨g,present,inGroup⟩ := List.mem_flatMap.mp (partition.mem_iff.mpr (List.mem_range.mpr lt))
  have incl : ds[k] ∈ pick ds g.indices :=
    List.mem_filterMap.mpr ⟨k,inGroup,List.getElem?_eq_getElem lt⟩
  exact ⟨g,present,incl,certs.member present _ incl⟩

private theorem injectiveOn {α β : Type} {xs : List α} {f : α → β} {x y : α}
    (ok : (xs.map f).Nodup) (hx : x ∈ xs) (hy : y ∈ xs) (eq : f x = f y) : x = y := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
  have a : i < (xs.map f).length := by simpa using hi
  have b : j < (xs.map f).length := by simpa using hj
  have same : i = j := (ok.getElem_inj (hi := a) (hj := b)).mp (by simpa using eq)
  subst j
  rfl

-- Keep both functions abstract while rewriting map_map. Expanding Keccak here
-- makes conversion scale with the hash computation even for symbolic headers.
private theorem injectiveMap {α β γ : Type} {xs : List α} {f : α → β} {k : β → γ} {x y : α}
    (ok : ((xs.map f).map k).Nodup) (hx : x ∈ xs) (hy : y ∈ xs) (eq : k (f x) = k (f y)) : x = y := by
  rw [List.map_map] at ok
  exact injectiveOn ok hx hy eq

/-- A selector uniquely identifies its source method, even across proof modes. -/
theorem uniqueSelector {guarded : Bool} (route : ∃ rows, FixedEntry.Checked c p (ds.map Endpoint.header) rows guarded)
    {d e : Endpoint σ} (a : d ∈ ds) (b : e ∈ ds)
    (eq : FixedEntry.tag d.header = FixedEntry.tag e.header) : d = e := by
  obtain ⟨_,router⟩ := route
  exact injectiveMap router.distinct a b eq

theorem Complete.unique (ok : Complete c p encode events ds gs)
    {d e : Endpoint σ} (a : d ∈ ds) (b : e ∈ ds)
    (eq : FixedEntry.tag d.header = FixedEntry.tag e.header) : d = e :=
  uniqueSelector ok.routed a b eq

/-- Classification includes the exact failure outcomes and gas for a locked
owner, an unknown selector and a rejected fixed-width ABI envelope.
Type-specific decoding is part of the selected method certificate. -/
def Dispatch (c : Bytes) (p : Bucket.Plan) (encode : σ → List Nat) (events : List Event)
    (ds : List (Endpoint σ)) (gs : List (Group σ)) :=
  ∀ (j : State) (f : World.Frame), j.ledger.code f.codeAt = c →
    World.Calls.precompile f.codeAt = false →
    (Gate.locked j f.owner → run j f = some (Gate.refusal j f.gas)) ∧
    (¬Gate.locked j f.owner →
      let i := World.Pure.input f
      ((∀ d ∈ ds, Region.sig i ≠ FixedEntry.tag d.header) ∧
        run j f = if f.gas < GatedBucket.fee p f + 5 then some ⟨j,.exception,0,[]⟩
                  else some ⟨j,.reverted [],f.gas - (GatedBucket.fee p f + 5),[]⟩) ∨
      (∃ d ∈ ds, Region.sig i = FixedEntry.tag d.header ∧
        (∀ e ∈ ds, Region.sig i = FixedEntry.tag e.header → d = e) ∧
        (if Region.allowed d.header.size i then Proved c p encode events ds gs d
         else run j f = if f.gas < FixedEntry.fee p f d.header + 5 then some ⟨j,.exception,0,[]⟩
                        else some ⟨j,.reverted [],f.gas - (FixedEntry.fee p f d.header + 5),[]⟩)))

theorem Complete.dispatch (ok : Complete c p encode events ds gs) :
    Dispatch c p encode events ds gs := by
  obtain ⟨_,router⟩ := ok.routed
  intro j f code native
  constructor
  · have installed := GatedBucket.installed router.router
    rw [←code] at installed
    exact installed.run_locked (f := f) native
  intro busy
  have free : j.ledger.state.transient f.owner 0 = 0 := Classical.byContradiction busy
  by_cases hit : ∃ d ∈ ds, Region.sig (World.Pure.input f) = FixedEntry.tag d.header
  · obtain ⟨d,mem,same⟩ := hit
    right
    refine ⟨d,mem,same,fun _ h eq => ok.unique mem h (same.symm.trans eq),?_⟩
    split
    · exact ok.covered d mem
    · exact router.malformed code native free (List.mem_map_of_mem mem) same (by assumption)
  · have miss := fun d (h : d ∈ ds) eq => hit ⟨d,h,eq⟩
    left
    refine ⟨miss,router.unknown code native free ?_⟩
    intro h mem
    obtain ⟨d,h',rfl⟩ := List.mem_map.mp mem
    exact miss d h'

end FormalEVM.IR.Auto.Coverage
