import FormalEVM.IR.Auto.Batch.PairHistory
import FormalEVM.IR.Auto.UniqueCells

/-! Infer the storage keys that a sequence of direct invocations may need.
The index is only a witness. We check every entry against its reverse lookup
so the proof does not depend on the hash table's insertion policy. -/
namespace FormalEVM.IR.Auto.Batch.PairScope
open EVM World.Execution DSL.Fixed FrameProof Coverage PairReceipts

abbrev Key := Nat × Nat
variable {σ : Type} {ds : List (Endpoint σ)} {r w : List Nat} {calls : List Invocation}

def admitted (f : World.Frame) (d : Endpoint σ) : Bool :=
  let i := World.Pure.input f
  Region.sig i == FixedEntry.tag d.header && i.value == 0 && decide (d.header.size ≤ i.data.length)

def keys (ds : List (Endpoint σ)) (r w : List Nat) (f : World.Frame) : List Key :=
  let i := World.Pure.input f
  let x := WP.words i 4
  let y := WP.words i 36
  ((pick ds r).filterMap fun d =>
    if admitted f d && x < 2^160 && y < 2^160 then some (x,y) else none) ++
  ((pick ds w).filterMap fun d =>
    if admitted f d && WidthGuard.accepted d.header i then some (key d f) else none)

def collect (ds : List (Endpoint σ)) (r w : List Nat) (calls : List Invocation) :=
  calls.flatMap fun i => keys ds r w i.frame

def scope (entries : List Key) : LP.Scope := fun x y => (x,y) ∈ entries

theorem includes {f : World.Frame} {entries : List Key}
    (inside : keys ds r w f ⊆ entries) :
    PairHistory.Covers ds r w (scope entries) f := by
  intro d _ hit ok
  have pass : admitted f d = true := by
    unfold Hit at hit
    unfold Allows Region.allowed at ok
    simp [admitted,hit,ok.1,ok.2]
  constructor
  · intro getter valid
    apply inside
    apply List.mem_append_left
    exact List.mem_filterMap.mpr ⟨d,getter,by simp [pass,valid.1,valid.2]⟩
  · intro writer valid
    apply inside
    apply List.mem_append_right
    exact List.mem_filterMap.mpr ⟨d,writer,by simp [pass,valid]⟩

theorem covers : ∀ i ∈ calls, PairHistory.Covers ds r w (scope (collect ds r w calls)) i.frame := by
  intro i mem
  exact includes fun _ h => List.mem_flatMap.mpr ⟨i,mem,h⟩

def check (digest : Key → Nat) (entries : List Key) : Bool :=
  SlotIndex.check digest id (SlotIndex.unique entries)

theorem separate {entries : List Key}
    (h : check (fun k => LP.limit k.1 k.2) entries = true) : LP.Separate (scope entries) := by
  intro a b c d ha hc eq
  exact Prod.mk.inj (SlotIndex.sound h (a := (a,b)) (b := (c,d))
    (SlotIndex.mem_unique.mpr ha) (SlotIndex.mem_unique.mpr hc) eq)

theorem conflict {digest : Key → Nat} {entries : List Key}
    (bad : check digest entries = false) :
    ∃ a ∈ entries, ∃ b ∈ entries, digest a = digest b ∧ a ≠ b := by
  obtain ⟨a,ha,b,hb,fail⟩ := SlotIndex.conflict bad
  exact ⟨a,SlotIndex.mem_unique.mp ha,b,SlotIndex.mem_unique.mp hb,fail⟩

theorem checked (h : check (fun k => LP.limit k.1 k.2) (collect ds r w calls) = true) :
    LP.Separate (scope (collect ds r w calls)) ∧
    ∀ i ∈ calls, PairHistory.Covers ds r w (scope (collect ds r w calls)) i.frame :=
  ⟨separate h,covers⟩

/-- Only these fields can affect which pair is accessed. A finite set of
requests covers any ordering or repetition, including different gas limits,
transaction boundaries and static contexts. -/
structure Request where
  sender : World.Address
  value : Nat
  data : Bytes

def project (f : World.Frame) : Request := ⟨f.sender, f.value, f.data⟩
def probe (q : Request) : Invocation := ⟨⟨0,0,q.sender,q.value,q.data,0,false⟩,none⟩

def Within (ds : List (Endpoint σ)) (r w : List Nat) (requests : List Request) (f : World.Frame) :=
  keys ds r w f ⊆ collect ds r w (requests.map probe)

/-- A request file names a set of cells. It need not enumerate all amounts,
recipients or selectors that can use those cells. -/
def Covered (ds : List (Endpoint σ)) (r w : List Nat) (requests : List Request) :=
  ∃ live, LP.Separate live ∧
    ∀ f, Within ds r w requests f → PairHistory.Covers ds r w live f

theorem requests {qs : List Request}
    (h : check (fun k => LP.limit k.1 k.2) (collect ds r w (qs.map probe)) = true) :
    Covered ds r w qs :=
  ⟨_,separate h,fun _ inside => includes inside⟩

theorem Covered.within {qs : List Request} (ok : Covered ds r w qs)
    (inputs : ∀ i ∈ calls, Within ds r w qs i.frame) :
    ∃ live, LP.Separate live ∧ ∀ i ∈ calls, PairHistory.Covers ds r w live i.frame := by
  obtain ⟨live,sep,all⟩ := ok
  exact ⟨live,sep,fun i mem => all _ (inputs i mem)⟩

theorem Covered.series {qs : List Request} (ok : Covered ds r w qs)
    (inputs : ∀ i ∈ calls, project i.frame ∈ qs) :
    ∃ live, LP.Separate live ∧ ∀ i ∈ calls, PairHistory.Covers ds r w live i.frame := by
  apply ok.within
  intro i mem _ used
  exact List.mem_flatMap.mpr ⟨probe (project i.frame),List.mem_map_of_mem (inputs i mem),used⟩

macro "verify_pair_scope" : tactic =>
  `(tactic| first
    | apply FormalEVM.IR.Auto.Batch.PairScope.requests <;> native_decide
    | exact FormalEVM.IR.Auto.Batch.PairScope.covers
    | apply FormalEVM.IR.Auto.Batch.PairScope.separate <;> native_decide
    | apply FormalEVM.IR.Auto.Batch.PairScope.checked <;> native_decide)

end FormalEVM.IR.Auto.Batch.PairScope
