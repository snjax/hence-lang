import Hence.IR.Auto.Batch.LedgerCatalog

/-! Close a ledger catalog over the allowance keys computed from actual calls.
The header list is checked once, independently of any particular key domain.
Every reached frame still has to pass the ABI check, even on a reverted path. -/
namespace Hence.IR.Auto.Batch.Leaf.Ledger
open World DSL.Fixed

variable {Scope : Type} {c : Catalog Scope} {d : Domain} {hs : List Header}
  {token : Address} {fs : List Frame}

/-- Obtain static headers without having to construct a runtime key set. -/
def headers (family : Domain → Catalog Scope) := (family ⟨[],rfl⟩).entries

/-- The permit filter resolves by name. For a method that actually uses a
pair, require the entire header recognized by the key collector. -/
def soundHeader (h : Header) : Bool :=
  (resolve h).all fun m => match m with
    | .approve | .allowance | .transferFrom => h == simple m
    | _ => true

def validHeaders (hs : List Header) := hs.all soundHeader

def compatible (hs : List Header) (c : Catalog Scope) :=
  validHeaders hs && hs.all (c.entries.contains ·)

private theorem selectedKey {m : Token.Method} {f : Frame}
    (hit : matchesHeader (simple m) f = true) : key f = pair f m := by
  have ok := hit
  simp only [matchesHeader,decide_eq_true_eq] at ok
  obtain ⟨z,n,t,a⟩ := ok
  have sel : LP.dispatch (Pure.input f) = some m :=
    Token.selected ((LP.decoded_iff m _).mp (decoded z n t a)).1
  simp only [key,sel,Option.bind_some,hit,ite_true]

private theorem collectedKey {h : Header} {f : Frame} {k : PairScope.Key}
    (ok : soundHeader h = true) (hit : matchesHeader h f = true)
    (used : (resolve h).bind (pair f) = some k) : key f = some k := by
  obtain ⟨m,res,hasPair⟩ := Option.bind_eq_some_iff.mp used
  simp only [soundHeader,res,Option.all] at ok
  have same : h = simple m := by
    cases m <;> first | exact eq_of_beq ok | contradiction
  rw [same] at hit
  exact (selectedKey hit).trans hasPair

theorem Domain.permit_of_subset {h : Header} {f : Frame}
    (keys : collect token fs ⊆ d.keys) (ok : soundHeader h = true)
    (hit : matchesHeader h f = true) (mem : f ∈ fs) (own : f.owner = token) :
    d.permit h f = true := by
  unfold Domain.permit
  cases used : (resolve h).bind (pair f) with
  | none => rfl
  | some k =>
    change d.keys.contains k = true
    rw [List.contains_iff_mem]
    apply keys
    rw [collect,List.mem_eraseDups,List.mem_filterMap]
    exact ⟨f,List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr own⟩,collectedKey ok hit used⟩

theorem Domain.permit_of_collect {h : Header} {f : Frame}
    (keys : d.keys = collect token fs) (ok : soundHeader h = true)
    (hit : matchesHeader h f = true) (mem : f ∈ fs) (own : f.owner = token) :
    d.permit h f = true := by
  exact Domain.permit_of_subset (by rw [keys]; exact fun _ h => h) ok hit mem own

theorem covers (shape : compatible hs c = true) (filter : c.permit = d.permit)
    (keys : d.keys = collect token fs)
    (hits : ∀ f ∈ fs, f.owner = token → ∃ h ∈ hs, matchesHeader h f = true) :
    c.covers token fs = true := by
  obtain ⟨valid,inc⟩ := Bool.and_eq_true_iff.mp shape
  simp only [Catalog.covers,List.all_eq_true,decide_eq_true_eq]
  intro f mem own
  obtain ⟨h,row,hit⟩ := hits f mem own
  refine List.any_eq_true.mpr ⟨h,List.contains_iff_mem.mp (List.all_eq_true.mp inc h row),
    Bool.and_eq_true_iff.mpr ⟨hit,?_⟩⟩
  rw [filter]
  exact Domain.permit_of_collect keys (List.all_eq_true.mp valid h row) hit mem own

theorem covers_of_entries (valid : validHeaders hs = true) (entries : c.entries = hs)
    (filter : c.permit = d.permit) (keys : d.keys = collect token fs)
    (hits : ∀ f ∈ fs, f.owner = token → ∃ h ∈ hs, matchesHeader h f = true) :
    c.covers token fs = true := by
  refine covers (hs := hs) ?_ filter keys hits
  exact Bool.and_eq_true_iff.mpr ⟨valid,List.all_eq_true.mpr fun h mem =>
    List.contains_iff_mem.mpr (entries.symm ▸ mem)⟩

end Hence.IR.Auto.Batch.Leaf.Ledger
