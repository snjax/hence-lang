import FormalEVM.IR.Auto.Batch.AddressReads
import FormalEVM.IR.Auto.Batch.AddressTail
import FormalEVM.IR.Auto.Batch.Local

namespace FormalEVM.IR.Auto.Batch.AddressReads
open EVM DSL.Fixed Surface FrameProof
variable {guarded : Bool} {σ : Type} {rt : Bytes} {router : Bucket.Plan} {ds : List (Endpoint σ)}
    {layout rs : List (FieldRead σ)} {rows : List FixedEntry.Row}
    {labels tags reads : List Nat} {ts : List WP.Trace}

theorem size (r : FieldRead σ) :
    r.endpoint.header.size = (endpoint r).header.size := by
  unfold endpoint
  split
  · next h => rw [FieldRead.endpoint, h.1]; rfl
  · rfl

private theorem admit {a : σ} {r : FieldRead σ} (x : Nat) (ctx : Context)
    (word : x < 2^160 → Atom.uint.accepts (r.get a x) = true) :
    (query r.name [.scalar .address] .uint
      (fun a _ k => show Flow Nat from pure (r.get a k))).admit a ctx [x] =
      if x < 2^160 then .done {state := a, values := [r.get a x]} else .fail := by
  by_cases h : x < 2^160
  · have bound := word h
    simp only [Atom.accepts, decide_eq_true_eq] at bound
    simp [Endpoint.admit, query, Header.accepts, Header.layout, Field.layout,
      DSL.Fixed.accepts, Atom.accepts, applyArgs, Field.decode, Atom.decode, require,
      Bind.bind, Pure.pure, Flow.bind, h, bound]
  · simp [Endpoint.admit, query, Header.accepts, Header.layout, Field.layout,
      DSL.Fixed.accepts, Atom.accepts, h]

/-- The range check for an address is part of the input ABI. It fails for
    noncanonical words, even if the underlying function is total on Nat. -/
theorem agreesAt {a : σ} {s : Storage.State} {r : FieldRead σ}
    (ctx : Context) (i : Input) (mem : r ∈ layout) (rep : Represents layout a s) :
    wanted r s (arg i) (Agrees (endpoint r) a ctx i s) := by
  unfold endpoint
  split
  · next row =>
    have cell := rep r mem
    simp only [row.1, row.2, Option.getD] at cell
    have admitted := admit (r := r) (a := a) (arg i) ctx fun h => (cell _ h).2
    simp only [wanted, row.1]
    split
    next small =>
      rw [ite_eq_left small] at admitted
      exact Or.inr ⟨_,_,rfl,congrArg (write 32) (cell _ small).1,rfl,admitted⟩
    next big =>
      rw [ite_eq_right big] at admitted
      exact Or.inl ⟨rfl,rfl,rfl,admitted⟩
  · exact Surface.agrees mem rep

private theorem checked (ok : FixedEntry.Checked rt router (ds.map Endpoint.header) rows guarded)
    (scan : jumpdests rt = labels)
    (bytes : Surface.checkAt guarded rt router labels rs tags ts = true) (lifted : semantics rs ts)
    (member : rs ⊆ layout) (known : rs.map endpoint ⊆ ds)
    (wire : rs.map (fun r => FixedEntry.tag (endpoint r).header) = tags) :
    Surface.Views rt router layout (rs.map endpoint) guarded := by
  subst tags
  induction rs generalizing ts with
  | nil => simp [Surface.Views]
  | cons r rs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      simp only [List.map_cons, Surface.checkAt, Bool.and_eq_true, List.any_eq_true,
        decide_eq_true_eq, size] at bytes
      obtain ⟨⟨m,mem,⟨tag,gate⟩,trace⟩,rest⟩ := bytes
      obtain ⟨realized,tail⟩ := lifted
      intro d hd
      rcases List.mem_cons.mp hd with rfl|later
      · apply Surface.certify ok (List.mem_map_of_mem (known List.mem_cons_self)) mem tag gate
        intro a s ctx e i rep path
        have post := agreesAt ctx i (member List.mem_cons_self) rep
        exact WP.Trace.sound scan trace path (realized (WP.words i) i e s _ post)
      · exact ih (bytes := rest) tail (fun _ h => member (List.mem_cons_of_mem _ h))
          (fun _ h => known (List.mem_cons_of_mem _ h)) _ later

/-- Check selectors against the actual DSL header. Only the byte length
    and bounded read trace can be shared with the uint-indexed implementation. -/
theorem readSet
    (entries : FixedEntry.Checked rt router (ds.map Endpoint.header) rows guarded)
    (scan : jumpdests rt = labels)
    (paths : Surface.checkAt guarded rt router labels layout (pick tags reads) ts = true)
    (trace : semantics layout ts)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (bind : layout.map endpoint = pick ds reads) :
    Surface.Views rt router layout (pick ds reads) guarded := by
  rw [← bind]
  refine checked entries scan paths trace (fun _ h => h) (bind ▸ pick_subset ds) ?_
  change layout.map ((fun d => FixedEntry.tag d.header) ∘ endpoint) = _
  rw [← List.map_map,bind,← wire,pick_map]

/-- Pointwise equality avoids evaluating the list of all addresses. -/
theorem project {encode : σ → List Nat}
    (same : ∀ a, ∀ r ∈ layout, ∀ k, k < r.count.getD 1 →
      (encode a)[r.slot + k]? = some (r.get a k)) :
    Projection layout encode := by
  intro a r mem
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_take, List.getElem?_drop, List.getElem?_map]
  split
  next hk => rw [same a r mem k hk, List.getElem?_range hk]; rfl
  next hk =>
    rw [List.getElem?_eq_none (by rw [List.length_range]; exact Nat.le_of_not_gt hk)]
    rfl

macro "verify_address_projection " rows:ident ", " slots:ident ", " fields:ident ", "
    balances:ident : tactic =>
  `(tactic| (
    apply project
    intro state
    simp only [$rows:ident, List.forall_mem_cons, List.not_mem_nil, false_implies,
      forall_const, and_true, scalar, array, Option.getD, $slots:ident, $fields:ident, $balances:ident]
    repeat' apply And.intro
    all_goals first
      | (intros; exact True.intro)
      | (intro k hk; exact AddressTail.read _ _ rfl hk)
      | (intro k hk; have zero : k = 0 := by omega
         rw [zero, AddressTail.readScalar _ _ (by simp)]; rfl)))

/-- Eliminate uint rows before reducing any count. In particular the
    address range must never be fed to list normalization. -/
theorem narrow {a : σ}
    (bound : ∀ r ∈ layout, r.kind ≠ .uint → ∀ k, k < r.count.getD 1 →
      r.kind.accepts (r.get a k) = true) :
    Narrow layout a := fun r mem ne k hk => bound r mem ne k (List.mem_range.mp hk)

/-- A guard already implied by the source invariant can be erased for
    constructor replay and preservation. This avoids traversing any address list. -/
theorem safe_eq {condition : σ → Prop} (width : ∀ a, condition a → Narrow layout a) :
    (fun a => Narrow layout a ∧ condition a) = condition :=
  funext fun a => propext ⟨And.right, fun h => ⟨width a h, h⟩⟩

macro "verify_address_narrow " rows:ident ", " inv:ident : tactic =>
  `(tactic| (
    intro state safe
    apply narrow
    simp only [$rows:ident, List.forall_mem_cons, List.not_mem_nil, false_implies,
      scalar, array, Option.getD, Atom.accepts, decide_eq_true_eq, not_true, ne_eq,
      and_true, true_and, implies_true]
    all_goals try simp only [$inv:ident] at safe
    repeat' apply And.intro
    all_goals intros
    all_goals first | assumption | exact True.intro | omega))

end FormalEVM.IR.Auto.Batch.AddressReads
