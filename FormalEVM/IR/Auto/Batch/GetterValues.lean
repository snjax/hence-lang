import FormalEVM.IR.Auto.Batch.GetterPeer

/-! Value refinement of a getter peer. The client requests select an actual
endpoint of the published DSL. The peer's storage must represent the supplied
state at the time of this call. Totality on arbitrary storage is separate. -/
namespace FormalEVM.IR.Auto.Batch.Local
open EVM DSL.Fixed Surface FrameProof World.Execution

variable {σ : Type} {rt : Bytes} {router : Bucket.Plan} {reads : List Nat}
    {methods : List Header} {layout : List (FieldRead σ)} {ds : List (Endpoint σ)}
    {d : Endpoint σ} {a : σ} {images : Remote.Images} {caller : World.Address}
    {req : Request} {j : State} {f : World.Frame} {o : Outcome}

/-- Keep the all-budget tariff and the exact locked and malformed outcomes.
No router or auxiliary invariant occurs in the public certificate. -/
def GetterOutcome (d : Endpoint σ) (a : σ) (j : State) (f : World.Frame) : Prop :=
  (Gate.locked j f.owner → World.Execution.run j f = some (Gate.refusal j f.gas)) ∧
  (¬ Gate.locked j f.owner →
    if Region.allowed d.header.size (World.Pure.input f) then
      ∃ cap rev data t, Surface.Agrees d a (message j f) (World.Pure.input f) (project j f.owner)
        rev data t ∧ Gate.Tariff j f cap rev data t
    else ∃ fee : Nat, World.Execution.run j f = if f.gas < fee then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas - fee,[]⟩)

/-- The same selected endpoint serves all calls with this ABI header. -/
def GetterValues (methods : List Header) (rt : Bytes) (layout : List (FieldRead σ))
    (ds : List (Endpoint σ)) : Prop :=
  ∀ h ∈ methods, ∃ d ∈ ds, d.header = h ∧
    ∀ ⦃images caller req j f⦄, Remote.Child images caller req j f →
      World.Calls.precompile f.codeAt = false → images f.codeAt = rt → req.method = h →
      ∀ a, Surface.Represents layout a (project j f.owner) → GetterOutcome d a j f

theorem getterValuesOf {picked : List (Endpoint σ)}
    (queries : Surface.Views rt router layout picked)
    (subset : picked ⊆ ds) (uses : methods ⊆ picked.map Endpoint.header) :
    GetterValues methods rt layout ds := by
  intro h used
  obtain ⟨d,mem,eq⟩ := List.mem_map.mp (uses used)
  refine ⟨d,subset mem,eq,?_⟩
  intro images caller req j f child native loaded header a rep
  have hit : Region.sig (World.Pure.input f) = FixedEntry.tag d.header := by
    rw [eq,←header]
    simp only [FixedEntry.tag,Region.sig,World.Pure.input,child.abi,Remote.calldata,
      Proof.Inline.read_prefix,read_write]
    exact Nat.mod_eq_of_lt (methodID_lt _)
  have proof := queries d mem j f a (by rw [child.imagesEq,loaded]) native hit rep
  refine ⟨proof.1,fun free => ?_⟩
  have ready := proof.2 free
  split at ready
  next success => rw [ite_eq_left success]; exact ready
  next bad => rw [ite_eq_right bad]; exact ⟨FixedEntry.fee router f d.header + 5,ready⟩

theorem getterValues (queries : Surface.Views rt router layout (pick ds reads))
    (uses : methods ⊆ (pick ds reads).map Endpoint.header) :
    GetterValues methods rt layout ds :=
  getterValuesOf queries (pick_subset ds) uses

theorem getterValuesAll (queries : Surface.Views rt router layout ds)
    (uses : methods ⊆ ds.map Endpoint.header) : GetterValues methods rt layout ds :=
  getterValuesOf queries (fun _ h => h) uses

theorem GetterOutcome.success (h : GetterOutcome d a j f)
    (ran : World.Execution.run j f = some o) (ok : o.exit.success = true) :
    ∃ x k, o.exit = .returned (write 32 x) ∧ o.pending = patch j f.owner ((project j f.owner).touch k) ∧
      o.observed = [] ∧ d.admit a (message j f) (params d.header (World.Pure.input f)) =
        .done {state := a, values := [x]} := by
  by_cases busy : Gate.locked j f.owner
  · have eq := Option.some.inj (ran.symm.trans (h.1 busy))
    rw [eq,Gate.refusal] at ok
    split at ok <;> contradiction
  have bill := h.2 busy
  split at bill
  · obtain ⟨_,rev,data,t,agrees,tariff⟩ := bill
    obtain ⟨_,_,_,_,out⟩ := tariff.current
    have eq := Option.some.inj (ran.symm.trans out)
    split at eq
    · rw [eq] at ok; contradiction
    rw [eq] at ok ⊢
    rcases agrees with ⟨rfl,rfl,rfl,_⟩ | ⟨x,k,rfl,rfl,rfl,issued⟩
    · contradiction
    · exact ⟨x,k,rfl,rfl,rfl,issued⟩
  · obtain ⟨fee,result⟩ := bill
    rw [ran] at result
    split at result <;> rw [Option.some.inj result] at ok <;> contradiction

private theorem tailWords (getWord : Bytes → Nat) (x : Nat) (xs : List Nat) (n : Nat) :
    (List.range n).map ((fun i => getWord ((write 32 x ++ FrameProof.payload xs).drop (32*i))) ∘ Nat.succ) =
      (List.range n).map (fun i => getWord ((FrameProof.payload xs).drop (32*i))) := by
  apply List.map_congr_left
  intro i _
  dsimp only [Function.comp_apply]
  rw [Nat.mul_succ,Nat.add_comm _ 32,←List.drop_drop]
  rw [show (write 32 x ++ FrameProof.payload xs).drop 32 = FrameProof.payload xs by
    simpa only [write_length] using List.drop_left (l₁ := write 32 x) (l₂ := FrameProof.payload xs)]

private theorem arguments {ks : List Atom} {args : List Nat} (valid : DSL.Fixed.accepts ks args = true) :
    ((List.range ks.length).map fun i => read 32 ((FrameProof.payload args).drop (32*i))) = args := by
  induction ks generalizing args with
  | nil => cases args <;> first | rfl | contradiction
  | cons k ks ih =>
    cases args with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨legal,rest⟩ := Bool.and_eq_true_iff.mp valid
      have fit : x < 256^32 := by
        cases k <;> simp [Atom.accepts] at legal <;> omega
      have bytes : FrameProof.payload (x::xs) = write 32 x ++ FrameProof.payload xs := rfl
      simp only [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,
        bytes,Nat.mul_zero,List.drop_zero,Proof.Inline.read_prefix,read_write,Nat.mod_eq_of_lt fit]
      exact congrArg (List.cons x) ((tailWords (read 32) x xs ks.length).trans (ih rest))

/-- Parameter identity requires canonical input words, independently of the
existence of the child outcome for malformed calls. -/
theorem childParams (child : Remote.Child images caller req j f)
    (valid : req.method.accepts req.args = true) :
    params req.method (World.Pure.input f) = req.args := by
  have first : f.data.drop 4 = FrameProof.payload req.args := by
    rw [child.abi, Remote.calldata]
    simpa only [write_length] using List.drop_left
      (l₁ := write 4 (methodID req.method.canonical)) (l₂ := FrameProof.payload req.args)
  simp only [params,World.Pure.input,←List.drop_drop,first]
  exact arguments (ks := req.method.layout) valid

theorem GetterValues.success (proof : GetterValues methods rt layout ds)
    (used : req.method ∈ methods) (child : Remote.Child images caller req j f)
    (native : World.Calls.precompile f.codeAt = false) (loaded : images f.codeAt = rt)
    (rep : Surface.Represents layout a (project j f.owner)) (valid : req.method.accepts req.args = true)
    (ran : World.Execution.run j f = some o) (ok : o.exit.success = true) :
    ∃ d ∈ ds, d.header = req.method ∧ ∃ x k, o.exit = .returned (write 32 x) ∧
      o.pending = patch j f.owner ((project j f.owner).touch k) ∧ o.observed = [] ∧
      d.admit a (message j f) req.args = .done {state := a, values := [x]} := by
  obtain ⟨d,mem,header,all⟩ := proof _ used
  obtain ⟨x,k,result,touch,empty,dsl⟩ := (all child native loaded rfl a rep).success ran ok
  rw [header, childParams child valid] at dsl
  exact ⟨d,mem,header,x,k,result,touch,empty,dsl⟩

end FormalEVM.IR.Auto.Batch.Local
