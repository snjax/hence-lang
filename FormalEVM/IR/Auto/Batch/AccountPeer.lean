import FormalEVM.IR.Auto.Batch.AccountLayout
import FormalEVM.IR.Auto.Batch.GetterValues

/-! Use a verified Accounts runtime for Fixed client reads. Reuse the provider's
actual entry proof for each requested header, including lock, gas and rollback.
The two-key read additionally needs agreement at the requested pair only. -/
namespace FormalEVM.IR.Auto.Batch.AccountPeer
open EVM DSL.Fixed Surface FrameProof World.Execution Accounts

variable {σ : Type} {cols : Columns σ} {rt : Bytes} {ds : List (Endpoint σ)}
    {methods : List Header} {d : Endpoint σ} {a : σ} {j : State} {f : World.Frame}

def AtRead (cols : Columns σ) (h : Header) (a : σ) (j : State) (f : World.Frame) :=
  let s := project j f.owner
  let w := WP.words (World.Pure.input f)
  Ready cols a s ∧ (h.inputs.length = 2 → PairAt cols a s (w 4) (w 36))

def Values (methods : List Header) (rt : Bytes) (cols : Columns σ) (ds : List (Endpoint σ)) : Prop :=
  ∀ h ∈ methods, ∃ d ∈ ds, d.header = h ∧
    ∀ ⦃images caller req j f⦄, Remote.Child images caller req j f →
      World.Calls.precompile f.codeAt = false → images f.codeAt = rt → req.method = h →
      ∀ a, AtRead cols h a j f → Local.GetterOutcome d a j f

private theorem outcome {p : Bucket.Plan} {post : Report σ}
    (read : ViewFor post rt p d (Ready cols))
    (agree : ∀ rev data t, post d a (message j f) (World.Pure.input f) (project j f.owner) rev data t →
      Agrees d a (message j f) (World.Pure.input f) (project j f.owner) rev data t)
    (img : j.ledger.code f.codeAt = rt) (native : World.Calls.precompile f.codeAt = false)
    (hit : Region.sig (World.Pure.input f) = FixedEntry.tag d.header)
    (book : Ready cols a (project j f.owner)) : Local.GetterOutcome d a j f := by
  obtain ⟨locked,run⟩ := read j f a img native hit book
  refine ⟨locked, fun free => ?_⟩
  specialize run free
  split at run
  next allowed =>
    rw [ite_eq_left allowed]
    obtain ⟨cap,rev,data,t,ok,bill⟩ := run
    exact ⟨cap,rev,data,t,agree _ _ _ ok,bill⟩
  next bad => rw [ite_eq_right bad]; exact ⟨FixedEntry.fee p f d.header + 5,run⟩

theorem values (cert : Methods cols rt ds (Funded cols))
    (uses : methods ⊆ (ds.filter (·.header.view)).map Endpoint.header) : Values methods rt cols ds := by
  obtain ⟨p,_,_,paths⟩ := cert.uniform
  intro h used
  obtain ⟨d,mem,rfl⟩ := List.mem_map.mp (uses used)
  obtain ⟨mem,isView⟩ := List.mem_filter.mp mem
  refine ⟨d,mem,rfl,?_⟩
  intro images caller req j f child native loaded header a ready
  have img : j.ledger.code f.codeAt = rt := by rw [child.imagesEq,loaded]
  have hit : Region.sig (World.Pure.input f) = FixedEntry.tag d.header := by
    rw [←header]
    simp only [FixedEntry.tag,Region.sig,World.Pure.input,child.abi,Remote.calldata,
      Proof.Inline.read_prefix,read_write]
    exact Nat.mod_eq_of_lt (methodID_lt _)
  have path := paths d mem
  rw [ite_eq_left isView] at path
  rcases path with plain | ⟨eq,pair⟩
  · exact outcome plain (fun _ _ _ h => h) img native hit ready.1
  · have two : d.header.inputs.length = 2 := by rw [←eq]; rfl
    have ok := ready.2 two
    exact outcome pair (fun _ _ _ h => h.2 ok.1 ok.2) img native hit ready.1

end FormalEVM.IR.Auto.Batch.AccountPeer
