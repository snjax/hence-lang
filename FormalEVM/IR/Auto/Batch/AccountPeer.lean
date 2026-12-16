import FormalEVM.IR.Auto.Batch.AccountLayout
import FormalEVM.IR.Auto.Batch.GetterValues

/-! Use a verified Accounts runtime for external Fixed requests. Reuse the provider's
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

private theorem childHit {images : Remote.Images} {caller : World.Address} {req : Request}
    (child : Remote.Child images caller req j f) (header : req.method = d.header) :
    Region.sig (World.Pure.input f) = FixedEntry.tag d.header := by
    rw [←header]
    simp only [FixedEntry.tag,Region.sig,World.Pure.input,child.abi,Remote.calldata,
      Proof.Inline.read_prefix,read_write]
    exact Nat.mod_eq_of_lt (methodID_lt _)

theorem values (cert : Methods cols rt ds (Funded cols))
    (uses : methods ⊆ (ds.filter (·.header.view)).map Endpoint.header) : Values methods rt cols ds := by
  obtain ⟨p,_,_,paths⟩ := cert.uniform
  intro h used
  obtain ⟨d,mem,rfl⟩ := List.mem_map.mp (uses used)
  obtain ⟨mem,isView⟩ := List.mem_filter.mp mem
  refine ⟨d,mem,rfl,?_⟩
  intro images caller req j f child native loaded header a ready
  have img : j.ledger.code f.codeAt = rt := by rw [child.imagesEq,loaded]
  have hit := childHit child header
  have path := paths d mem
  rw [ite_eq_left isView] at path
  rcases path with plain | ⟨eq,pair⟩
  · exact outcome plain (fun _ _ _ h => h) img native hit ready.1
  · have two : d.header.inputs.length = 2 := by rw [←eq]; rfl
    have ok := ready.2 two
    exact outcome pair (fun _ _ _ h => h.2 (fun _ => ok.1) ok.2) img native hit ready.1

/-! Mutating requests use the same checked endpoint table as local invocations.
The client is msg.sender. Only delegated writes need an incoming allowance
cell, at the first ABI argument paired with this client. -/
variable {caller : World.Address} {req : Request}

/-- A canonical delegated call uses the owner supplied on the wire. -/
theorem ownerOf (via : spends d.header)
    (args : params d.header (World.Pure.input f) = req.args) :
    WP.words (World.Pure.input f) 4 = req.args.headD 0 := by
  have first (w : Nat → Nat) (h : Header) (len : h.layout = [.address,.address,.uint]) :
      w 4 = (FrameProof.arguments h w).headD 0 := by
    rw [FrameProof.arguments,len]; rfl
  rw [←args]
  exact first (WP.words (World.Pure.input f)) d.header via

def AtCall (cols : Columns σ) (caller : World.Address) (req : Request)
    (a : σ) (s : Storage.State) :=
  Funded cols a s ∧ (spends req.method → PairAt cols a s (req.args.headD 0) caller.val)

/-- At every gas budget, the child either fails without committing its
journal or returns exactly true, with the logs and state of the DSL action.
The success state is ready for further operations on the same pair. -/
def ActionOutcome (cols : Columns σ) (caller : World.Address) (req : Request)
    (d : Endpoint σ) (a : σ) (j : State) (f : World.Frame) : Prop :=
  (Gate.locked j f.owner → World.Execution.run j f = some (Gate.refusal j f.gas)) ∧
  (¬Gate.locked j f.owner →
    if f.readOnly then World.Execution.run j f = some ⟨j,.exception,0,[]⟩
    else FrameProof.Receipt j f (fun rev t =>
      let ctx : Context := ⟨caller.val,f.owner.val,j.ledger.state.timestamp.val⟩
      let out := d.admit a ctx req.args
      let s := project j f.owner
      if rev then t = s ∧ out = .fail
      else ∃ r, out = .done r ∧ AtCall cols caller req r.state t ∧
        applied cols d.header caller.val f.owner.val (recipient d.header req.args)
          (route d.header (WP.words (World.Pure.input f))) a s t (.done r)) true)

def Effects (methods : List Header) (rt : Bytes) (cols : Columns σ) (ds : List (Endpoint σ)) : Prop :=
  ∀ h ∈ methods, ∃ d ∈ ds, d.header = h ∧ d.header.view = false ∧
    WidthGuard.acknowledges d.header = true ∧
    ∀ ⦃images caller req j f⦄, Remote.Child images caller req j f →
      World.Calls.precompile f.codeAt = false → images f.codeAt = rt → req.method = h →
      req.method.accepts req.args = true →
      ∀ a, AtCall cols caller req a (project j f.owner) → ActionOutcome cols caller req d a j f

private theorem preservesPair {s t : Storage.State} {dst : Option Nat} {journal : List Storage.Log}
    {b : σ} {w : Nat → Nat} {h : Header} {owner : Nat}
    (move : Mutation cols owner dst (route h w) a b s t journal) (via : spends h) :
    PairAt cols b t (w 4) owner := by
  rw [route,ite_eq_left via] at move
  obtain ⟨_,src,dest,fits,_,_,_,_,slots,_⟩ := move
  refine ⟨?_,fits⟩
  rw [slots]
  simp only [assign,ite_eq_right (LP.distinct src (w 4) owner).symm,
    ite_eq_right (LP.distinct dest (w 4) owner).symm,ite_true]

theorem effects (cert : Methods cols rt ds (Funded cols)) (safe : Stable (Issued cols) ds)
    (uses : methods ⊆ (ds.filter (fun d => !d.header.view && WidthGuard.acknowledges d.header)).map
      Endpoint.header) : Effects methods rt cols ds := by
  obtain ⟨p,_,_,paths⟩ := cert.uniform
  intro h used
  obtain ⟨d,mem,rfl⟩ := List.mem_map.mp (uses used)
  obtain ⟨mem,flag⟩ := List.mem_filter.mp mem
  obtain ⟨no,ack⟩ := Bool.and_eq_true_iff.mp flag
  have mutable : d.header.view = false := by simpa only [Bool.not_eq_true'] using no
  refine ⟨d,mem,rfl,mutable,ack,?_⟩
  intro images caller req j f child native loaded header valid a ready
  have args := Local.childParams child valid
  rw [header] at args valid
  have size := congrArg List.length args
  rw [params,List.length_map,List.length_range] at size
  have abi : Region.allowed d.header.size (World.Pure.input f) := by
    refine ⟨child.zero,?_⟩
    simp only [Header.size,World.Pure.input,child.abi,Remote.calldata,List.length_append,
      write_length,payload_size,size,Nat.le_refl]
  have accept : WidthGuard.accepted d.header (World.Pure.input f) = true := by
    rw [WidthGuard.accepted,args,valid]
  have path := paths d mem
  rw [ite_eq_right (show ¬d.header.view = true by simp [mutable])] at path
  obtain ⟨_,_,_,link⟩ := path
  have pre : premise cols (Funded cols) d f a (project j f.owner) := by
    refine ⟨ready.1,fun via => ?_⟩
    rw [ownerOf via args,child.sender]
    exact ready.2 (header.symm ▸ via)
  obtain ⟨locked,free⟩ := link j f a (by rw [child.imagesEq,loaded]) native (childHit child header) pre
  refine ⟨locked,fun unlocked => ?_⟩
  specialize free unlocked
  rw [ite_eq_left abi,ite_eq_left accept,ack] at free
  split
  · rw [ite_eq_left ‹_›] at free; exact free
  rw [ite_eq_right ‹_›] at free
  obtain ⟨fee,need,rev,t,le,post,bill⟩ := free
  refine ⟨fee,need,rev,t,le,?_,bill⟩
  have keep := safe d mem a (message j f) req.args ready.1.2
    ⟨f.sender.isLt,f.owner.isLt,j.ledger.state.timestamp.isLt⟩
  dsimp only
  dsimp only [Accounts.after] at post
  rw [args] at post
  dsimp only [message] at post keep
  rw [child.sender] at post keep
  split at post
  · rw [ite_eq_left ‹_›]; exact post
  rw [ite_eq_right ‹_›]
  cases out : d.admit a ⟨caller.val,f.owner.val,j.ledger.state.timestamp.val⟩ req.args with
  | done r =>
    rw [out] at post keep
    refine ⟨r,rfl,⟨⟨post.2.2.ready ready.1.1,keep⟩,fun via => ?_⟩,post⟩
    rw [header] at via
    rw [←ownerOf via args]
    exact preservesPair post.2.2 via
  | _ => rw [out] at post; contradiction

end FormalEVM.IR.Auto.Batch.AccountPeer
