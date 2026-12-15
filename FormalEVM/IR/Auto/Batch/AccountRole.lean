import FormalEVM.IR.Auto.Batch.AccountPeer
import FormalEVM.IR.Auto.Batch.RoleValues

/-! One Accounts address can serve both reads and acknowledged writes.
Each role is derived from the client's actual requests, with no assumptions
on the return value or the choice of endpoint. -/
namespace FormalEVM.IR.Auto.Batch.AccountPeer
open EVM DSL.Fixed FrameProof World.Execution Accounts

variable {σ : Type} {cols : Columns σ} {rt : Bytes} {ds : List (Endpoint σ)}
    {hs : List Header}

def law (code : Bytes) (cols : Columns σ) (ds : List (Endpoint σ)) : Remote.EffectLaw :=
  fun caller req j f _ => j.ledger.code f.codeAt = code ∧
    ∃ d ∈ ds, d.header = req.method ∧
      if req.method.view then ∀ a, AtRead cols req.method a j f → Local.GetterOutcome d a j f
      else ∀ a, AtCall cols caller req a (project j f.owner) → ActionOutcome cols caller req d a j f

structure Role (hs : List Header) (rt : Bytes) (cols : Columns σ) (ds : List (Endpoint σ)) : Prop where
  values : Values (hs.filter (·.view)) rt cols ds
  effects : Effects (hs.filter (fun h => !h.view)) rt cols ds

theorem Role.service (proof : Role hs rt cols ds) : Remote.Service (law rt cols ds) hs rt := by
  intro images caller req j f o used child native installed valid _
  refine ⟨child.imagesEq ▸ installed,?_⟩
  by_cases isView : req.method.view = true
  · obtain ⟨d,mem,tag,result⟩ := proof.values _ (List.mem_filter.mpr ⟨used,isView⟩)
    exact ⟨d,mem,tag,by rw [ite_eq_left isView]; exact result child native installed rfl⟩
  · obtain ⟨d,mem,tag,_,_,result⟩ :=
      proof.effects _ (List.mem_filter.mpr ⟨used,by simp [isView]⟩)
    exact ⟨d,mem,tag,by rw [ite_eq_right isView]; exact result child native installed rfl valid⟩

end FormalEVM.IR.Auto.Batch.AccountPeer

namespace FormalEVM.IR.Auto.Batch.Timed.Calls
open EVM DSL.Fixed World.Execution FrameProof Coverage Accounts

variable {σ : Type} {cols : Columns σ} {rt : Bytes} {ds : List (Endpoint σ)}
    {hs methods : List Header} {ns : List Nat} {j : State} {f : World.Frame}
    {tr : Transcript} {obs final : List Observation}

/-- Rebuild the exact getter bodies to obtain the ABI width check from
`query`. The provider's ordinary entry proof relates the actual frame to
`admit`; width turns equality of encoded words into equality of naturals. -/
def accountGetter (cols : Columns σ) (d : Endpoint σ) :=
  if pairView d then pairEndpoint cols d.header.name else endpoint cols (propose d)

def AccountTable (cols : Columns σ) (ds : List (Endpoint σ)) :=
  let reads := ds.filter (·.header.view)
  reads.map (accountGetter cols) = reads

private theorem accountBound {d : Endpoint σ} {s : σ} {c : DSL.Fixed.Context} {xs : List Nat} {x : Nat}
    (table : AccountTable cols ds) (mem : d ∈ ds) (isView : d.header.view = true)
    (h : d.admit s c xs = .done {state := s, values := [x]}) : x < 256^32 := by
  have lookup : d ∈ (ds.filter (·.header.view)).map (accountGetter cols) := by
    rw [show _ = ds.filter (·.header.view) from table]
    exact List.mem_filter.mpr ⟨mem,isView⟩
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp lookup
  unfold accountGetter at h
  split at h
  · exact queryBound h
  unfold Accounts.endpoint at h
  split at h <;> exact queryBound h

def AccountAnswers (addr : Nat) (methods : List Header) (code : Bytes)
    (cols : Columns σ) (ds : List (Endpoint σ)) (j : State) (f : World.Frame) (tr : Transcript) : Prop :=
  ∀ ⦃req n⦄, (req,.returned [n]) ∈ tr → req.target = addr → req.method ∈ methods →
    ∃ target : World.Address, target.val = addr ∧
      ∀ s, Installed j f.owner target code → Accounts.Ready cols s (project j target) →
        (req.method.inputs.length = 2 → PairAt cols s (project j target)
          (read 32 ((Remote.calldata req).drop 4)) (read 32 ((Remote.calldata req).drop 36))) →
        ∃ d ∈ ds, d.header = req.method ∧ ∃ timestamp,
          d.admit s ⟨f.owner.val,addr,timestamp⟩ req.args = .done {state := s, values := [n]}

theorem Reads.accountAnswers (path : RawReads j f hs ns final obs tr)
    (proof : AccountPeer.Role methods rt cols ds) (table : AccountTable cols ds) (addr : Nat) :
    AccountAnswers addr methods rt cols ds j f tr := by
  intro req n got target used
  obtain ⟨entry,frame,o,isView,valid,child,current,ran,ok,answer⟩ := path.returned got
  have eq := child.target.symm.trans target
  refine ⟨frame.codeAt,eq,?_⟩
  intro s loaded rep key
  have before : AccountPeer.AtRead cols req.method s entry frame := by
    have slots : (project entry frame.owner).current = (project j frame.codeAt).current := by
      rw [←child.direct]; exact current loaded.1
    refine ⟨⟨?_,?_,rep.fits,rep.widths⟩,?_⟩
    · rw [slots]; exact rep.shares
    · rw [slots]; exact rep.funds
    · simp only [PairAt,slots,WP.words,World.Pure.input,child.abi]; exact key
  obtain ⟨d,mem,tag,result⟩ := proof.values _ (List.mem_filter.mpr ⟨used,isView⟩)
  obtain ⟨x,k,exit,_,_,admit⟩ := (result child loaded.2.1 loaded.2.2 rfl s before).success ran ok
  rw [tag, Local.childParams child valid] at admit
  have fit := accountBound table mem (by rw [tag,isView]) admit
  simp [exit,Remote.decode,World.Exit.success,World.Calls.data,write_length,
    read_write,Nat.mod_eq_of_lt fit] at answer
  refine ⟨d,mem,tag,entry.ledger.state.timestamp.val,?_⟩
  simpa only [Surface.message,child.sender,←child.direct,eq,answer] using admit

end FormalEVM.IR.Auto.Batch.Timed.Calls
