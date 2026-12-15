import FormalEVM.IR.Auto.Batch.TokenValues
import FormalEVM.IR.Auto.Batch.RoleEffects

/-! Interpret successful one-word replies from heterogeneous providers.
All roles use the same replay of the client and the same entry ledger.
No assertion about a peer reply is a premise of this certificate. -/
namespace FormalEVM.IR.Auto.Batch.Local
open EVM World.Execution DSL.Fixed FrameProof

def getterLaw {σ : Type} (body : Bytes) (layout : List (Surface.FieldRead σ))
    (table : List (Endpoint σ)) : Remote.EffectLaw :=
  fun _ req j f _ => j.ledger.code f.codeAt = body ∧
    ∃ d ∈ table, d.header = req.method ∧
      ∀ a, Surface.Represents layout a (project j f.owner) → GetterOutcome d a j f

theorem GetterValues.service {σ : Type} {hs : List Header} {rt : Bytes}
    {layout : List (Surface.FieldRead σ)} {table : List (Endpoint σ)}
    (v : GetterValues hs rt layout table) : Remote.Service (getterLaw rt layout table) hs rt := by
  intro images caller req j f o used child native installed _ _
  obtain ⟨d,mem,tag,proof⟩ := v _ used
  exact ⟨child.imagesEq ▸ installed,d,mem,tag,proof child native installed rfl⟩

end FormalEVM.IR.Auto.Batch.Local

namespace FormalEVM.IR.Auto.Batch.Timed
open EVM World.Execution DSL.Fixed Coverage FrameProof

variable {σ τ : Type} {rt : Bytes} {router : Bucket.Plan} {ds : List (Endpoint σ)}
    {groups : List (Group σ)} {encode : σ → List Nat} {ready : σ → Storage.State → Prop}
    {targets : σ → List Nat} {hs methods : List Header} {ns : List Nat}
    {j : State} {f : World.Frame} {tr : Transcript} {obs final : List Observation}
    {req : Request} {n addr : Nat}

namespace Calls

/-- A returned word always has a corresponding successful child, even
when a caller catches other reverts or retries after a depth refusal. -/
theorem Reads.returned (path : RawReads j f hs ns final obs tr)
    (got : (req,.returned [n]) ∈ tr) :
    ∃ entry frame a, req.method.view = true ∧ req.method.accepts req.args = true ∧
      Remote.Child j.ledger.code f.owner req entry frame ∧
      (frame.codeAt ≠ f.owner →
        entry.ledger.state.current frame.codeAt = j.ledger.state.current frame.codeAt) ∧
      World.Execution.run entry frame = some a ∧ a.exit.success = true ∧
      Remote.decode a.exit = .returned [n] := by
  induction path with
  | done => contradiction
  | deep _ _ _ ih => exact ih (by simpa using got)
  | @answered _ q _ entry frame a allowed valid child current ran _ _ ih =>
    rcases List.mem_cons.mp got with same | rest
    · obtain ⟨rfl,resp⟩ := Prod.mk.inj same
      refine ⟨entry,frame,a,allowed.2,valid,child,current,ran,?_,resp.symm⟩
      cases h : a.exit.success
      · simp [Remote.decode,h] at resp
      · rfl
    · exact ih rest

def Installed (j : State) (owner target : World.Address) (code : Bytes) :=
  target ≠ owner ∧ World.Calls.precompile target = false ∧ j.ledger.code target = code

/-- Assumptions concern the selected peer's state on entry to the client,
not the storage or answers at an intermediate execution point. -/
def TokenAnswers (addr : Nat) (methods : List Header) (j : State)
    (f : World.Frame) (tr : Transcript) : Prop :=
  ∀ ⦃req n⦄, (req,.returned [n]) ∈ tr → req.target = addr → req.method ∈ methods →
    ∃ target : World.Address, target.val = addr ∧
      ∀ s, Installed j f.owner target Token.code → DSL.Examples.Token.Reachable s →
        Token.Represents (fun k => k ∈ readCells req) (project j target) s →
        readValue req s = some n

theorem Reads.tokenAnswers (path : RawReads j f hs ns final obs tr)
    (proof : TokenPeer.Effects methods Token.code) (addr : Nat) :
    TokenAnswers addr methods j f tr := by
  intro req n got target used
  obtain ⟨entry,frame,a,isView,valid,child,current,ran,_,answer⟩ := path.returned got
  refine ⟨frame.codeAt,child.target.symm.trans target,?_⟩
  intro s loaded reachable rep
  have before : Token.Represents (fun k => k ∈ readCells req) (project entry frame.owner) s := by
    intro k member
    change entry.ledger.state.current frame.owner k.slot = _
    rw [←child.direct,current loaded.1]
    exact rep k member
  obtain ⟨v,value,_,_,_,_,reply⟩ :=
    readOutcome proof used isView valid child ran loaded.2.1 loaded.2.2 reachable before (fun _ h => h)
  rw [reply] at answer
  split at answer
  · contradiction
  simp at answer
  exact answer ▸ value

private theorem queryBound {name : String} {inputs : List Field} {out : Atom}
    {body : τ → DSL.Fixed.Context → Args inputs (DSL.Fixed.Flow Nat)}
    {s : τ} {c : DSL.Fixed.Context} {xs : List Nat} {x : Nat}
    (h : (query name inputs out body).admit s c xs = .done {state := s, values := [x]}) :
    x < 256^32 := by
  unfold Endpoint.admit at h
  split at h
  · simp only [query,Bind.bind, Pure.pure] at h
    cases e : applyArgs inputs (body s c) xs with
    | done y =>
      rw [e] at h
      by_cases good : out.accepts y = true
      · simp [Flow.bind,require,good] at h
        subst x
        cases out <;> simp [Atom.accepts] at good <;> omega
      · simp [Flow.bind,require,good] at h
    | _ => rw [e] at h; contradiction
  · contradiction

def GetterTable (layout : List (Surface.FieldRead τ)) (table : List (Endpoint τ)) :=
  layout.map Surface.FieldRead.endpoint = table.filter (fun d => d.header.view)

private theorem fieldBound {layout : List (Surface.FieldRead τ)} {table : List (Endpoint τ)}
    {d : Endpoint τ} {s : τ} {c : DSL.Fixed.Context} {xs : List Nat} {x : Nat}
    (fields : GetterTable layout table) (mem : d ∈ table) (isView : d.header.view = true)
    (admitted : d.admit s c xs = .done {state := s, values := [x]}) : x < 256^32 := by
  have inLayout : d ∈ layout.map Surface.FieldRead.endpoint := by
    rw [show layout.map Surface.FieldRead.endpoint = _ from fields]
    exact List.mem_filter.mpr ⟨mem,isView⟩
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp inLayout
  unfold Surface.FieldRead.endpoint at admitted
  split at admitted <;> exact queryBound admitted

def GetterAnswers (addr : Nat) (methods : List Header) (code : Bytes)
    (layout : List (Surface.FieldRead τ)) (table : List (Endpoint τ))
    (j : State) (f : World.Frame) (tr : Transcript) : Prop :=
  ∀ ⦃req n⦄, (req,.returned [n]) ∈ tr → req.target = addr → req.method ∈ methods →
    ∃ target : World.Address, target.val = addr ∧
      ∀ s, Installed j f.owner target code → Surface.Represents layout s (project j target) →
        ∃ d ∈ table, d.header = req.method ∧ ∃ timestamp,
          d.admit s ⟨f.owner.val,addr,timestamp⟩ req.args =
            .done {state := s, values := [n]}

theorem Reads.getterAnswers {layout : List (Surface.FieldRead τ)} {table : List (Endpoint τ)}
    (path : RawReads j f hs ns final obs tr)
    (proof : Local.GetterValues methods rt layout table)
    (fields : GetterTable layout table) (addr : Nat) :
    GetterAnswers addr methods rt layout table j f tr := by
  intro req n got target used
  obtain ⟨entry,frame,a,isView,valid,child,current,ran,ok,answer⟩ := path.returned got
  have eq := child.target.symm.trans target
  refine ⟨frame.codeAt,eq,?_⟩
  intro s loaded rep
  have before : Surface.Represents layout s (project entry frame.owner) := by
    intro r mem k bound
    change entry.ledger.state.current frame.owner _ = _ ∧ _
    rw [←child.direct,current loaded.1]
    exact rep r mem k bound
  obtain ⟨d,mem,tag,x,k,exit,_,_,admit⟩ :=
    proof.success used child loaded.2.1 loaded.2.2 before valid ran ok
  have fit := fieldBound fields mem (by rw [tag,isView]) admit
  simp [exit,Remote.decode,World.Exit.success,World.Calls.data,write_length,
    read_write,Nat.mod_eq_of_lt fit] at answer
  refine ⟨d,mem,tag,entry.ledger.state.timestamp.val,?_⟩
  simpa only [Surface.message,child.sender,←child.direct,eq,answer] using admit

end Calls

/-- The generator supplies one conjunct per role. It must derive every
conjunct from the same concrete child trace, without choosing replies. -/
def BoundAnswers (rt : Bytes) (router : Bucket.Plan) (ds : List (Endpoint σ))
    (groups : List (Group σ)) (encode : σ → List Nat) (ready : σ → Storage.State → Prop)
    (hs : List Header) (targets : σ → List Nat)
    (answers : σ → State → World.Frame → Transcript → Prop) : Prop :=
  ∀ d ∈ ds, NoSends d →
    ∀ ⦃j : State⦄ ⦃a⦄ ⦃f : World.Frame⦄ ⦃o b⦄, j.ledger.code f.codeAt = rt →
    f.codeAt = f.owner → ready a (project j f.owner) →
    StrictStep router ds groups encode j a f o b → Hit f d → o.exit.success = true →
    ∃ tr r, (Remote.program d a j f).replay tr = some (.success r) ∧
      o.exit = .returned (payload r.values) ∧
      Applied encode (project j f.owner) r.state (project o.pending f.owner) ∧
      ((∀ x y, encode x = encode y → x = y) → b = r.state) ∧
      Calls.RawReads j f hs (targets a) o.observed [] tr ∧ answers a j f tr

theorem BoundReads.answers {law : σ → State → World.Frame → Transcript → Prop}
    (read : BoundReads rt router ds groups encode ready hs targets)
    (proof : ∀ a j f final tr, Calls.RawReads j f hs (targets a) final [] tr → law a j f tr) :
    BoundAnswers rt router ds groups encode ready hs targets law := by
  intro d mem silent j a f o b image direct start step hit success
  obtain ⟨tr,r,replay,ex,post,same,path⟩ := read d mem silent image direct start step hit success
  exact ⟨tr,r,replay,ex,post,same,path,proof a j f _ _ path⟩

end FormalEVM.IR.Auto.Batch.Timed
