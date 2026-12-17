import FormalEVM.IR.Auto.Batch.GetterValues
import FormalEVM.World.LocalReceipt
import FormalEVM.DSL.Semantics

/-! Adapter from a local single-word realization to a reached child frame.
The answer is the DSL transition before gas accounting. The physical result
is a separate witness so an exceptional frame cannot commit this transition. -/
namespace FormalEVM.IR.Auto.Batch.Leaf
open EVM DSL.Fixed Surface FrameProof World.Execution

variable {images : Remote.Images} {caller : World.Address} {req : Request}
  {j : State} {f : World.Frame} {h : Header}

private def fixedField : DSL.Ty → Option Field
  | .uint => some (.scalar .uint)
  | .bool => some (.scalar .bool)
  | .address => some (.scalar .address)
  | _ => none

def header? (sig : DSL.Signature) : Option Header := do
  let fields ← sig.inputs.mapM fixedField
  let result ← fixedField sig.output
  return ⟨sig.name, fields, [result], sig.mutability != .nonpayable⟩

/-- Publish exactly the declared ABI. In particular unsupported types cannot
be silently widened to a 256-bit word. -/
def header (sig : DSL.Signature) (ok : (header? sig).isSome := by decide +kernel) :=
  (header? sig).get ok

/-- Full ABI input, including canonicality of each supplied word. -/
theorem decode (child : Remote.Child images caller req j f)
    (abi : req.method = h) (valid : req.method.accepts req.args = true) :
    let i := World.Pure.input f
    i.value = 0 ∧ 4 + 32*h.layout.length ≤ i.data.length ∧
      Region.sig i = methodID h.canonical ∧ params h i = req.args ∧ h.accepts (params h i) = true := by
  have args := Local.childParams child valid
  rw [abi] at args valid
  have size := congrArg List.length args
  rw [params,List.length_map,List.length_range] at size
  refine ⟨child.zero,?_,?_,args,by rw [args]; exact valid⟩
  · simp only [World.Pure.input,child.abi,Remote.calldata,List.length_append,write_length,
      payload_size,size,Nat.le_refl]
  · simp only [Region.sig,World.Pure.input,child.abi,Remote.calldata,Proof.Inline.read_prefix,
      read_write,abi]
    exact Nat.mod_eq_of_lt (methodID_lt _)

abbrev Result := DSL.Outcome × DSL.State
abbrev Relation := DSL.State → Storage.State → Prop
abbrev Events := List DSL.Effect → List Storage.Log → Prop

/-- Exact thresholds for normal termination and semantic refusal.
The stipend guard may require more gas than is consumed. -/
inductive Receipt (repr : Relation) (logs : Events) (output : Nat → Bytes)
    (cap : Nat) (j : State) (f : World.Frame) (s : DSL.State) : Result → Prop
  | success {t x trace final}
      (fits : x < modulus) (post : repr t final) (emitted : logs trace final.logs)
      (bill : LocalReceipt j f cap false (output x) final) :
      Receipt repr logs output cap j f s (⟨.success x,trace⟩,t)
  | failure (bill : LocalReceipt j f cap true [] (project j f.owner)) :
      Receipt repr logs output cap j f s (⟨.failure .empty,[]⟩,s)
  | staticViolation (ro : f.readOnly = true) (bill : World.Execution.run j f = some ⟨j,.exception,0,[]⟩) :
      Receipt repr logs output cap j f s (⟨.failure .staticViolation,[]⟩,s)

/-- Lift all constructors of a local realization with validity and representation
witnesses. No branch information about the particular method is needed. -/
macro "lift_realized " real:ident " using " native:ident "," installed:ident : tactic =>
  `(tactic| (
    cases $real:ident with
    | success fits valid post emitted path =>
      exact Receipt.success fits ⟨valid,post⟩ emitted (localReceipt $native $installed path)
    | failure path => exact Receipt.failure (localReceipt $native $installed path)
    | staticViolation ro path =>
      exact Receipt.staticViolation ro (localException $native $installed (path _))))

/-- Consequences common to every method of a leaf contract, including calls
with insufficient gas, reached through CALL or STATICCALL. -/
structure Summary (repr : Relation) (logs : Events) (output : Nat → Bytes)
    (cap : Nat) (j : State) (f : World.Frame) (s : DSL.State) (answer : Result) (o : Outcome) : Prop where
  exactBill : Receipt repr logs output cap j f s answer
  metered : o.gasLeft ≤ f.gas
  leaf : o.observed = []
  isolated : o.pending = patch j f.owner (project o.pending f.owner)
  rollback : o.exit.success = false → o.pending = j
  post : repr (if o.exit.success then answer.2 else s) (project o.pending f.owner)
  success : o.exit.success = true → ∃ x, answer.1.result = .success x ∧
    x < modulus ∧ o.exit = .returned (output x) ∧ logs answer.1.trace (project o.pending f.owner).logs
  enough : cap ≤ f.gas → o.exit = match answer.1.result with
    | .success x => .returned (output x)
    | .failure .staticViolation => .exception
    | .failure _ => .reverted []

variable {repr : Relation} {logs : Events} {output : Nat → Bytes}
    {cap : Nat} {s : DSL.State} {answer : Result}

theorem Receipt.exec (h : Receipt repr logs output cap j f s answer)
    (pre : repr s (project j f.owner)) :
    ∃ o, World.Execution.run j f = some o ∧ Summary repr logs output cap j f s answer o := by
  cases h with
  | staticViolation ro exec =>
    exact ⟨_, exec, .staticViolation ro exec, Nat.zero_le _, rfl, (patch_project ..).symm,
      fun _ => rfl, pre, by intro bad; contradiction, fun _ => rfl⟩
  | failure bill =>
    have exactBill := Receipt.failure (repr := repr) (logs := logs) (output := output)
      (s := s) bill
    obtain ⟨cost,need,_,bound,exec⟩ := bill
    rw [patch_project] at exec
    split at exec
    · exact ⟨_,exec,exactBill,Nat.zero_le _,rfl,(patch_project ..).symm,fun _ => rfl,
        pre,by intro bad; contradiction,fun fuel => by omega⟩
    · exact ⟨_,exec,exactBill,Nat.sub_le ..,rfl,(patch_project ..).symm,fun _ => rfl,
        pre,by intro bad; contradiction,fun _ => rfl⟩
  | success fits post emitted bill =>
    have exactBill := Receipt.success (s := s) fits post emitted bill
    obtain ⟨cost,need,_,bound,exec⟩ := bill
    split at exec
    · exact ⟨_,exec,exactBill,Nat.zero_le _,rfl,(patch_project ..).symm,fun _ => rfl,
        pre,by intro bad; contradiction,fun fuel => by omega⟩
    · refine ⟨_,exec,exactBill,Nat.sub_le ..,rfl,by rw [project_patch],by intro bad; contradiction,
        ?_,fun _ => ⟨_,rfl,fits,rfl,?_⟩,fun _ => rfl⟩
      · rw [project_patch]; exact post
      · rw [project_patch]; exact emitted

/-- All local proof obligations for a single canonical selector. -/
structure Profile (Scope : Type) where
  code : Bytes
  spec : DSL.Contract
  repr : Scope → Relation
  events : Storage.Env → Storage.State → Events
  output : Nat → Bytes
  cap : Nat

variable {Scope : Type}

def Profile.response (p : Profile Scope) (h : Header) (j : State) (f : World.Frame) : Prop :=
    World.Calls.precompile f.codeAt = false →
    j.ledger.code f.codeAt = p.code →
    let i := World.Pure.input f
    i.value = 0 → 4 + 32*h.layout.length ≤ i.data.length → Region.sig i = methodID h.canonical →
    h.accepts (params h i) = true →
    ∀ (scope : Scope) (s : DSL.State), p.repr scope s (project j f.owner) →
    ∃ ans : Result,
      p.spec.admits h.name {sender := f.sender.val, args := params h i, read := s, static := f.readOnly}
        [] ans.1 ans.2 ∧
      Receipt (p.repr scope) (p.events (context j f) (project j f.owner)) p.output p.cap j f s ans

def Profile.Method (p : Profile Scope) (h : Header) : Prop :=
  ∀ j f, p.response h j f

/-- Each advertised header supports every reached child, for arbitrary gas.
The representation is required at the point of the call. -/
def Profile.Effects (p : Profile Scope) (methods : List Header) : Prop :=
  ∀ ⦃images caller req j f⦄, req.method ∈ methods → Remote.Child images caller req j f →
    World.Calls.precompile f.codeAt = false → images f.codeAt = p.code →
    req.method.accepts req.args = true →
    ∀ (scope : Scope) (s : DSL.State), p.repr scope s (project j f.owner) →
    ∃ (o : Outcome) (ans : Result), World.Execution.run j f = some o ∧
      p.spec.admits req.method.name {sender := caller.val, args := req.args, read := s, static := f.readOnly}
        [] ans.1 ans.2 ∧
      Summary (p.repr scope) (p.events (context j f) (project j f.owner)) p.output p.cap j f s ans o

theorem Profile.effects {p : Profile Scope} {methods : List Header}
    (implemented : ∀ h ∈ methods, p.Method h) : p.Effects methods := by
  intro images caller req j f mem child native installed valid scope s pre
  obtain ⟨zero,size,sig,args,clean⟩ := decode child rfl valid
  obtain ⟨ans,admit,receipt⟩ := implemented _ mem j f native (by rw [child.imagesEq,installed])
    zero size sig clean scope s pre
  obtain ⟨o,ran,summary⟩ := receipt.exec pre
  rw [args,child.sender] at admit
  exact ⟨o,ans,ran,admit,summary⟩

/-- Invert a successful observation without guessing the post-state, amount
or gas cost. The sender is the caller of this exact child, not the origin. -/
theorem Profile.Effects.success {p : Profile Scope} {methods : List Header}
    {scope : Scope} {o : Outcome} (effects : p.Effects methods) (used : req.method ∈ methods)
    (child : Remote.Child images caller req j f) (native : World.Calls.precompile f.codeAt = false)
    (loaded : images f.codeAt = p.code) (valid : req.method.accepts req.args = true)
    (pre : p.repr scope s (project j f.owner)) (ran : World.Execution.run j f = some o)
    (ok : o.exit.success = true) :
    ∃ x trace t, p.spec.admits req.method.name
      {sender := caller.val, args := req.args, read := s, static := f.readOnly} [] ⟨.success x,trace⟩ t ∧
      x < modulus ∧ o.exit = .returned (p.output x) ∧ p.repr scope t (project o.pending f.owner) ∧
      p.events (context j f) (project j f.owner) trace (project o.pending f.owner).logs := by
  obtain ⟨_,ans,exec,admit,h⟩ := effects used child native loaded valid scope s pre
  cases Option.some.inj (exec.symm.trans ran)
  obtain ⟨x,value,bound,exit,emitted⟩ := h.success ok
  refine ⟨x,ans.1.trace,ans.2,?_,bound,exit,?_,emitted⟩
  · rw [←value]; exact admit
  · simpa only [ok,↓reduceIte] using h.post

end FormalEVM.IR.Auto.Batch.Leaf
