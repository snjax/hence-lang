import FormalEVM.Proof.Account.Certified
import FormalEVM.World.Series

namespace FormalEVM.Proof.Account
open World World.Execution
set_option maxRecDepth 5000
set_option maxHeartbeats 400000

/-- Storage and code belong to the same account in a direct invocation.
    No restriction on sender, calldata, static mode, value or budget. -/
def Direct (target : Address) (f : Frame) :=
  f.owner = target ∧ f.codeAt = target

structure Linked (target : Address) (rt : Bytes) (slot : String) (j : State)
    (z : DSL.State) : Prop where
  native : Calls.precompile target = false
  installed : j.ledger.code target = rt
  rep : Represents slot (project j target) z

def Isolated (j : State) (f : Frame) (a : Outcome) :=
  ∀ addr k, addr ≠ f.owner ∨ k ≠ f.sender.val →
    a.pending.ledger.state.current addr k = j.ledger.state.current addr k

/-- The operational receipt determines whether the source transition
    commits. No failed frame may advance the state, including at low gas. -/
def Corresponds (bound : Nat) (j : State) (z : DSL.State) (f : Frame) (a : Outcome)
    (t : DSL.State) (o : DSL.Outcome) (next : DSL.State) : Prop :=
  match a.exit with
  | .exception => a.pending = j ∧ t = z ∧ a.gasLeft = 0 ∧
      (f.gas < bound ∨ o.result = .failure .staticViolation)
  | .reverted data => a.pending = j ∧ t = z ∧ data = [] ∧ o.result = .failure .empty
  | .returned data => t = next ∧ ∃ n, o.result = .success n ∧ data = EVM.write 32 n
  | .refused => False

def Reports (c : DSL.Contract) (bound : Nat) (j : State) (z : DSL.State)
    (f : Frame) (a : Outcome) (t : DSL.State) : Prop :=
  a.observed = [] ∧ a.gasLeft ≤ f.gas ∧ Isolated j f a ∧
    ((¬ Surface.Single c (Pure.input f)) ∧ a.pending = j ∧ t = z ∧
       ((a.exit = .exception ∧ a.gasLeft = 0) ∨ a.exit = .reverted []) ∨
     ∃ m o next, Surface.Decodes c m (Pure.input f) ∧
       c.admits m.name
         {args := Surface.args m (Pure.input f), sender := f.sender.val, read := z, static := f.readOnly}
         [] o next ∧ o.trace = [] ∧
       Corresponds bound j z f a t o next)

variable {c : DSL.Contract} {rt : Bytes} {bound : Nat} {slot : String} {target : Address}
    {j : State} {z : DSL.State} {f : Frame}

private theorem unchanged {a : Outcome} (same : a.pending = j) : Isolated j f a := by
  intro addr k _
  rw [same]

theorem Linked.step (h : Linked target rt slot j z) (loc : Direct target f)
    (abi : Surface.Closed c rt) (model : Refines c slot rt bound) :
    ∃ a t, run j f = some a ∧ Reports c bound j z f a t ∧ Linked target rt slot a.pending t := by
  obtain ⟨rfl,atCode⟩ := loc
  have native : Calls.precompile f.codeAt = false := atCode ▸ h.native
  have image : j.ledger.code f.codeAt = rt := by rw [atCode,h.installed]
  by_cases valid : Surface.Single c (Pure.input f)
  · obtain ⟨m,dec,_⟩ := valid
    obtain ⟨o,t,unique,trace,other,halt⟩ :=
      model (Pure.input f) (context j f) f.gas (project j f.owner) z m f.sender.isLt h.rep dec
    have adm := (unique o t).mpr ⟨rfl,rfl⟩
    have localEq : localRun j f = EVM.Storage.run rt (Pure.input f) (context j f)
        f.gas (project j f.owner) := by rw [localRun,image]
    rw [← localEq] at other halt
    cases st : localRun j f with
    | mk result post =>
      rw [st] at other halt
      cases result with
      | unsupported => exact False.elim halt
      | exception =>
        have postEq : post = project j f.owner := halt.1
        subst post
        have base : observe j f.owner (.exception,project j f.owner) =
            some ⟨j,.exception,0,[]⟩ := by rw [observe,patch_project]; rfl
        obtain ⟨exec,gas⟩ := of_storage native st base
        exact ⟨_,z,exec,⟨rfl,gas,unchanged rfl,.inr ⟨m,o,t,dec,adm,trace,rfl,rfl,rfl,halt.2⟩⟩,h⟩
      | done rev data left =>
        cases rev with
        | true =>
          have postEq : post = project j f.owner := halt.1
          subst post
          have base : observe j f.owner (.done true data left,project j f.owner) =
              some ⟨j,.reverted data,left,[]⟩ := by rw [observe,patch_project]; rfl
          obtain ⟨exec,gas⟩ := of_storage native st base
          exact ⟨_,z,exec,⟨rfl,gas,unchanged rfl,.inr ⟨m,o,t,dec,adm,trace,rfl,rfl,halt.2⟩⟩,h⟩
        | false =>
          have base : observe j f.owner (.done false data left,post) =
              some ⟨patch j f.owner post,.returned data,left,[]⟩ := rfl
          obtain ⟨exec,gas⟩ := of_storage native st base
          refine ⟨_,t,exec,⟨rfl,gas,?_,.inr ⟨m,o,t,dec,adm,trace,rfl,halt.2⟩⟩,
            ⟨h.native,h.installed,?_⟩⟩
          · intro addr k away
            change (if addr = f.owner then post.current else j.ledger.state.current addr) k = _
            by_cases eq : addr = f.owner
            · subst addr
              rw [ite_eq_left rfl]
              exact other k (away.resolve_left (by simp))
            · rw [ite_eq_right eq]
          · change Represents slot (project (patch j f.owner post) f.owner) t
            rw [project_patch]
            exact halt.1
  · rcases abi j f native image valid with exec|⟨paid,_,exec⟩
    · exact ⟨_,z,exec,⟨rfl,Nat.zero_le _,unchanged rfl,.inl ⟨valid,rfl,rfl,.inl ⟨rfl,rfl⟩⟩⟩,h⟩
    · exact ⟨_,z,exec,⟨rfl,Nat.sub_le _ _,unchanged rfl,.inl ⟨valid,rfl,rfl,.inr rfl⟩⟩,h⟩

theorem Linked.opening (h : Linked target rt slot j z) (o : Opening) :
    Linked target rt slot (o.enter j) z := ⟨h.native,h.installed,h.rep⟩

theorem Linked.history (h : Linked target rt slot j z)
    (abi : Surface.Closed c rt) (model : Refines c slot rt bound)
    {calls : List Invocation} (ok : ∀ i ∈ calls, Direct target i.frame) :
    ∃ receipts final last, series calls j = some (receipts,final) ∧
      Explains (Linked target rt slot) (Reports c bound) calls j z receipts final last ∧
      Linked target rt slot final last :=
  explainSeries Linked.opening (fun link loc => link.step loc abi model) h ok

end FormalEVM.Proof.Account
