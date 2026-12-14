import FormalEVM.Proof.Account.Refine

namespace FormalEVM.Proof.Account
open EVM World World.Execution
set_option maxHeartbeats 200000
set_option maxRecDepth 5000

variable {slot v u : String} {c : DSL.Contract} {g : Bool} {expr : DSL.Expr}
  {prices : Prices} {rt : EVM.Bytes} {fee : Nat}

theorem single (shape : DSL.Account.Shape c slot v u expr g)
    (diff : methodID (v ++ "(address)") ≠ methodID (u ++ "(uint256)")) (i : Input)
    (ok : i.value = 0 ∧
      ((36 ≤ i.data.length ∧ read 4 i.data = methodID (v ++ "(address)") ∧
        read 32 (i.data.drop 4) < 2^160) ∨
       (36 ≤ i.data.length ∧ read 4 i.data = methodID (u ++ "(uint256)")))) :
    Surface.Single c i := by
  have viewId : (DSL.Account.getter slot v).toSignature.canonical = v ++ "(address)" := by
    simp only [DSL.Signature.canonical,DSL.Account.getter,String.append_assoc]; rfl
  have updateId : (DSL.Account.setter slot u expr g).toSignature.canonical = u ++ "(uint256)" := by
    simp only [DSL.Signature.canonical,DSL.Account.setter,String.append_assoc]; rfl
  simp only [Surface.Single,Surface.Decodes,Surface.Matches,DSL.Contract.abi,shape.methods,
    List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
  rcases ok with ⟨val,⟨size,sel,hw⟩|⟨size,sel⟩⟩
  · have fit : DSL.Ty.address.fits (read 32 (i.data.drop 4)) = true := decide_eq_true hw
    refine ⟨_,⟨.inl rfl,val,size,sel.trans (congrArg methodID viewId.symm),?_⟩,?_⟩
    · change (true && (DSL.Ty.address.fits (read 32 (i.data.drop 4)) && true)) = true
      simp [fit]
    · rintro t ⟨rfl|rfl,_,_,id,_⟩
      · rfl
      · exact False.elim (diff (sel.symm.trans (id.trans (congrArg methodID updateId))))
  · have fit : DSL.Ty.uint.fits (read 32 (i.data.drop 4)) = true := decide_eq_true (read_lt 32 _)
    refine ⟨_,⟨.inr rfl,val,size,sel.trans (congrArg methodID updateId.symm),?_⟩,?_⟩
    · change (true && (DSL.Ty.uint.fits (read 32 (i.data.drop 4)) && true)) = true
      simp [fit]
    · rintro t ⟨rfl|rfl,_,_,id,_⟩
      · exact False.elim (diff ((id.trans (congrArg methodID viewId)).symm.trans sel))
      · rfl

/-- Complete malformed-ABI behavior for the storage interpreter,
    independently of the journal into which this frame is embedded. -/
def Rejects (c : DSL.Contract) (rt : EVM.Bytes) : Prop :=
  ∀ (i : Input) (e : Storage.Env) (gas : Nat) (s : Storage.State), ¬ Surface.Single c i →
    ∃ cost, Storage.run rt i e gas s = refused s cost gas

theorem Exact.rejects (actual : Exact prices rt v u expr fee)
    (shape : DSL.Account.Shape c slot v u expr g)
    (diff : methodID (v ++ "(address)") ≠ methodID (u ++ "(uint256)")) :
    Rejects c rt := by
  intro i e gas s bad
  rw [actual,receipt]
  · split
    next write =>
      split
      next ok => exact (bad (single shape diff _ ⟨ok.1,.inr ⟨ok.2,write⟩⟩)).elim
      exact ⟨_,rfl⟩
    · split
      next ok => exact (bad (single shape diff _ ⟨ok.1,.inl ok.2⟩)).elim
      exact ⟨_,rfl⟩
  · intro write ok
    exact (bad (single shape diff _ ⟨ok.1,.inr ⟨ok.2,write⟩⟩)).elim

theorem closed (shape : DSL.Account.Shape c slot v u expr g)
    (diff : methodID (v ++ "(address)") ≠ methodID (u ++ "(uint256)"))
    (actual : Exact prices rt v u expr fee) : Surface.Closed c rt := by
  intro j f native installed bad
  obtain ⟨cost,h⟩ := actual.rejects shape diff (Pure.input f) (context j f) f.gas
    (project j f.owner) bad
  have eq : localRun j f = refused (project j f.owner) cost f.gas := by
    unfold localRun
    rw [installed,h]
  refine Surface.refused ⟨cost,?_⟩
  rw [run_storage native,eq]
  · simp only [observe,refused]
    split <;> simp only [patch_project] <;> rfl
  · rw [eq,refused]
    split <;> simp

def Live (prices : Prices) (rt : EVM.Bytes) (v u : String) (expr : DSL.Expr) (fee : Nat) :=
  ∀ (j : Execution.State) (f : World.Frame), Calls.precompile f.codeAt = false →
    j.ledger.code f.codeAt = rt → (project j f.owner).current f.sender.val < modulus →
    Execution.run j f = observe j f.owner
      (receipt prices (methodID (v ++ "(address)")) (methodID (u ++ "(uint256)")) expr fee
        (Pure.input f) (context j f) f.gas (project j f.owner))

theorem live (actual : Exact prices rt v u expr fee) : Live prices rt v u expr fee := by
  intro j f native installed word
  have eq := actual (Pure.input f) (context j f) f.gas (project j f.owner) (fun _ _ => word)
  rw [run_storage native]
  · unfold localRun; rw [installed,eq]
  · unfold localRun
    rw [installed,eq]
    unfold receipt answer updateResult delayed refused viewed
    split <;> split
    · split
      · split
        · dsimp only; split <;> simp
        · unfold pending; dsimp only; split <;> simp <;> split <;> simp
      · split
        · dsimp only; split <;> simp
        · unfold writeResult; dsimp only; split <;> simp
    all_goals split <;> simp

end FormalEVM.Proof.Account
