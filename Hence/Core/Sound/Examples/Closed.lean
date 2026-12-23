import Hence.Core.Sound

/-! The smallest package. It accepts nothing and stores nothing, and its whole
certificate is computed here. This shows that the premises of
`Package.Certificate.guarantee` can be met. -/
namespace Hence.Core.Sound.Closed
open Hence.Core Exec
open EVM (Hash)

def spec : Core.Spec := {name := "Closed", creation := {name := "constructor", payable := true, body := .stop}}

/-- PUSH0 PUSH0 REVERT -/
def runtime : EVM.Bytes := [0x5f,0x5f,0xfd]

/-- Copies the runtime from an immediate and returns it. -/
def init : EVM.Bytes := [0x62,0x5f,0x5f,0xfd,0x5f,0x52,0x60,3,0x60,29,0xf3]

def package : Package where
  spec := spec
  runtime := runtime
  layout := {entries := []}
  places := []
  gas := []
  idle := 4

theorem closed (s : Spec.State) (c : Spec.Ctx) (data : EVM.Bytes) :
    spec.enter s c (Abi.input spec data) = .fail .empty := by
  have none_ : Abi.target spec data = none := by unfold Abi.target; split <;> rfl
  unfold Abi.input
  split
  · rfl
  · rw [none_]; rfl

/-- Nothing is stored, so every storage represents every state. -/
theorem stands [Hash] (asked : List EVM.Bytes) (w : Nat → Nat) (s : Spec.State) :
    Storage.Represents package.layout asked w (package.cells s) :=
  ⟨fun v => absurd v (by simp [Storage.Layout.Valid,package]),fun v => absurd v (by simp [Storage.Layout.Valid,package])⟩

theorem run : package.Runtime where
  size := by decide
  explored := by
    intro w m
    refine ⟨5,((exec (Code.ofBytes runtime) 5 (w.route spec).start).toOption.getD []),?_,?_⟩
    · rcases List.mem_cons.mp m with rfl | m
      · rfl
      rw [List.mem_singleton.mp m]; rfl
    have shape : ∀ l ∈ ((exec (Code.ofBytes runtime) 5 (w.route spec).start).toOption.getD []),
        l.kind = .reverted ∧ l.data = [] ∧ l.plain = true ∧ l.state.need ≤ w.claim package := by
      rcases List.mem_cons.mp m with rfl | m
      · decide
      rw [List.mem_singleton.mp m]; decide
    refine ⟨fun l h => (shape l h).2.2.1,fun l h => (shape l h).2.2.2,fun l h => ?_⟩
    obtain ⟨kind,data,_⟩ := shape l h
    intro _ σ s _
    unfold Leaf.Fulfills
    rw [kind,data]
    exact ⟨.empty,closed s _ _,rfl⟩

theorem kept : Spec.commit spec true .empty [] = .ok .empty := by
  have typed : Spec.Typed spec.tables .empty := fun _ h => absurd h List.not_mem_nil
  unfold Spec.commit
  rw [ite_eq_right (fun h => absurd h.2 (by decide)),ite_eq_right (by decide),
    ite_eq_right (by decide),ite_eq_right (by decide)]
  dsimp only
  rw [show Spec.State.empty.update [] = .empty from rfl,ite_eq_right (not_not_intro typed)]
  exact ite_eq_left ⟨fun _ _ => rfl,⟨typed,fun _ h => absurd h List.not_mem_nil⟩,.inl rfl⟩

/-- Any sender, any value and any world. -/
theorem build : package.Built init 617 where
  deposit := by decide
  explored := by
    refine ⟨20,((exec (Code.ofBytes init) 20 {}).toOption.getD []),rfl,?_⟩
    intro l m
    have shape : l.plain = true ∧ l.state.need ≤ 617 ∧
        l.state.cost + EVM.Deployment.deposit runtime ≤ 617 ∧ l.kind = .returned ∧
        l.state.logs = [] ∧ l.data = [⟨.word (.lit 6250493),29,3⟩] := by
      revert l; decide
    refine ⟨shape.1,shape.2.1,shape.2.2.1,?_⟩
    intro _ σ o pre
    unfold Leaf.Begins
    rw [shape.2.2.2.1,shape.2.2.2.2.1,shape.2.2.2.2.2]
    refine ⟨?_,⟨.empty,[],[]⟩,?_,⟨fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil⟩,rfl,stands ..⟩
    · change EVM.slice (EVM.write 32 (6250493 % EVM.modulus)) 29 3 ++ [] = runtime
      decide
    · have none_ : o.args = [] := by
        have := pre.args
        simp only [Spec.accepts,Spec.flat,package,spec,Bool.and_eq_true,beq_iff_eq] at this
        exact List.length_eq_zero_iff.mp this.1.symm
      rw [none_]
      unfold Core.Spec.create Spec.Method.flow
      rw [ite_eq_right (by decide),ite_eq_right (fun h => absurd h.2 (by decide))]
      change Spec.finish spec true [] [] {state := .empty, env := []} = _
      unfold Spec.finish
      rw [ite_eq_right (by decide),kept]

theorem guarantee : package.Guarantee init 617 :=
  Package.Certificate.guarantee ⟨run,build.constructor⟩

end Hence.Core.Sound.Closed
