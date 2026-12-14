import FormalEVM.Proof.Surface
import FormalEVM.Token.Decode
import FormalEVM.Liquidity.Entry
import FormalEVM.V1.Entry
import FormalEVM.Stable.Entry
import FormalEVM.Flash.Guard

namespace FormalEVM
open World World.Execution World.Calls
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

namespace V1

theorem indexCorrect : Surface.Index DSL.Examples.V1 Method (fun m => (method m).toSignature) Decodes := by
  refine ⟨Surface.listed (xs := all) (by intro m; cases m <;> decide) ?_,
    ?_,fun a b => unambiguous a b⟩
  · rfl
  · intro m i
    have eq : Surface.args (method m).toSignature i = arguments i m := by cases m <;> rfl
    simp only [Surface.Matches,eq]
    exact ⟨fun h => ⟨h.1,h.2.1.1,h.2.1.2,h.2.2⟩,
      fun h => ⟨h.1,⟨h.2.1,h.2.2.1⟩,h.2.2.2⟩⟩

theorem closedABI : Surface.Closed DSL.Examples.V1 code := by
  intro j f native installed bad
  exact Surface.refused (rejected native installed (.inr (indexCorrect.miss bad)))

theorem lockedABI : Surface.Locked code := by
  intro j f native installed held
  exact Surface.refused (rejected native installed (.inl held))

end V1

namespace Stable

theorem indexCorrect : Surface.Index DSL.Examples.Stable Method (fun m => (method m).toSignature) Decodes := by
  refine ⟨Surface.listed (xs := all) (by intro m; cases m <;> decide) ?_,
    ?_,fun a b => unambiguous a b⟩
  · rfl
  · intro m i
    have eq : Surface.args (method m).toSignature i = arguments i m := by cases m <;> rfl
    simp only [Surface.Matches,eq]
    exact ⟨fun h => ⟨h.1,h.2.1.1,h.2.1.2,h.2.2⟩,
      fun h => ⟨h.1,⟨h.2.1,h.2.2.1⟩,h.2.2.2⟩⟩

theorem closedABI : Surface.Closed DSL.Examples.Stable code := by
  intro j f native installed bad
  exact Surface.refused (rejected native installed (.inr (indexCorrect.miss bad)))

theorem lockedABI : Surface.Locked code := by
  intro j f native installed held
  exact Surface.refused (rejected native installed (.inl held))

end Stable

namespace Liquidity

theorem indexCorrect : Surface.Index DSL.Examples.Liquidity Method (fun m => (method m).toSignature) Decodes := by
  refine ⟨Surface.listed (xs := all) (by intro m; cases m <;> decide) ?_,
    ?_,fun a b => unambiguous a b⟩
  · rfl
  · intro m i
    have eq : Surface.args (method m).toSignature i = arguments i m := by cases m <;> rfl
    simp only [Surface.Matches,eq]
    exact ⟨fun h => ⟨h.1,h.2.1.1,h.2.1.2,h.2.2⟩,
      fun h => ⟨h.1,⟨h.2.1,h.2.2.1⟩,h.2.2.2⟩⟩

theorem closedABI : Surface.Closed DSL.Examples.Liquidity code := by
  intro j f native installed bad
  exact Surface.refused (rejected native installed (.inr (indexCorrect.miss bad)))

theorem lockedABI : Surface.Locked code := by
  intro j f native installed held
  exact Surface.refused (rejected native installed (.inl held))

end Liquidity

namespace Token

theorem indexCorrect : Surface.Index DSL.Examples.Token Method (fun m => (method m).toSignature) Decodes := by
  refine ⟨Surface.listed (xs := all) (by intro m; cases m <;> decide) ?_,
    ?_,fun a b => unambiguous a b⟩
  · rfl
  · intro m i
    have eq : Surface.args (method m).toSignature i = arguments m i := by cases m <;> rfl
    simp only [Surface.Matches,eq]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩,
      fun h => ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩⟩

theorem closedABI : Surface.Closed DSL.Examples.Token code := by
  intro j f native installed bad
  obtain ⟨cost,no⟩ := malformed (Pure.input f) (indexCorrect.miss bad)
  have body : localRun j f =
      ((EVM.Bill.mk cost true []).settle f.gas,project j f.owner) := by
    unfold localRun
    rw [installed,no]
  refine Surface.refused ⟨cost,?_⟩
  rw [run_storage native,body]
  · simp only [observe,patch_project,EVM.Bill.settle]
    split <;> rfl
  · rw [body]
    simp only [EVM.Bill.settle]
    split <;> simp

end Token

namespace Flash

theorem indexCorrect : Surface.Index DSL.Examples.Flash Method signature Decodes := by
  refine ⟨Surface.listed (xs := [.fees,.repay,.loan]) (by intro m; cases m <;> decide) ?_,
    ?_,fun a b => unique a b⟩
  · exact complete.1.symm
  · intro m i
    have eq : Surface.args (signature m) i = args i m := by cases m <;> rfl
    simp only [Surface.Matches,eq]
    exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1.symm,h.2.2.2⟩,
      fun h => ⟨h.1,h.2.1,h.2.2.1.symm,h.2.2.2⟩⟩

theorem closedABI : Surface.Closed DSL.Examples.Flash code := by
  intro j f native installed bad
  exact rejected native installed (fun m h => indexCorrect.miss bad m h.1)

end Flash

end FormalEVM
