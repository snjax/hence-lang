import FormalEVM.Flash.Grant

namespace FormalEVM.Flash.Grant
open EVM
set_option maxRecDepth 16000
set_option maxHeartbeats 750000

/-- Alternative, zero-value initcode. CALL(30000, 30, 0, 28, 68, 0, 0)
    invokes the certified token. Only the success branch returns the normal
    borrower runtime. Its true return word is proved by Grant.approve. -/
def init : Bytes := [
  52,96,48,87,99,9,94,167,179,95,82,97,1,0,96,32,82,96,31,96,64,82,
  95,95,96,68,96,28,95,96,30,97,117,48,241,21,96,48,87,96,122,128,96,52,95,57,95,243,
  91,95,95,253] ++ Client.code

theorem price : init.length = 174 ∧ Deployment.base init = 55736 ∧
    Deployment.validCode Client.code = true ∧ Deployment.deposit Client.code = 24400 := by
  decide +kernel

def atCall : EVM.Frame := ⟨34,[30000,30,0,28,68,0,0],memory⟩
def resumed : EVM.Frame := ⟨35,[1],memory⟩
def ready : EVM.Frame := ⟨47,[0,122],Client.code⟩

theorem prefixPath : Path init ⟨[],0⟩ {} 68 atCall := by
  refine Path.first (g := 2) (b := ⟨1,[0],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨3,[48,0],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 10) (b := ⟨4,[],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨9,[0x095ea7b3],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 2) (b := ⟨10,[0,0x095ea7b3],[]⟩) rfl (by simp) ?_
  let a := scratch [0x095ea7b3]
  refine Path.first (g := 6) (b := ⟨11,[],a⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨14,[256],a⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨16,[32,256],a⟩) rfl (by simp) ?_
  let b := scratch [0x095ea7b3,256]
  refine Path.first (g := 6) (b := ⟨17,[],b⟩) (by
    change Action.next (3 + expand a 32 32) ⟨17,[],put a 32 (write 32 256)⟩ = _
    rw [show put a 32 (write 32 256) = b from scratch_write _ 1 _]
    rw [expand]
    simp only [a,Stable.scratch_size,List.length_cons,List.length_nil]
    rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨19,[31],b⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨21,[64,31],b⟩) rfl (by simp) ?_
  refine Path.first (g := 6) (b := ⟨22,[],memory⟩) (by
    change Action.next (3 + expand b 64 32) ⟨22,[],put b 64 (write 32 31)⟩ = _
    rw [show put b 64 (write 32 31) = memory from scratch_write _ 2 _]
    rw [expand]
    simp only [b,Stable.scratch_size,List.length_cons,List.length_nil]
    rfl) (by simp) ?_
  refine Path.first (g := 2) (b := ⟨23,[0],memory⟩) rfl (by simp) ?_
  refine Path.first (g := 2) (b := ⟨24,[0,0],memory⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨26,[68,0,0],memory⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨28,[28,68,0,0],memory⟩) rfl (by simp) ?_
  refine Path.first (g := 2) (b := ⟨29,[0,28,68,0,0],memory⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨31,[30,0,28,68,0,0],memory⟩) rfl (by simp) ?_
  exact Path.first (g := 3) (b := atCall) rfl (by simp [atCall]) (.refl _)

theorem suffixPath : Path init ⟨[],0⟩ resumed 47 ready := by
  refine Path.first (g := 3) (b := ⟨36,[0],memory⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨38,[48,0],memory⟩) rfl (by simp) ?_
  refine Path.first (g := 10) (b := ⟨39,[],memory⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨41,[122],memory⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨42,[122,122],memory⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨44,[52,122,122],memory⟩) rfl (by simp) ?_
  refine Path.first (g := 2) (b := ⟨45,[0,52,122,122],memory⟩) rfl (by simp) ?_
  refine Path.first (g := 18) (b := ⟨46,[122],Client.code⟩) rfl (by simp) ?_
  exact Path.first (g := 2) (b := ready) rfl (by simp [ready]) (.refl _)

theorem finish : step init ⟨[],0⟩ ready = .halt 0 false Client.code := rfl

end FormalEVM.Flash.Grant
