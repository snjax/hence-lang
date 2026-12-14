import FormalEVM.Proof.Steps
import FormalEVM.Proof.Account.Proxy.Code

namespace FormalEVM.Proof.Account.Proxy
open Steps
open EVM
set_option maxRecDepth 9000
set_option maxHeartbeats 550000

private theorem raw (xs : Bytes) : read 4 (213::94::198::151::xs) = Proxy.selector := by
  simp only [EVM.read,List.headD_cons,List.tail_cons]
  decide +kernel

private theorem route (d : Config) (i : Input) :
    Path d.runtime i {} 20 ⟨13,[83,flag (Proxy.selector = read 4 i.data)],[]⟩ := by
  refine Path.first (g := 2) (b := ⟨1,[0],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨2,[read 32 i.data],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨4,[224,read 32 i.data],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨5,[read 4 i.data],[]⟩)
    (by rw [← EVM.selector]; rfl) (by simp) ?_
  have he : read 4 (d.runtime.drop 6) = Proxy.selector := raw (d.runtime.drop 10)
  refine Path.first (g := 3) (b := ⟨10,[Proxy.selector,read 4 i.data],[]⟩) (push4 rfl he) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨11,[flag (Proxy.selector = read 4 i.data)],[]⟩)
    rfl (by simp) ?_
  exact Path.first (g := 3) (push1 rfl rfl) (by simp) (.refl _)

theorem routeOrdinary (d : Config) (i : Input) (ordinary : read 4 i.data ≠ Proxy.selector) :
    Path d.runtime i {} 30 ⟨14,[],[]⟩ := by
  have p := route d i
  rw [flag,ite_eq_right (Ne.symm ordinary)] at p
  exact p.trans (extra := 10) (.first (g := 10) (conditional rfl (by rw [d.jumps]; split <;> decide)) (by simp) (.refl _))

theorem routeAdmin (d : Config) (i : Input) (hit : read 4 i.data = Proxy.selector) :
    Path d.runtime i {} 30 ⟨83,[],[]⟩ := by
  have p := route d i
  rw [flag,ite_eq_left hit.symm] at p
  exact p.trans (extra := 10) (.first (g := 10) (conditional rfl (by rw [d.jumps]; split <;> decide)) (by simp) (.refl _))

end FormalEVM.Proof.Account.Proxy
