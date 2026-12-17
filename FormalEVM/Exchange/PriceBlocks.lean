import FormalEVM.Exchange.PriceMath

namespace FormalEVM.Exchange.Price
open EVM DSL.Exchange IR.Region

def ops := Kernel.ops swapNet swapScale

theorem boundedPrefix {c : Bytes} {pc : Nat} (e : Exact) (i : Input) (m : Bytes) (x y n : Nat)
    (h : sees c pc (ops e) = true) :
    let q := evaluate e x y n
    Path.Below 6 c i ⟨pc,[x,y,n],m⟩ 88 ⟨pc+34,[q.bad,q.a,q.b],m⟩ :=
  Kernel.boundedPrefix swapNet swapScale e i m x y n h

theorem prefixPath {c : Bytes} {pc : Nat} (e : Exact) (i : Input) (m : Bytes) (x y n : Nat)
    (h : sees c pc (ops e) = true) :
    let q := evaluate e x y n
    Path c i ⟨pc,[x,y,n],m⟩ 88 ⟨pc+34,[q.bad,q.a,q.b],m⟩ :=
  Kernel.prefixPath swapNet swapScale e i m x y n h

end FormalEVM.Exchange.Price
