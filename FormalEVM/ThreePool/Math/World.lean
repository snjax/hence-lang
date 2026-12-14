import FormalEVM.ThreePool.Math
import FormalEVM.IR.Checked.World

namespace FormalEVM.ThreePool.Math
open IR.Checked
open World World.Execution
open DSL.ThreePool.Math (Triple getD solveY)

variable {p : Process} {pc start reject ret paid x z amp d : Nat} {xs tail : List Nat}
  {result : Option Nat} {m : Bytes} {b : Triple}

theorem evalD (ok : checkD (image p) pc start reject = true)
    (cpu : p.cpu = ⟨pc,b.x::b.y::b.z::amp::ret::tail,m⟩)
    (deny : Gate.Deny (image p) reject) (target : ret ∈ EVM.jumpdests (image p))
    (room : tail.length + 25 ≤ 1024) (fit : b.Fits) (wa : amp < EVM.modulus) (j : State) :
    eval j p = dispatch j p ret tail (gasD pc start reject b amp) (getD b amp) :=
  (runD ok target room fit wa).eval cpu deny j

theorem evalY (ok : checkY (image p) pc reject = true)
    (cpu : p.cpu = ⟨pc,x::z::amp::d::ret::tail,m⟩)
    (deny : Gate.Deny (image p) reject) (target : ret ∈ EVM.jumpdests (image p))
    (room : tail.length + 25 ≤ 1024)
    (wx : x < EVM.modulus) (wz : z < EVM.modulus) (wa : amp < EVM.modulus)
    (wd : d < EVM.modulus) (j : State) :
    eval j p = dispatch j p ret tail (gasY pc reject x z amp d) (solveY x z amp d) :=
  (runY ok target room wx wz wa wd).eval cpu deny j

end FormalEVM.ThreePool.Math
