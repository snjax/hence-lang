import FormalEVM.DSL.Exchange.Exact
import FormalEVM.Proof.Arithmetic
import FormalEVM.IR.Dispatch
import FormalEVM.Proof.PathTail

namespace FormalEVM.Exchange.Price
open EVM DSL.Exchange IR.Region
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

/-- Values at the unique conditional jump in each routine. A nonzero word
    rejects the call. Both operands are consumed only after the check. -/
structure Operands where
  bad : Nat
  a : Nat
  b : Nat

/-! The PUSH2 words are operands of the certificate. Region.sees checks
    every occurrence against the deployed bytes, including repeated uses
    of a coefficient in the overflow guards. -/
namespace Kernel

def evaluate (net scale : Nat) : Exact → Nat → Nat → Nat → Operands
  | .input, x, y, n =>
    let t := net*n % modulus
    let a := y*t % modulus
    let b := (t + scale*x % modulus) % modulus
    ⟨flag (scale > b/x) ||| (a/y/net ^^^ n), a, b⟩
  | .output, x, y, n =>
    let a := x*(scale*n % modulus) % modulus
    let v := (y+modulus-n) % modulus
    let b := net*v % modulus
    ⟨(net ^^^ b/v) ||| (a/x/scale ^^^ n), a, b⟩

/-- The two blocks share byte length, stack shape and price. All memory
    and calldata are preserved while evaluating the operands. -/
def ops (net scale : Nat) : Exact → List Insn
  | .input =>
    [.op 0x5b,.op 0x82,.lit 2 net,.op 2,.op 0x92,.op 0x81,.lit 2 scale,.op 2,.op 0x84,.op 1,
     .op 0x93,.op 0x83,.op 2,.op 0x92,.op 0x83,.op 4,.lit 2 net,.op 0x90,.op 4,.op 0x18,
     .op 0x90,.op 0x83,.op 4,.lit 2 scale,.op 0x11,.op 0x17]
  | .output =>
    [.op 0x5b,.op 0x91,.op 0x80,.op 0x80,.lit 2 scale,.op 2,.op 0x84,.op 2,.op 0x92,.op 3,
     .op 0x92,.op 0x82,.op 4,.lit 2 scale,.op 0x90,.op 4,.op 0x18,
     .op 0x82,.lit 2 net,.op 2,.op 0x92,.op 0x83,.op 4,.lit 2 net,.op 0x18,.op 0x17]

-- Infer the next gas charge and stack from the machine definition.
local macro "tick " h:ident : tactic =>
  `(tactic| (apply Path.Below.first
             · simp only [step,$h:ident]
               rfl
             · simp))

local macro "literal " h:ident : tactic =>
  `(tactic| refine Path.Below.first (push2 ($h:ident).1 ($h:ident).2) (by simp) ?_)

theorem boundedPrefix (net scale : Nat) {c : Bytes} {pc : Nat} (e : Exact) (i : Input) (m : Bytes) (x y n : Nat)
    (h : sees c pc (ops net scale e) = true) :
    let q := evaluate net scale e x y n
    Path.Below 6 c i ⟨pc,[x,y,n],m⟩ 88 ⟨pc+34,[q.bad,q.a,q.b],m⟩ := by
  cases e <;> simp only [ops,sees,Bool.and_eq_true,decide_eq_true_eq] at h <;>
    obtain ⟨a,b,d,f,g,h,j,k,l,o,p,q,r,s,t,u,v,w,z,aa,ab,ac,ad,ae,af,ag,_⟩ := h
  · tick a; tick b; literal d; tick f; tick g; tick h; literal j; tick k; tick l; tick o
    tick p; tick q; tick r; tick s; tick t; tick u; literal v; tick w; tick z; tick aa
    tick ab; tick ac; tick ad; literal ae; tick af; tick ag
    exact .refl _
  · tick a; tick b; tick d; tick f; literal g; tick h; tick j; tick k; tick l; tick o
    tick p; tick q; tick r; literal s; tick t; tick u; tick v
    tick w; literal z; tick aa; tick ab; tick ac; tick ad; literal ae; tick af; tick ag
    exact .refl _

theorem prefixPath (net scale : Nat) {c : Bytes} {pc : Nat} (e : Exact) (i : Input) (m : Bytes) (x y n : Nat)
    (h : sees c pc (ops net scale e) = true) :
    let q := evaluate net scale e x y n
    Path c i ⟨pc,[x,y,n],m⟩ 88 ⟨pc+34,[q.bad,q.a,q.b],m⟩ :=
  (boundedPrefix net scale e i m x y n h).path (by decide)

end Kernel
end FormalEVM.Exchange.Price
