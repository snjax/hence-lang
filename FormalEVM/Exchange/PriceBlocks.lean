import FormalEVM.Exchange.PriceMath
import FormalEVM.IR.Dispatch
import FormalEVM.Proof.PathTail

namespace FormalEVM.Exchange.Price
open EVM DSL.Exchange IR.Region
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

/-- The two blocks share byte length, stack shape and price. All memory
    and calldata are preserved while evaluating the operands. -/
def ops : Exact → List Insn
  | .input =>
    [.op 0x5b,.op 0x82,.lit 2 swapNet,.op 2,.op 0x92,.op 0x81,.lit 2 swapScale,.op 2,.op 0x84,.op 1,
     .op 0x93,.op 0x83,.op 2,.op 0x92,.op 0x83,.op 4,.lit 2 swapNet,.op 0x90,.op 4,.op 0x18,
     .op 0x90,.op 0x83,.op 4,.lit 2 swapScale,.op 0x11,.op 0x17]
  | .output =>
    [.op 0x5b,.op 0x91,.op 0x80,.op 0x80,.lit 2 swapScale,.op 2,.op 0x84,.op 2,.op 0x92,.op 3,
     .op 0x92,.op 0x82,.op 4,.lit 2 swapScale,.op 0x90,.op 4,.op 0x18,
     .op 0x82,.lit 2 swapNet,.op 2,.op 0x92,.op 0x83,.op 4,.lit 2 swapNet,.op 0x18,.op 0x17]

-- Infer the next gas charge and stack from the machine definition.
local macro "tick " h:ident : tactic =>
  `(tactic| (apply Path.Below.first
             · simp only [step,$h:ident]
               rfl
             · simp))

local macro "literal " h:ident : tactic =>
  `(tactic| refine Path.Below.first (push2 ($h:ident).1 ($h:ident).2) (by simp) ?_)

theorem boundedPrefix {c : Bytes} {pc : Nat} (e : Exact) (i : Input) (m : Bytes) (x y n : Nat)
    (h : sees c pc (ops e) = true) :
    let q := evaluate e x y n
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

theorem prefixPath {c : Bytes} {pc : Nat} (e : Exact) (i : Input) (m : Bytes) (x y n : Nat)
    (h : sees c pc (ops e) = true) :
    let q := evaluate e x y n
    Path c i ⟨pc,[x,y,n],m⟩ 88 ⟨pc+34,[q.bad,q.a,q.b],m⟩ :=
  (boundedPrefix e i m x y n h).path (by decide)

end FormalEVM.Exchange.Price
