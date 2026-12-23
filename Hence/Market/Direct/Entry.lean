import Hence.Market.Layout
import Hence.Market.Direct.Plan

namespace Hence.Market.Direct
open EVM World.Execution DSL.Exchange DSL.Exchange.Full.Trade
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

namespace Named

def arm (side : Direction) (e : Exact) (to : Bool) : Arm :=
  match side with
  | .ethToToken => .ether e to
  | .tokenToEth => .token e to

def atBody (side : Direction) (e : Exact) (to : Bool) :=
  (arm side e to).pc + if side = .ethToToken then 9 else 11

def gate (d : Snapshot) (side : Direction) (e : Exact) (to : Bool) :=
  decide ((arm side e to).width ≤ d.input.data.length ∧
    (side = .ethToToken ∨ d.input.value = 0))

def gateFee (side : Direction) := if side = .ethToToken then 24 else 29

theorem enter (d : Snapshot) (sig : Nat) (side : Direction) (e : Exact) (to : Bool) :
    Reaches d ⟨(arm side e to).pc,[sig],[]⟩ ⟨atBody side e to,[],[]⟩
      (gate d side e to) (gateFee side) := by
  apply Reaches.guarded (by simp)
  cases side <;> cases e <;> cases to
  all_goals simp only [gateFee,arm,Arm.pc,atBody,ite_true,ite_false,reduceCtorEq,eq_self]
  walk dest,pop,push1 68,size,lt,push1 63,branch
  rotate_left
  walk dest,pop,push1 100,size,lt,push1 63,branch
  rotate_left
  walk dest,pop,push1 68,size,lt,push1 63,branch
  rotate_left
  walk dest,pop,push1 100,size,lt,push1 63,branch
  rotate_left
  walk dest,pop,value,push1 100,size,lt,lor,push1 63,branch
  rotate_left
  walk dest,pop,value,push1 132,size,lt,lor,push1 63,branch
  rotate_left
  walk dest,pop,value,push1 100,size,lt,lor,push1 63,branch
  rotate_left
  walk dest,pop,value,push1 132,size,lt,lor,push1 63,branch
  all_goals
    simp only [Proof.flag_zero,Nat.or_eq_zero_iff,gate,arm,Arm.width,Nat.not_lt,
      decide_eq_true_eq,true_or,false_or,
      reduceCtorEq,eq_self,true_and,and_comm]
    exact .refl _

def target : Direction → Exact → Nat
  | .ethToToken,.input => 2207 | .ethToToken,.output => 2274
  | .tokenToEth,.input => 2416 | .tokenToEth,.output => Layout.tokenOutput

def argAt : Direction → Nat
  | .ethToToken => 68 | .tokenToEth => 100

def delivered (d : Snapshot) (side : Direction) (to : Bool) :=
  if to then arg d (argAt side) else d.caller

theorem swap (d : Snapshot) (side : Direction) (e : Exact) :
    ReadPath code d ⟨atBody side e false,[],[]⟩ 13 ⟨target side e,[d.caller],[]⟩ := by
  cases side <;> cases e
  · walk caller,push2 2207,jump
    exact .refl _
  · walk caller,push2 2274,jump
    exact .refl _
  · walk caller,push2 2416,jump
    exact .refl _
  · walk caller,push2 Layout.tokenOutput,jump
    exact .refl _

section
attribute [local irreducible] arg Reaches
theorem canonical (d : Snapshot) (side : Direction) (e : Exact) :
    let pc := atBody side e true
    let dst := arg d (argAt side)
    Reaches d ⟨pc,[],[]⟩ ⟨pc+10,[dst],[]⟩ (decide (dst < 2^160)) 28 := by
  dsimp only
  refine Reaches.guarded (xs:=[arg d (argAt side)]) (by simp) ?_
  cases side <;> cases e
  walk push1 68,arg,dup1,push1 160,shr,push1 63,branch
  rotate_left
  walk push1 68,arg,dup1,push1 160,shr,push1 63,branch
  rotate_left
  walk push1 100,arg,dup1,push1 160,shr,push1 63,branch
  rotate_left
  walk push1 100,arg,dup1,push1 160,shr,push1 63,branch
  all_goals
    simp only [arg,argAt,Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff_lt (by decide : 0 < 2^160),
      decide_eq_true_eq]
    exact .refl _

end

theorem destination (d : Snapshot) (side : Direction) (e : Exact) (dst : Nat) :
    let pc := atBody side e true
    Reaches d ⟨pc+10,[dst],[]⟩ ⟨pc+19,[dst],[]⟩ (decide (dst ≠ d.owner ∧ dst ≠ 0)) 30 := by
  dsimp only
  apply Reaches.guarded (by simp)
  cases side <;> cases e
  all_goals
    walk dup1,iszero,dup2,address,eq,lor,push1 63,branch
    simp only [Nat.or_eq_zero_iff,Proof.flag_zero,decide_eq_true_eq,eq_comm (a := d.owner)]
    exact .refl _

theorem pass (d : Snapshot) (side : Direction) (e : Exact) (dst : Nat) :
    ReadPath code d ⟨atBody side e true+19,[dst],[]⟩ 11 ⟨target side e,[dst],[]⟩ := by
  cases side <;> cases e
  · walk push2 2207,jump
    exact .refl _
  · walk push2 2274,jump
    exact .refl _
  · walk push2 2416,jump
    exact .refl _
  · walk push2 Layout.tokenOutput,jump
    exact .refl _

end Named
end Hence.Market.Direct
