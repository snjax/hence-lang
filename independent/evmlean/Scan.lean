import HashStep

/-!
Evaluate EVMLean's jump destination computation in a single structural
recursion over bytes. This avoids kernel reduction of a large well-founded
recursor over a repeated ByteArray lookup at each program counter.
-/
namespace FormalEVM.Bridge.Slots
open Ethereum (UInt256)
open Ethereum.EVM (D_J_aux N D_J parseInstr argOnNBytesOfInstr)
open FormalEVM.EVM

def scan : Bytes → Nat → Nat → Array UInt256 → Array UInt256
  | [],_,_,ds => ds
  | _::bs,i,k+1,ds => scan bs (i+1) k ds
  | b::bs,i,0,ds =>
    match parseInstr b with
    | none => ds
    | some op =>
      scan bs (i+1) (argOnNBytesOfInstr op)
        (if op = .JUMPDEST then ds.push (UInt256.ofNat i) else ds)

private theorem get? (c : ByteArray) (i : Nat) :
    c.get? i = c.data.toList[i]? := by
  unfold ByteArray.get?
  simp only [Array.getElem?_toList]
  split
  next h => rw [getElem?_pos c.data i (show i < c.data.size from h)]; rfl
  next h => rw [getElem?_neg c.data i (show ¬i < c.data.size from h)]

private theorem dropEq (c : ByteArray) (i skip : Nat) (ds : Array UInt256)
    (xs : Bytes) (eq : c.data.toList.drop i = xs) :
    D_J_aux c (i+skip) ds = scan xs i skip ds := by
  induction xs generalizing i skip ds with
  | nil =>
    have endPC : c.data.toList.length ≤ i := List.drop_eq_nil_iff.mp eq
    rw [D_J_aux,get?,getElem?_neg _ _ (by omega)]
    rfl
  | cons b bs ih =>
    have more : c.data.toList.drop (i+1) = bs := by
      rw [←List.drop_drop,eq]; rfl
    cases skip with
    | succ n =>
      rw [scan,show i+(n+1)=i+1+n by omega]; exact ih _ _ _ more
    | zero =>
      have hit : c.get? i = some b := by
        rw [get?,←List.head?_drop,eq]; rfl
      rw [Nat.add_zero,D_J_aux,hit,scan]
      simp only [bind,Option.bind]
      cases parseInstr b with
      | none => rfl
      | some op => exact ih _ _ _ more

theorem scanEq (code : Bytes) :
    D_J ⟨code.toArray⟩ 0 = scan code 0 0 #[] := by
  exact dropEq _ 0 0 #[] code (by simp)

end FormalEVM.Bridge.Slots
