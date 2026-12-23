import Hence.Market.Layout
import Hence.Market.Walk
import Hence.Market.Guards
import Hence.DSL.Exchange.Trade.Admits
import Hence.Proof.Arithmetic

namespace Hence.Market.Direct
open EVM World.Execution DSL.Exchange DSL.Exchange.Full.Trade

/-- All side exits in these blocks have a common REVERT handler. The
    live stack after a rejection can contain partial results. A branch has
    two exact costs. The abort cost stops at the first failed test, just
    before entering the five-gas REVERT block. -/
def Reaches (d : Snapshot) (a b : Frame) (ok : Bool) (cost : Nat) (abort : Nat := cost) : Prop :=
  if ok then ReadPath code d a cost b
  else abort ≤ cost ∧ ∃ xs, xs.length ≤ 1022 ∧ ReadPath code d a abort ⟨63,xs,a.memory⟩

namespace Reaches
variable {d : Snapshot} {a b z : Frame} {u v : Bool} {g h : Nat}

variable {firstFee secondFee : Nat}

theorem thenDo (first : Reaches d a b u g firstFee) (mem : b.memory = a.memory)
    (second : Reaches d b z v h secondFee) :
    Reaches d a z (u && v) (g+h) (if u then g+secondFee else firstFee) := by
  cases u
  · obtain ⟨cap,xs,len,p⟩ := first
    exact ⟨by simp only [Bool.false_eq_true,↓reduceIte]; omega,xs,len,p⟩
  cases v
  · obtain ⟨cap,xs,len,p⟩ := second
    rw [mem] at p
    exact ⟨Nat.add_le_add_left cap g,xs,len,ReadPath.trans first p⟩
  exact ReadPath.trans first second

theorem extend (first : Reaches d a b u g firstFee) (second : ReadPath code d b h z) :
    Reaches d a z u (g+h) firstFee := by
  cases u
  · obtain ⟨cap,xs,len,p⟩ := first
    exact ⟨by omega,xs,len,p⟩
  exact ReadPath.trans first second

theorem guarded {pc : Nat} {xs : List Nat} (len : xs.length ≤ 1022)
    (h : ReadPath code d a g ⟨if u then pc else 63,xs,a.memory⟩) :
    Reaches d a ⟨pc,xs,a.memory⟩ u g := by
  cases u
  · exact ⟨Nat.le_refl _,xs,len,h⟩
  · exact h

theorem arrived (h : ReadPath code d a g b) : Reaches d a b true g := h

theorem rejectedExact (h : Reaches d a b u g firstFee) (bad : u = false)
    {p : Process} (img : image p = code) (view : snapshot p = d) (cpu : p.cpu = a)
    (j : State) : firstFee ≤ g ∧ eval j p = Gate.rejected j p (firstFee+5) := by
  subst u
  obtain ⟨cap,xs,len,path⟩ := h
  exact ⟨cap,Gate.Deny.linear (by exact (show Gate.Deny (image p) 63 by
    rw [img]; exact Guards.deny)) (path p img view cpu) rfl len j⟩

theorem rejected (h : Reaches d a b u g firstFee) (bad : u = false)
    {p : Process} (img : image p = code) (view : snapshot p = d) (cpu : p.cpu = a)
    (j : State) : ∃ k, k ≤ g+5 ∧ eval j p = Gate.rejected j p k := by
  obtain ⟨bound,eq⟩ := h.rejectedExact bad img view cpu j
  exact ⟨firstFee+5,by omega,eq⟩

end Reaches

def arg (d : Snapshot) (n : Nat) := EVM.read 32 (d.input.data.drop n)
def env (d : Snapshot) : DSL.Ambient := ⟨d.owner,d.balance,d.time,d.input.value⟩

/-- An arm fixes just the ABI shape. Every economic parameter comes
    from the actual incoming bytes and the current message frame. -/
inductive Arm
  | ether (side : Exact) (sendTo : Bool)
  | token (side : Exact) (sendTo : Bool)
  | receive
  deriving DecidableEq, Repr

namespace Arm
def pc : Arm → Nat
  | .ether .input false => 2006 | .ether .input true => 2020
  | .ether .output false => 2052 | .ether .output true => 2066
  | .token .input false => 2098 | .token .input true => 2114
  | .token .output false => 2148 | .token .output true => 2164
  | .receive => 2198

def width : Arm → Nat
  | .ether _ false => 68 | .ether _ true | .token _ false => 100
  | .token _ true => 132 | .receive => 0

def order (d : Snapshot) : Arm → Order
  | .ether e transfer => .ether e (arg d 4) (arg d 36) (if transfer then some (arg d 68) else none)
  | .token e transfer => .token e (arg d 4) (arg d 36) (arg d 68)
      (if transfer then some (arg d 100) else none)
  | .receive => .receive

def trade (d : Snapshot) (k : Arm) := (k.order d).trade (env d) d.caller

def clean (d : Snapshot) : Arm → Bool
  | .ether _ true => decide (arg d 68 < 2^160)
  | .token _ true => decide (arg d 100 < 2^160)
  | _ => true

theorem clean_iff (d : Snapshot) (k : Arm) : k.clean d = true ↔ (k.order d).Valid := by
  have fit (n : Nat) : arg d n < 2^256 := EVM.read_lt 32 _
  cases k <;> (try cases ‹Bool›) <;> simp [order,Order.Valid,clean,fit]

def accepted (d : Snapshot) (k : Arm) :=
  decide (k.width ≤ d.input.data.length) && k.clean d && (k.order d).active (env d)

def acquire : Arm → Nat
  | .ether .input _ | .receive => 2228 | .ether .output _ => 2291
  | .token .input _ => 2435 | .token .output _ => Layout.acquireTO

def reserve : Arm → Nat
  | .ether .input _ | .receive => 2240 | .ether .output _ => 2303
  | .token .input _ => 2447 | .token .output _ => Layout.toReserve

def price : Arm → Nat
  | .ether .input _ | .receive => 2260 | .ether .output _ => 2325
  | .token .input _ => Layout.tiPrice | .token .output _ => Layout.toPrice

def stack (d : Snapshot) (k : Arm) : List Nat :=
  let t := k.trade d
  match k with
  | .ether .input _ | .receive => [t.limit,t.recipient]
  | _ => [t.recipient]

end Arm
end Hence.Market.Direct
