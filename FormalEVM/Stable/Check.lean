import FormalEVM.Stable.Call
import FormalEVM.Proof.MemOps

namespace FormalEVM.Stable.Transfer.Check
open EVM
open V1.Position (bad accept)
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

variable {m : Bytes} {xs : List Nat} {ok len word : Nat}

theorem status (i : Input) (bound : xs.length ≤ 6) :
    EVM.Path code i ⟨532,ok::xs,m⟩ 6 ⟨535,32::flag (ok = 0)::xs,m⟩ := by
  refine .first (g := 3) (b := ⟨533,flag (ok = 0)::xs,m⟩)
    rfl (by simp; omega) ?_
  refine .first (g := 3) (b := ⟨535,32::flag (ok = 0)::xs,m⟩)
    rfl (by simp; omega) ?_
  exact .refl _

private theorem branchOp (i : Input) (condition : Nat) :
    EVM.step code i ⟨546,54::condition::xs,m⟩ =
      .next 10 ⟨if condition = 0 then 547 else 54,xs,m⟩ := by
  have op : (code[546]?.getD 0).toNat = 0x57 := rfl
  have dest : 54 ∈ jumpdests code := by rw [destinations]; decide
  simp only [EVM.step,op,ite_eq_left dest]
  split <;> rfl

def destination (ok len word : Nat) := if bad ok len word = 0 then 547 else 54

theorem response (i : Input) (bound : xs.length ≤ 6) (size : 128 ≤ m.length) :
    EVM.Path code i ⟨536,len::32::flag (ok = 0)::xs,m⟩ 33
      ⟨destination ok len (EVM.read 32 m),xs,m⟩ := by
  let fail := flag (len < 32) ||| flag (ok = 0)
  let value := EVM.read 32 m
  refine .first (g := 3) (b := ⟨537,flag (len < 32)::flag (ok = 0)::xs,m⟩)
    rfl (by simp; omega) ?_
  refine .first (g := 3) (b := ⟨538,fail::xs,m⟩)
    rfl (by simp; omega) ?_
  refine .first (g := 2) (b := ⟨539,0::fail::xs,m⟩)
    rfl (by simp; omega) ?_
  refine .first (g := 3) (b := ⟨540,value::fail::xs,m⟩)
    (EVM.loadPaid rfl (by omega) (by rw [List.drop_zero])) (by simp; omega) ?_
  refine .first (g := 3) (b := ⟨542,1::value::fail::xs,m⟩)
    rfl (by simp; omega) ?_
  refine .first (g := 3) (b := ⟨543,(1 ^^^ value)::fail::xs,m⟩)
    rfl (by simp; omega) ?_
  refine .first (g := 3) (b := ⟨544,bad ok len value::xs,m⟩)
    rfl (by simp; omega) ?_
  refine .first (g := 3) (b := ⟨546,54::bad ok len value::xs,m⟩)
    rfl (by simp; omega) ?_
  refine .first (g := 10) (b := ⟨destination ok len value,xs,m⟩)
    (branchOp i _) (by simp; omega) ?_
  exact .refl _

end FormalEVM.Stable.Transfer.Check

namespace FormalEVM.Stable.Transfer.Check
open World World.Execution
open V1.Position (accept)
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

theorem checked {ok : Nat} {xs : List Nat} {m : Bytes} {p : Process}
    (installed : image p = code) (frame : p.cpu = ⟨532,ok::xs,m⟩)
    (limit : xs.length ≤ 6) (size : 128 ≤ m.length) :
    Straight p 41 (next p 41
      ⟨destination ok p.returnData.length (EVM.read 32 m),xs,m⟩ p.journal) := by
  let q := next p 6 ⟨535,32::EVM.flag (ok = 0)::xs,m⟩ p.journal
  let r := next q 2 ⟨536,p.returnData.length::32::EVM.flag (ok = 0)::xs,m⟩ p.journal
  have pq : Straight p 6 q := Straight.plain (by
    rw [installed,frame]; exact status _ limit)
  have tag : opcode q = 0x3d := by
    change ((image p)[535]?.getD 0).toNat = 0x3d
    rw [installed]; rfl
  have qr : Straight q 2 r := Straight.single (step_returndatasize tag) (by decide)
    (by change xs.length+3 ≤ 1024; omega)
  have step : EVM.Path (image r) (Pure.input r.env) r.cpu 33
      ⟨destination ok p.returnData.length (EVM.read 32 m),xs,m⟩ := by
    rw [show image r = code from installed]
    exact response _ limit size
  have proof := (pq.trans qr).trans (Straight.plain step)
  simpa only [q,r,next,Nat.sub_sub] using proof

theorem accepted :
    destination 1 32 (EVM.read 32 (EVM.write 32 1)) = 547 := by
  unfold destination
  rw [ite_eq_left (accept.mpr ⟨by decide,by decide,by rw [EVM.read_write]⟩)]

theorem failed {len word : Nat} : destination 0 len word = 54 := by
  unfold destination
  rw [ite_eq_right (fun h => (accept.mp h).1 rfl)]

end FormalEVM.Stable.Transfer.Check
