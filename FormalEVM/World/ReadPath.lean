import FormalEVM.World.Gate
import FormalEVM.Proof.MemOps

/-! A cut point for local calculations with read-only access to the current
    frame. Unlike an EVM.Path, this can depend on CALLER, TIMESTAMP, ADDRESS
    and SELFBALANCE. No gas, stack shape or program counter is assumed for
    the process from which the read-only context is taken. -/
namespace FormalEVM.World.Execution
open EVM

structure Snapshot where
  input : Input
  caller : Nat
  owner : Nat
  time : Nat
  balance : Nat

def snapshot (p : Process) : Snapshot :=
  ⟨Pure.input p.env,p.env.sender.val,p.env.owner.val,p.journal.ledger.state.timestamp.val,
    p.journal.ledger.balance p.env.owner⟩

def ReadPath (c : Bytes) (d : Snapshot) (a : EVM.Frame) (g : Nat) (b : EVM.Frame) : Prop :=
  ∀ p : Process, image p = c → snapshot p = d → p.cpu = a →
    Gate.Linear p g (next p g b p.journal)

namespace ReadPath
variable {c : Bytes} {d : Snapshot} {a b z : EVM.Frame} {g h cost : Nat}
  {pc ret cond off x : Nat} {xs : List Nat} {m : Bytes}

theorem refl (a : EVM.Frame) : ReadPath c d a 0 a := by
  intro p _ _ cpu
  rw [← cpu]
  exact Gate.Linear.pure (.refl _)

theorem trans (ha : ReadPath c d a g b) (hb : ReadPath c d b h z) :
    ReadPath c d a (g+h) z := by
  intro p img snap cpu
  have left := ha p img snap cpu
  have right := hb (next p g b p.journal) img snap rfl
  simpa only [next,Nat.sub_sub] using left.trans right

theorem first (ha : ReadPath c d a g b) (bound : g ≤ cost)
    (hb : ReadPath c d b (cost-g) z) : ReadPath c d a cost z := by
  have both := ha.trans hb
  rwa [Nat.add_sub_of_le bound] at both

theorem pure (p : EVM.Path c d.input a g b) : ReadPath c d a g b := by
  intro q img snap cpu
  apply Gate.Linear.pure
  rw [img,cpu,show Pure.input q.env = d.input from congrArg Snapshot.input snap]
  exact p

theorem one (h : EVM.step c d.input a = .next g b)
    (bound : 0 < g ∧ b.stack.length ≤ 1024) : ReadPath c d a g b :=
  pure (.cons h bound (.refl _))

theorem caller (op : (c[pc]?.getD 0).toNat = 0x33) (room : xs.length < 1024) :
    ReadPath c d ⟨pc,xs,m⟩ 2 ⟨pc+1,d.caller::xs,m⟩ := by
  intro p img snap cpu
  subst d c
  have h : Storage.step (image p) (Pure.input p.env) (context p.journal p.env) p.cpu
      (project p.journal p.env.owner) =
      .next 2 0 ⟨pc+1,p.env.sender.val::xs,m⟩ (project p.journal p.env.owner) := by
    rw [cpu]; simp only [Storage.step,EVM.step,op]; rfl
  have step := step_local (p:=p) rfl h
  rw [patch_project] at step
  exact Gate.Linear.step step (by decide) (by simp; omega)

theorem address (op : (c[pc]?.getD 0).toNat = 0x30) (room : xs.length < 1024) :
    ReadPath c d ⟨pc,xs,m⟩ 2 ⟨pc+1,d.owner::xs,m⟩ := by
  intro p img snap cpu
  subst d
  have h := step_address (p:=p) (by rw [opcode,img,cpu]; exact op)
  rw [cpu] at h
  exact Gate.Linear.step h (by decide) (by simp; omega)

theorem timestamp (op : (c[pc]?.getD 0).toNat = 0x42) (room : xs.length < 1024) :
    ReadPath c d ⟨pc,xs,m⟩ 2 ⟨pc+1,d.time::xs,m⟩ := by
  intro p img snap cpu
  subst d
  have h := step_timestamp (p:=p) (by rw [opcode,img,cpu]; exact op)
  rw [cpu] at h
  exact Gate.Linear.step h (by decide) (by simp; omega)

theorem selfbalance (op : (c[pc]?.getD 0).toNat = 0x47) (room : xs.length < 1024) :
    ReadPath c d ⟨pc,xs,m⟩ 5 ⟨pc+1,d.balance::xs,m⟩ := by
  intro p img snap cpu
  subst d
  have h := step_selfbalance (p:=p) (by rw [opcode,img,cpu]; exact op)
  rw [cpu] at h
  exact Gate.Linear.step h (by decide) (by simp; omega)

theorem load (op : (c[pc]?.getD 0).toNat = 0x51) (fits : off + 32 ≤ m.length)
    (known : EVM.read 32 (m.drop off) = x) (room : xs.length < 1024) :
    ReadPath c d ⟨pc,off::xs,m⟩ 3 ⟨pc+1,x::xs,m⟩ :=
  one (loadPaid op fits known) (by simp; omega)

theorem jump (op : (c[pc]?.getD 0).toNat = 0x56)
    (valid : ret ∈ jumpdests c) (room : xs.length ≤ 1024) :
    ReadPath c d ⟨pc,ret::xs,m⟩ 8 ⟨ret,xs,m⟩ :=
  one (by simp only [EVM.step,op,ite_eq_left valid]) ⟨by decide,room⟩

theorem branch (op : (c[pc]?.getD 0).toNat = 0x57)
    (valid : ret ∈ jumpdests c) (room : xs.length ≤ 1024) :
    ReadPath c d ⟨pc,ret::cond::xs,m⟩ 10 ⟨if cond = 0 then pc+1 else ret,xs,m⟩ :=
  one (Proof.Steps.conditional op valid) ⟨by decide,room⟩

end ReadPath
end FormalEVM.World.Execution
