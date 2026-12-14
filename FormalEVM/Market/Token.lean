import FormalEVM.Market.Token.Paths
import FormalEVM.Market.Guards
import FormalEVM.World.GatedStorage
import FormalEVM.World.TransferReceipt

namespace FormalEVM.Market.Token
open World World.Execution Transfer
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

def start (r : Request) (ret : Nat) (tail : List Nat) (m : EVM.Bytes) : EVM.Frame :=
  match r with
  | .transfer to n => ⟨1369,n::to.val::ret::tail,m⟩
  | .transferFrom _ _ n => ⟨1395,n::ret::tail,m⟩

/-- The transferFrom arguments are CALLER and ADDRESS in the current frame. -/
def same (p : Process) : Request → Prop
  | .transfer .. => True
  | .transferFrom src dst _ => src = p.env.sender ∧ dst = p.env.owner

def setup : Request → Nat
  | .transfer .. => 49
  | .transferFrom .. => 51

def cost (p : Process) (r : Request) :=
  setup r + 7 + EVM.Storage.sloadCost ((project p.journal p.env.owner).warm 0)

def ready (p : Process) (token : Address) (r : Request) (ret : Nat) (tail : List Nat) : Process :=
  applyStorage p (cost p r) ⟨1427,token.val::0::0::r.size::0::32::ret::tail,r.bytes⟩
    ((project p.journal p.env.owner).touch 0)

variable {p : Process} {token : Address} {r : Request} {ret : Nat} {tail : List Nat} {m : EVM.Bytes}

private theorem unchanged {fee : Nat} {b : EVM.Frame}
    (h : EVM.Storage.Plain (image p) (Pure.input p.env) (context p.journal p.env)
      p.cpu (project p.journal p.env.owner) fee b (project p.journal p.env.owner)) :
    Gate.Linear p fee (next p fee b p.journal) := by
  simpa only [next,applyStorage,patch_project] using Gate.Linear.storage (p := p) h

theorem assemble (img : image p = code) (cpu : p.cpu = start r ret tail m)
    (mem : m.length = 64) (sender : same p r) (wide : tail.length ≤ 1016) :
    Gate.Linear p (setup r) (next p (setup r) ⟨1422,r.size::0::32::ret::tail,r.bytes⟩ p.journal) := by
  have room : (ret::tail).length ≤ 1017 := by simp; omega
  cases r with
  | transfer to n =>
    apply unchanged
    rw [img,cpu]
    exact payout to n mem room
  | transferFrom src dst n =>
    obtain ⟨rfl,rfl⟩ := sender
    let x := Memory.middle m p.env.sender.val n
    let q := next p 35 ⟨1413,ret::tail,x⟩ p.journal
    let u := next q 2 ⟨1414,p.env.owner.val::ret::tail,x⟩ q.journal
    have pre : Gate.Linear p 35 q := by
      apply unchanged
      rw [img,cpu]
      exact collectHead n mem room
    have op : opcode q = 0x30 := by
      rw [opcode,show image q = code from img]
      exact (show (code[1413]?.getD 0).toNat = 0x30 by decide +kernel)
    have mid : Gate.Linear q 2 u :=
      Gate.Linear.step (step_address op) (by decide) (by simp; omega)
    let request := Request.transferFrom p.env.sender p.env.owner n
    have post : Gate.Linear u 14
        (next u 14 ⟨1422,100::0::32::ret::tail,request.bytes⟩ u.journal) := by
      apply unchanged
      rw [show image u = code from img]
      exact collectTail p.env.sender p.env.owner n room
    simpa only [q,u,next,Nat.sub_sub] using! (pre.trans mid).trans post

/-- Both token payment paths leave the saved continuation and every live
    value below it intact. The path includes the exact warm/cold SLOAD. -/
theorem prepared (img : image p = code) (cpu : p.cpu = start r ret tail m)
    (mem : m.length = 64) (fit : r.amount < 2^256)
    (slot : (project p.journal p.env.owner).current 0 = token.val)
    (sender : same p r) (wide : tail.length ≤ 1016) :
    Gate.Linear p (cost p r) (ready p token r ret tail) ∧
      Transfer.Site (ready p token r ret tail) token r (ret::tail) := by
  have width : (ret::tail).length ≤ 1017 := by simp; omega
  constructor
  · let q := next p (setup r) ⟨1422,r.size::0::32::ret::tail,r.bytes⟩ p.journal
    let s := project p.journal p.env.owner
    have run : EVM.Storage.Plain (image q) (Pure.input q.env) (context q.journal q.env)
        q.cpu (project q.journal q.env.owner) (7 + EVM.Storage.sloadCost (s.warm 0))
        ⟨1427,token.val::0::0::r.size::0::32::ret::tail,r.bytes⟩ (s.touch 0) := by
      rw [show image q = code from img,← slot]
      exact perform r width
    simpa only [q,s,ready,cost,applyStorage,next,Nat.sub_sub,Nat.add_assoc] using
      (assemble img cpu mem sender wide).trans (Gate.Linear.storage (p := q) run)
  · have eq : image (ready p token r ret tail) = code := img
    have pc : (ready p token r ret tail).cpu.pc = 1427 := rfl
    refine ⟨?_,?_,rfl,⟨[],(List.append_nil _).symm⟩,width,fit⟩
    · rw [opcode,eq,pc]
      decide +kernel
    · rw [eq,pc]
      decide +kernel

end FormalEVM.Market.Token
