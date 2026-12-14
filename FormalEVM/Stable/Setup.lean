import FormalEVM.Stable.Paid
import FormalEVM.Stable.SeedPackets
import FormalEVM.Stable.SwapPackets
import FormalEVM.World.StraightStorage

namespace FormalEVM.Stable.Batch
open World World.Execution
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {p q : Process} {src dst : Address} {m : Bytes} {dy : Nat}
variable {t : Transfer} {cost g pc : Nat}

def Prepared (p : Process) (cost : Nat) (t : Transfer) : Prop :=
  Straight p cost (t.atCall (V1.spend p cost))

private theorem introCall (v : t.Valid) (installed : image p = code)
    (head : EVM.Storage.Plain code (Pure.input p.env) (context p.journal p.env)
      p.cpu (project p.journal p.env.owner) g ⟨pc,[],m⟩ (project p.journal p.env.owner))
    (addr : (code[pc]?.getD 0).toNat = 0x30)
    (body : EVM.Path code (Pure.input p.env) ⟨pc+1,[p.env.owner.val],m⟩ cost t.start) :
    Prepared p (g+2+cost+3) t := by
  let r := next p g ⟨pc,[],m⟩ p.journal
  let u := next r 2 ⟨pc+1,[p.env.owner.val],m⟩ r.journal
  let w := next u cost t.start u.journal
  rw [←installed] at head
  have pr : Straight p g r := Straight.unchanged head
  have op : opcode r = 0x30 := by
    change ((image p)[pc]?.getD 0).toNat = 0x30
    rw [installed]; exact addr
  have ru : Straight r 2 u := Straight.single (step_address op) (by decide)
    (by change 1 ≤ 1024; decide)
  have uw : Straight u cost w := Straight.plain (by
    rw [show image u = code from installed]
    exact body)
  have gas := v.gas (p := w) installed rfl
  simpa only [Prepared,w,u,r,Transfer.atCall,V1.spend,next,Nat.sub_sub] using
    ((pr.trans ru).trans uw).trans gas

private theorem nextCall (v : t.Valid) (installed : image q = code)
    (body : EVM.Path code (Pure.input q.env) q.cpu cost t.start) : Prepared q (cost+3) t := by
  let r := next q cost t.start q.journal
  have qr : Straight q cost r := Straight.plain (by rw [installed]; exact body)
  have gas := v.gas (p := r) installed rfl
  simpa only [Prepared,r,Transfer.atCall,V1.spend,next,Nat.sub_sub] using qr.trans gas

theorem prepA (installed : image p = code) (bound : fits (Pure.input p.env)) :
    Prepared (seedStart p) 92 (a p) := by
  refine introCall (pc := 369) (g := 22) (cost := 65) va installed (headSeed _ _ _) rfl ?_
  simpa only [a,seedA,pull,Transfer.start,Transfer.memory,V1.Packet.memory,
    V1.Packet.tail,n,V1.Packet.w2,V1.Packet.w3,↓reduceIte,List.append_nil,List.append_assoc] using!
    bodySeed (Pure.input p.env) p.env.sender.val p.env.owner.val bound

theorem prepB (installed : image q = code) (cpu : q.cpu = (a p).done)
    (env : q.env = {p.env with gas := q.env.gas}) : Prepared q 54 (b p) := by
  refine nextCall (cost := 51) vb installed ?_
  rw [cpu,env]
  simpa only [a,b,seedA,seedB,pull,Transfer.start,Transfer.done,Transfer.memory,
    V1.Packet.memory,V1.Packet.tail,n,V1.Packet.w2,V1.Packet.w3,↓reduceIte,List.append_nil,List.append_assoc] using!
    bodyB (Pure.input p.env) p.env.sender.val p.env.owner.val

theorem prepC (installed : image q = code) (cpu : q.cpu = (b p).done)
    (env : q.env = {p.env with gas := q.env.gas}) : Prepared q 42 (c p) := by
  refine nextCall (cost := 39) vc installed ?_
  rw [cpu,env]
  simpa only [b,c,seedB,seedC,pull,Transfer.start,Transfer.done,Transfer.memory,
    V1.Packet.memory,V1.Packet.tail,n,V1.Packet.w2,V1.Packet.w3,↓reduceIte,List.append_nil,List.append_assoc] using!
    bodyC (Pure.input p.env) p.env.sender.val p.env.owner.val

theorem prepDebit (installed : image p = code) (scratch : Scratch src dst dy m) :
    Prepared (locked p 1133 m) 72 (debit p src m) := by
  refine introCall (pc := 1145) (g := 16) (cost := 51) (vin scratch.aligned)
    installed (headSwap _ _ _ m scratch.size) rfl ?_
  simpa only [debit,collect,pull,Transfer.start,Transfer.memory,V1.Packet.memory,
    V1.Packet.tail,List.append_assoc] using!
    bodySwap (Pure.input p.env) p.env.sender.val p.env.owner.val src.val m scratch.size scratch.input

theorem prepCredit (installed : image q = code) (cpu : q.cpu = (debit p src m).done)
    (env : q.env = {p.env with gas := q.env.gas}) (scratch : Scratch src dst dy m) :
    Prepared q 57 (credit p dst dy m) := by
  refine nextCall (cost := 54) (vout scratch.aligned) installed ?_
  rw [cpu,env]
  simpa only [debit,credit,collect,send,pull,Transfer.start,Transfer.done,Transfer.memory,
    V1.Packet.memory,V1.Packet.tail,List.append_assoc] using!
    bodyPay (Pure.input p.env) p.env.sender.val p.env.owner.val dst.val dy m scratch.size
      scratch.output scratch.amount

end FormalEVM.Stable.Batch
