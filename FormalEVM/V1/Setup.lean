import FormalEVM.V1.Order
import FormalEVM.V1.Prepare
import FormalEVM.World.StraightStorage

namespace FormalEVM.V1.Order
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 850000

variable {o : Order} {p : Process} {a : Outcome}

def headWords (p : Process) := EVM.write 32 0x23b872dd ++ EVM.write 32 p.env.sender.val

private theorem firstArgs (good : o.valid) :
    EVM.Path code (Pure.input p.env)
      ⟨o.lock+13,p.env.owner.val::o.stack,headWords p⟩ o.priceA (o.first p).gasFrame := by
  cases o with
  | seed =>
    simpa only [first,Site.gasFrame,Packet.memory,Packet.tail,List.append_assoc] using!
      Prepare.bodySeed (Pure.input p.env) p.env.sender.val p.env.owner.val
  | trade dx dy x y asset mode =>
    have path := Prepare.bodyTrade (Pure.input p.env) p.env.sender.val p.env.owner.val
      dx dy x y asset mode
    change asset = 30 ∨ asset = 40 at good
    rcases good with rfl|rfl <;>
      simpa only [first,Site.gasFrame,Packet.memory,Packet.tail,List.append_assoc] using! path

private theorem secondArgs (good : o.valid) :
    EVM.Path code (Pure.input p.env) (o.first p).doneFrame o.priceB (o.second p).gasFrame := by
  cases o with
  | seed =>
    simpa only [first,second,Site.doneFrame,Site.gasFrame,Packet.memory,Packet.tail,List.append_assoc]
      using! Prepare.otherSeed (Pure.input p.env) p.env.sender.val p.env.owner.val
        (Token.arg (Pure.input p.env) 4)
  | trade dx dy x y asset mode =>
    have path := Prepare.otherTrade (Pure.input p.env) p.env.sender.val p.env.owner.val
      dx dy x y asset mode
    change asset = 30 ∨ asset = 40 at good
    rcases good with rfl|rfl <;>
      simpa only [first,second,Site.doneFrame,Site.gasFrame,Packet.memory,Packet.tail,List.append_assoc] using! path

private theorem lockTag (installed : image p = code) (cpu : p.cpu = o.ready) : opcode p = 0x5d := by
  rw [opcode,installed,cpu]; cases o <;> rfl

theorem denied (installed : image p = code) (cpu : p.cpu = o.ready) (ro : p.env.readOnly = true) :
    Abort p :=
  Abort.exception (halt (step_tstore_static (lockTag installed cpu)
    (show p.cpu.stack = 0::1::o.stack by rw [cpu]; rfl) ro))

theorem setup (good : o.valid) (installed : image p = code)
    (cpu : p.cpu = o.ready) (rw : p.env.readOnly = false) :
    Straight p (100+22+2+o.priceA+2) ((o.first p).atCall (o.startA p)) := by
  let q := next p 100 ⟨o.lock+1,o.stack,[]⟩ (writeTransient p.journal p.env.owner 0 1)
  let r := next q 22 ⟨o.lock+12,o.stack,headWords p⟩ q.journal
  let t := next r 2 ⟨o.lock+13,p.env.owner.val::o.stack,headWords p⟩ r.journal
  let u := next t o.priceA (o.first p).gasFrame t.journal
  have limit : o.stack.length ≤ 6 := by cases o <;> simp [stack]
  have pq : Straight p 100 q := by
    have st := step_tstore (lockTag installed cpu)
      (show p.cpu.stack = 0::1::o.stack by rw [cpu]; rfl) rw
    rw [cpu] at st
    exact Straight.single st (by decide) (show o.stack.length ≤ 1024 by omega)
  have init : EVM.Storage.Plain (image q) (Pure.input q.env) (context q.journal q.env)
      q.cpu (project q.journal q.env.owner) 22 ⟨o.lock+12,o.stack,headWords p⟩
      (project q.journal q.env.owner) := by
    rw [show image q = code from installed]
    cases o with
    | seed => exact Prepare.initSeed _ _ _
    | trade dx dy x y asset mode => exact Prepare.initTrade _ _ _ dx dy x y asset mode
  have qr : Straight q 22 r := Straight.unchanged init
  have op : opcode r = 0x30 := by
    change ((image p)[o.lock+12]?.getD 0).toNat = 0x30
    rw [installed]; cases o <;> rfl
  have rt : Straight r 2 t := Straight.single (step_address op) (by decide)
    (by change o.stack.length+1 ≤ 1024; omega)
  have tu : Straight t o.priceA u := Straight.plain (by
    rw [show image t = code from installed]
    exact firstArgs (p := p) good)
  have gas := Site.gas (p := u) (c := o.first p) installed rfl (o.siteA p) (o.smallA p)
  have chain := ((((pq.trans qr).trans rt).trans tu).trans gas)
  simpa only [u,t,r,q,Site.atCall,startA,spend,next,Nat.sub_sub] using chain

theorem again (good : o.valid) (installed : image ((o.first p).after (o.startA p) a) = code) :
    Straight ((o.first p).after (o.startA p) a) (o.priceB+2)
      ((o.second p).atCall (o.startB p a)) := by
  let q := (o.first p).after (o.startA p) a
  let r := next q o.priceB (o.second p).gasFrame q.journal
  have qr : Straight q o.priceB r := Straight.plain (by
    rw [show image q = code from installed]
    exact secondArgs (p := p) good)
  have gas := Site.gas (p := r) (c := o.second p) installed rfl (o.siteB p) (o.smallB p)
  simpa only [r,q,Site.atCall,startB,spend,next,Nat.sub_sub] using qr.trans gas

end FormalEVM.V1.Order
