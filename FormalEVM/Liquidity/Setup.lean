import FormalEVM.Liquidity.Order
import FormalEVM.Liquidity.Prepare
import FormalEVM.World.StraightStorage

namespace FormalEVM.Liquidity.Order
open World World.Execution World.Calls
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {o : Order} {p : Process} {a : Outcome}

def headWords (p : Process) := EVM.write 32 0x23b872dd ++ EVM.write 32 p.env.sender.val

def incoming : Order → Bool
  | .remove .. => false
  | _ => true

def headerCost : Order → Nat
  | .seed => 40
  | .provide .. => 41
  | _ => 37

def prefixCost : Order → Nat
  | .provide .. => 25
  | _ => 22

def addressPC (o : Order) := o.lock + (match o with | .provide .. => 13 | _ => 12)

def saved (o : Order) := match o with
  | .provide .. => 0x23b872dd :: o.stack
  | _ => o.stack

def opened (o : Order) (p : Process) :=
  next p 100 ⟨o.lock+1,o.stack,[]⟩ (writeTransient p.journal p.env.owner 0 1)

private theorem firstArgs (good : o.valid) (pulling : o.incoming = true)
    (i : EVM.Input) (e : EVM.Storage.Env) (s : EVM.Storage.State)
    (input : i = Pure.input p.env) :
    EVM.Storage.Plain code i e
      ⟨o.addressPC+1,p.env.owner.val::o.saved,headWords p⟩ s o.headerCost (o.first p).gasFrame s := by
  subst i
  cases o with
  | remove => contradiction
  | seed =>
    simpa only [first,Site.gasFrame,Packet.memory,Packet.tail,headWords,List.append_assoc] using!
      Prepare.bodySeed (Pure.input p.env) e s p.env.owner.val p.env.sender.val
  | provide a b packed shares =>
    simpa only [first,Site.gasFrame,Packet.memory,Packet.tail,headWords,List.append_assoc] using!
      Prepare.bodyProvide (Pure.input p.env) e s p.env.owner.val b a packed shares p.env.sender.val
  | trade dx dy x y asset mode =>
    have path := Prepare.bodyTrade (Pure.input p.env) e s p.env.owner.val dx dy x y asset mode p.env.sender.val
    change asset = 30 ∨ asset = 40 at good
    rcases good with rfl|rfl <;>
      simpa only [first,Site.gasFrame,Packet.memory,Packet.tail,headWords,List.append_assoc] using! path

private theorem secondArgs (good : o.valid) (e : EVM.Storage.Env) (s : EVM.Storage.State) :
    EVM.Storage.Plain code (Pure.input p.env) e (o.first p).doneFrame s o.priceB (o.second p).gasFrame s := by
  cases o with
  | seed =>
    simpa only [first,second,Site.doneFrame,Site.gasFrame,Packet.memory,Packet.tail,List.append_assoc,
      Prepare.selector830] using! Prepare.otherSeed (Pure.input p.env) e s p.env.sender.val p.env.owner.val
        (Token.arg (Pure.input p.env) 4)
  | provide a b packed shares =>
    simpa only [first,second,Site.doneFrame,Site.gasFrame,Packet.memory,Packet.tail,List.append_assoc] using! Prepare.otherProvide (Pure.input p.env) e s b a packed shares
        p.env.sender.val p.env.owner.val
  | remove a b packed shares lp =>
    simpa only [first,second,Site.doneFrame,Site.gasFrame,Packet.memory,Packet.tail,
      Packet.short,send,Bool.not_false,Bool.true_and,↓reduceIte,List.append_nil,List.append_assoc] using! Prepare.otherRemove (Pure.input p.env) e s b a packed shares lp
        p.env.sender.val
  | trade dx dy x y asset mode =>
    have path := Prepare.otherTrade (Pure.input p.env) e s dx dy x y asset mode p.env.sender.val p.env.owner.val
    change asset = 30 ∨ asset = 40 at good
    rcases good with rfl|rfl <;>
      simpa only [first,second,Site.doneFrame,Site.gasFrame,Packet.memory,Packet.tail,
        Prepare.selector649,List.append_assoc] using! path

private theorem lockTag (installed : image p = code) (cpu : p.cpu = o.ready) : opcode p = 0x5d := by
  rw [opcode,installed,cpu]; cases o <;> rfl

theorem denied (installed : image p = code) (cpu : p.cpu = o.ready) (ro : p.env.readOnly = true) :
    Abort p :=
  Abort.exception (halt (step_tstore_static (lockTag installed cpu)
    (show p.cpu.stack = 0::1::o.stack by rw [cpu]; rfl) ro))

private theorem assemble (good : o.valid) (installed : image p = code) :
    let q := o.opened p
    Straight q o.priceA (next q o.priceA (o.first p).gasFrame q.journal) := by
  let q := o.opened p
  have limit : o.saved.length ≤ 6 := by cases o <;> simp [saved,stack]
  by_cases pulling : o.incoming = true
  · let r := next q o.prefixCost ⟨o.addressPC,o.saved,headWords p⟩ q.journal
    let t := next r 2 ⟨o.addressPC+1,p.env.owner.val::o.saved,headWords p⟩ r.journal
    have qr : Straight q o.prefixCost r := by
      refine Straight.unchanged ?_
      rw [show image q = code from installed]
      cases o with
      | seed =>
        simpa only [Prepare.selector782] using! Prepare.initSeed
          (Pure.input q.env) (context q.journal q.env) (project q.journal q.env.owner)
      | trade dx dy x y asset mode =>
        simpa only [Prepare.selector604] using!
          Prepare.initTrade (Pure.input q.env) (context q.journal q.env) (project q.journal q.env.owner)
            dx dy x y asset mode
      | provide a b packed shares =>
        simpa only [Prepare.selector1046] using!
          Prepare.initProvide (Pure.input q.env) (context q.journal q.env) (project q.journal q.env.owner)
            b a packed shares
      | remove => contradiction
    have op : opcode r = 0x30 := by
      change ((image p)[o.addressPC]?.getD 0).toNat = 0x30
      rw [installed]; cases o <;> first | rfl | contradiction
    have rt : Straight r 2 t := Straight.single (step_address op) (by decide)
      (by change o.saved.length+1 ≤ 1024; omega)
    have tu : Straight t o.headerCost (next t o.headerCost (o.first p).gasFrame t.journal) := by
      apply Straight.unchanged
      rw [show image t = code from installed]
      exact firstArgs (p := p) good pulling _ _ _ rfl
    have cost : o.priceA = o.prefixCost+2+o.headerCost := by cases o <;> first | rfl | contradiction
    simpa only [cost,t,r,next,Nat.sub_sub] using (qr.trans rt).trans tu
  · apply Straight.unchanged
    rw [show image (o.opened p) = code from installed]
    cases o with
    | seed | trade | provide => contradiction
    | remove a b packed shares lp =>
      have prep := Prepare.sendRemove (Pure.input p.env) (context q.journal q.env)
          (project q.journal q.env.owner) b a packed shares lp
      rw [Prepare.selector1299] at prep
      have body := Prepare.bodyRemove (Pure.input p.env) (context q.journal q.env)
          (project q.journal q.env.owner) b a packed shares lp p.env.sender.val
      simpa only [first,Site.gasFrame,Packet.memory,Packet.tail,Packet.short,send,Bool.not_false,
        Bool.true_and,↓reduceIte,List.append_nil,List.append_assoc] using! EVM.Storage.join prep body

theorem setup (good : o.valid) (installed : image p = code)
    (cpu : p.cpu = o.ready) (rw : p.env.readOnly = false) :
    Straight p (100+o.priceA+2) ((o.first p).atCall (o.startA p)) := by
  let q := o.opened p
  let u := next q o.priceA (o.first p).gasFrame q.journal
  have limit : o.stack.length ≤ 6 := by cases o <;> simp [stack]
  have pq : Straight p 100 q := by
    have st := step_tstore (lockTag installed cpu)
      (show p.cpu.stack = 0::1::o.stack by rw [cpu]; rfl) rw
    rw [cpu] at st
    exact Straight.single st (by decide) (show o.stack.length ≤ 1024 by omega)
  have gas := Site.gas (p := u) (c := o.first p) installed rfl (o.siteA p) (o.smallA p)
  have chain := (pq.trans (assemble good installed)).trans gas
  simpa only [u,q,opened,Site.atCall,startA,spend,next,Nat.sub_sub] using chain

theorem again (good : o.valid) (installed : image ((o.first p).after (o.startA p) a) = code) :
    Straight ((o.first p).after (o.startA p) a) (o.priceB+2)
      ((o.second p).atCall (o.startB p a)) := by
  let q := (o.first p).after (o.startA p) a
  let r := next q o.priceB (o.second p).gasFrame q.journal
  have qr : Straight q o.priceB r := Straight.unchanged (by
    rw [show image q = code from installed]
    exact secondArgs (p := p) good _ _)
  have gas := Site.gas (p := r) (c := o.second p) installed rfl (o.siteB p) (o.smallB p)
  simpa only [r,q,Site.atCall,startB,spend,next,Nat.sub_sub] using qr.trans gas

end FormalEVM.Liquidity.Order
