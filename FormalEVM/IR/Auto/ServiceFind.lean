import FormalEVM.Market.FindReturn
import FormalEVM.World.GateSites
import FormalEVM.IR.GatedBucket

/-! Relocatable factory lookup. The caller supplies the actual factory slot
    value and a return address. The only fact assumed about a successful
    response is the ABI decoding performed by this bytecode. -/
namespace FormalEVM.IR.Auto.ServiceFind
open World World.Execution Exchange Market
set_option maxHeartbeats 650000

def reply (c : Bytes) (gas reject : Nat) :=
  Region.sees c (gas+2) [.op 0x15,.lit 1 32,.op 0x3d,.op 0x10,.op 0x17,
    .lit 1 reject,.op 0x57,.op 0x5f,.op 0x51,.op 0x80,.lit 1 160,.op 0x1c,
    .lit 1 reject,.op 0x57,.op 0x90,.op 0x56]

def check (c : Bytes) (reject start gas input output : Nat) : Bool :=
  Find.encoding c start &&
  decide (gas = start+26 ∧ (c[gas]?.getD 0).toNat = 0x5a ∧ c[gas+1]? = some 0xfa) &&
  reply c gas reject &&
  decide (start ∈ EVM.jumpdests c ∧ input ∈ EVM.jumpdests c ∧ output ∈ EVM.jumpdests c)

structure Certificate (code : Bytes) (reject start gas input output : Nat) : Prop where
  gate : Gate.Installed code reject
  actual : check code reject start gas input output = true

variable {code : Bytes} {reject start gas input output : Nat}
  {p : Process} {asset target : Address} {ret : Nat} {xs : List Nat}

theorem Certificate.destinations (h : Certificate code reject start gas input output) :
    start ∈ EVM.jumpdests code ∧ input ∈ EVM.jumpdests code ∧ output ∈ EVM.jumpdests code := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h.actual).2

theorem Certificate.checked (h : Certificate code reject start gas input output)
    (img : image p = code) (here : p.cpu.pc = start) (stack : p.cpu.stack = asset.val::ret::xs)
    (factory : (project p.journal p.env.owner).current Find.slot = target.val)
    (width : xs.length ≤ 1017) (valid : ret ∈ EVM.jumpdests code) (j : State) :
    eval j p = if p.env.gas < Find.fee p then some ⟨j,.exception,0,p.observations⟩
      else Find.invoke j (Find.readyAt gas p asset ret xs) target asset ret xs := by
  have ok := h.actual
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨enc,rfl,op,call⟩,out⟩,_⟩ := ok
  simp only [reply,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at out
  obtain ⟨a,⟨b,c⟩,d,e,f,⟨g,i⟩,k,l,m,n,⟨o,q⟩,r,⟨s,t⟩,u,swap,jump,_⟩ := out
  have path : Gate.Linear p (Find.fee p) (Find.readyAt (start+26) p asset ret xs) := by
    apply Gate.Linear.storage
    rw [img,show p.cpu = ⟨start,asset.val::ret::xs,p.cpu.memory⟩ by rw [←here,←stack]]
    exact Find.encodeAt enc _ _ _ _ asset _ (by simp;omega)
  exact Find.checkedAt (reject := reject) img path (Find.siteAt op call img factory width)
    ⟨a,b,c,d,e,f,g,i,k,l,m,n,o,q,r,s,t,u,h.gate.gate.valid,h.gate.deny.label,
      h.gate.deny.offset,h.gate.deny.size,h.gate.deny.revert⟩ swap jump width valid j

def finish (p : Process) (gas : Nat) (target asset : Address) (ret : Nat) (xs : List Nat)
    (a : Outcome) :=
  StaticRead.finish (Find.readyAt gas p asset ret xs) target (Factory.query asset) (ret::xs) a

def back (p : Process) (gas : Nat) (target asset : Address) (ret : Nat) (xs : List Nat)
    (a : Outcome) (peer : Nat) :=
  Gate.back (finish p gas target asset ret xs a) ret (peer::xs) 65

theorem readyLedger (p : Process) (gas : Nat) (asset : Address) (ret : Nat) (xs : List Nat) :
    (Find.readyAt gas p asset ret xs).journal.ledger = p.journal.ledger :=
  by
    have h := congrArg Calls.Journal.ledger (patch_project p.journal p.env.owner)
    exact h

variable {a : Outcome} {peer : Nat}

/-- The first saved word is the recipient. A clean address can still be
    zero or the exchange itself. Those checks belong to the route. -/
theorem Certificate.route (h : Certificate code reject start gas input output)
    (img : image p = code) (here : p.cpu.pc = start) {recipient : Nat}
    (stack : p.cpu.stack = asset.val::ret::recipient::xs)
    (factory : (project p.journal p.env.owner).current Find.slot = target.val)
    (width : xs.length ≤ 1016) (valid : ret = input ∨ ret = output)
    (paid : Find.fee p ≤ p.env.gas) (depth : p.journal.depth+1 ≤ 1024)
    (access : let q := Find.readyAt gas p asset ret (recipient::xs)
      StaticRead.fee q target ≤ q.env.gas)
    (ran : let q := Find.readyAt gas p asset ret (recipient::xs)
      run (StaticRead.entry q target) (StaticRead.child q target (Factory.query asset)) = some a)
    (ok : StaticRead.answer a.exit = some peer)
    (left : 65 ≤ (finish p gas target asset ret (recipient::xs) a).env.gas) (j : State) :
    let q := Find.readyAt gas p asset ret (recipient::xs)
    let t := back p gas target asset ret (recipient::xs) a peer
    eval j p = eval j t ∧ peer < 2^160 ∧
    t.cpu = ⟨ret,peer::recipient::xs,StaticRead.memory q a.exit⟩ ∧
    t.journal.ledger = p.journal.ledger ∧
    t.cpu.memory.length = 32 * EVM.words (Find.payload asset p.cpu.memory).length := by
  intro q t
  have dest : ret ∈ EVM.jumpdests code := by
    rcases valid with rfl|rfl
    · exact h.destinations.2.1
    · exact h.destinations.2.2
  refine ⟨?_,StaticRead.clean ok,rfl,(StaticRead.ledger ran (ret::recipient::xs)).trans
    (readyLedger p gas asset ret (recipient::xs)),?_⟩
  · rw [h.checked img here stack factory (by simp;omega) dest,ite_eq_right (Nat.not_lt.mpr paid)]
    have safe : ¬((Find.readyAt gas p asset ret (recipient::xs)).journal.depth+1 > 1024) :=
      Nat.not_lt.mpr depth
    simp only [Find.invoke,ite_eq_right (Nat.not_lt.mpr access),ite_eq_right safe,
      ran,Option.bind,Find.settle,Gate.settle,ok,↓reduceIte]
    exact ite_eq_right (Nat.not_lt.mpr left)
  · change (StaticRead.memory q a.exit).length = _
    have room : 32 ≤ q.cpu.memory.length := by
      simp only [q,Find.readyAt_memory,Find.payload,List.length_append,Factory.length]
      omega
    exact StaticRead.memory_length room _

/-- Callback coverage applies even to failed and malformed replies. -/
theorem Certificate.blocked (h : Certificate code reject start gas input output)
    (img : image p = code) (owner : p.env.codeAt = p.env.owner)
    (busy : Gate.locked p.journal p.env.owner)
    (ran : let q := Find.readyAt gas p asset ret xs
      run (StaticRead.entry q target) (StaticRead.child q target (Factory.query asset)) = some a) :
    let q := Find.readyAt gas p asset ret xs
    Gate.Covered p.env.owner (StaticRead.entry q target) (StaticRead.child q target (Factory.query asset)) a := by
  intro q
  have same : (StaticRead.entry q target).ledger = p.journal.ledger := readyLedger p gas asset ret xs
  have held : Gate.locked (StaticRead.entry q target) p.env.owner := by
    unfold Gate.locked; rw [same]; exact busy
  exact Gate.covered (d:=reject) (by
    rw [same,←owner]; change Gate.Installed (image p) reject; rw [img]; exact h.gate) held (fun u => u) ran

end FormalEVM.IR.Auto.ServiceFind
