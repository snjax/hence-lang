import Hence.IR.Region.Steps
import Hence.IR.Region.Entry
import Hence.Proof.Account.Proxy.Route
import Hence.Proof.Blocks

namespace Hence.Proof.Account.Proxy
open Steps
open World World.Calls World.Execution
set_option maxRecDepth 3200
set_option maxHeartbeats 160000

def copyFee (xs : Bytes) := 3 + 3 * EVM.words xs.length + EVM.expand [] 0 xs.length

def prepareFee (j : State) (f : Frame) :=
  36 + copyFee f.data + (14 + EVM.Storage.sloadCost (j.warmSlot f.owner tag) + 14) + 2

def localState (j : State) (f : Frame) := (project j f.owner).touch tag

/-! Both copy strategies meet at [length,0,width]. Before CALLDATACOPY and
    after it, the two pure ranges can be checked independently at any PC.
    The journal reads the original calldata throughout. -/
namespace Prepare
open IR Region

def entry (j : State) (f : Frame) (base : Nat) : Process :=
  {env := f, cpu := ⟨base,[],[]⟩, journal := j}

def result (d : Config) (j : State) (f : Frame) (pc cost : Nat) (data : Bytes) : Process :=
  let left := f.gas - cost
  let st := localState j f
  { env := {f with gas := left}, journal := patch j f.owner st
    cpu := ⟨pc,[left,d.word (st.current tag),0,data.length,0,d.width],data⟩ }

def charge (j : State) (f : Frame) (data : Bytes) (pre post : Nat) :=
  pre + copyFee data + (post + 7 + EVM.Storage.sloadCost (j.warmSlot f.owner tag) + 14) + 2

def tail (d : Config) (c : Bytes) (pc : Nat) :=
  sees c pc [.op 0x5f,.op 0x5f,.op 0x19,.op 0x54,.lit 20 d.delta,.op 2,
    .lit 20 d.first.val,.op 1,.op 0x5a,.op 0xf4]

variable {d : Config} {j : State} {f : Frame} {pc base mark : Nat} {c data : Bytes}
  {stk : List Nat} {pre post : Nat}

private theorem copied (p : Process)
    (cpu : p.cpu = ⟨pc,0::0::data.length::stk,[]⟩) (op : ((image p)[pc]?.getD 0).toNat = 0x37)
    (src : EVM.slice p.env.data 0 data.length = data) (room : stk.length ≤ 1024) :
    Straight p (copyFee data) (next p (copyFee data) ⟨pc+1,stk,data⟩ p.journal) := by
  have stepCopy : step p = copy p p.env.data 0 0 data.length stk := by
    rw [step,EVM.Storage.step,EVM.step,cpu]
    dsimp only
    rw [op]
    change extra p = _
    rw [extra,cpu]
    dsimp only
    rw [op]
    rfl
  apply Straight.single _ (by unfold copyFee; omega) room
  have put : EVM.put [] 0 data = data := by simp [EVM.put,EVM.slice]
  simp only [stepCopy,copy,cpu,Bool.false_eq_true,↓reduceIte,src,put]
  unfold copyFee
  split
  next low => rw [Execution.advance,ite_eq_left (.inl low)]
  next => rfl

private theorem addressPath (ok : tail d c pc = true) (i : EVM.Input)
    (e : EVM.Storage.Env) (st : EVM.Storage.State) (data : Bytes) :
    EVM.Storage.Plain c i e ⟨pc,[data.length,0,d.width],data⟩ st
      (7 + EVM.Storage.sloadCost (st.warm tag) + 14)
      ⟨pc+48,[d.word (st.current tag),0,data.length,0,d.width],data⟩ (st.touch tag) := by
  simp only [tail,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨z,z',inv,ld,⟨p,a⟩,mul,⟨q,b⟩,add,_⟩ := ok
  have begin : EVM.Storage.Plain c i e ⟨pc,[data.length,0,d.width],data⟩ st 7
      ⟨pc+3,[tag,0,data.length,0,d.width],data⟩ st := by
    refine EVM.Storage.first (EVM.Storage.step_next (Entry.op5f z)) (by simp) ?_
    refine EVM.Storage.first (EVM.Storage.step_next (Entry.op5f z')) (by simp) ?_
    exact EVM.Storage.one (Region.op19 inv) (by simp)
  refine EVM.Storage.join (EVM.Storage.join begin (EVM.Storage.loadStep ld (by simp))) ?_
  refine EVM.Storage.first (EVM.Storage.step_next (push20 p a)) (by simp) ?_
  refine EVM.Storage.first (Region.op02 mul) (by simp) ?_
  refine EVM.Storage.first (EVM.Storage.step_next (push20 q b)) (by simp) ?_
  exact EVM.Storage.one (Region.op01 add) (by simp)

theorem assemble (loaded : j.ledger.code f.codeAt = c)
    (args : EVM.Path c (Pure.input f) ⟨base,[],[]⟩ pre ⟨pc,0::0::data.length::stk,[]⟩)
    (op : (c[pc]?.getD 0).toNat = 0x37)
    (src : EVM.slice f.data 0 data.length = data) (room : stk.length ≤ 1024)
    (ready : EVM.Path c (Pure.input f) ⟨pc+1,stk,data⟩ post ⟨mark,[data.length,0,d.width],data⟩)
    (ok : tail d c mark = true) :
    Straight (entry j f base) (charge j f data pre post)
      (result d j f (mark+49) (charge j f data pre post) data) := by
  subst c
  let p := next (entry j f base) pre ⟨pc,0::0::data.length::stk,[]⟩ j
  have left := (Straight.plain (p := entry j f base) args).trans (copied p rfl op src room)
  let q := next p (copyFee data) ⟨pc+1,stk,data⟩ j
  have addr := addressPath ok (Pure.input f) (Execution.context j f) (project j f.owner) data
  have mid := left.trans (Straight.storage (p := q) (EVM.Storage.join (EVM.Storage.Path.ofPure ready) addr))
  let r := applyStorage q (post + (7 + EVM.Storage.sloadCost (j.warmSlot f.owner tag) + 14))
    ⟨mark+48,[d.word ((project j f.owner).current tag),0,data.length,0,d.width],data⟩ (localState j f)
  have gas : opcode r = 0x5a := by
    simp only [tail,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨_,_,_,_,_,_,_,_,gas,_⟩ := ok
    exact gas
  have finish := mid.trans (Straight.single (step_gas gas) (by decide) (show 6 ≤ 1024 by decide))
  simp only [p,q,applyStorage,next,entry,project,Nat.sub_sub] at finish
  rw [← Nat.add_assoc post,← Nat.add_assoc post] at finish
  exact finish

def fullCheck (d : Config) (c : Bytes) (pc : Nat) :=
  sees c pc [.op 0x36,.op 0x5f,.op 0x5f,.op 0x37,.lit 1 d.width,.op 0x5f,.op 0x36] &&
  tail d c (pc+8)

theorem legacy (loaded : j.ledger.code f.codeAt = c)
    (route : EVM.Path c (Pure.input f) ⟨base,[],[]⟩ 30 ⟨pc,[],[]⟩)
    (ok : fullCheck d c pc = true) :
    Straight (entry j f base) (prepareFee j f)
      (result d j f (pc+57) (prepareFee j f) f.data) := by
  obtain ⟨head,last⟩ := Bool.and_eq_true_iff.mp ok
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at head
  obtain ⟨size,z,z',copy,⟨p,w⟩,zero,n,_⟩ := head
  refine assemble (data := f.data) (pc := pc+3) (pre := 36) (post := 7) (stk := [])
    loaded (route.trans (extra := 6) ?_) copy (by simp [EVM.slice]) (by simp) ?_ last
  · refine EVM.Path.first (Entry.op36 size) (by simp) ?_
    refine EVM.Path.first (Entry.op5f z) (by simp) ?_
    exact EVM.Path.first (Entry.op5f z') (by simp) (.refl _)
  · refine EVM.Path.first (push1 p w) (by simp) ?_
    refine EVM.Path.first (Entry.op5f zero) (by simp) ?_
    exact EVM.Path.first (Entry.op36 n) (by simp) (.refl _)

end Prepare

def before (d : Config) (j : State) (f : Frame) : Process :=
  let left := f.gas - prepareFee j f
  let st := localState j f
  { env := {f with gas := left}, journal := patch j f.owner st
    cpu := ⟨71,[left,d.word (st.current tag),0,f.data.length,0,d.width],f.data⟩ }

variable {d : Config} {j : State} {f : Frame}

theorem prepare (ordinary : EVM.read 4 f.data ≠ selector) (loaded : j.ledger.code f.codeAt = d.runtime) :
    Straight (start j f) (prepareFee j f) (before d j f) := by
  refine Prepare.legacy (d := d) loaded (routeOrdinary d (Pure.input f) ordinary) ?_
  simp only [Prepare.fullCheck,Prepare.tail,IR.Region.sees,Bool.and_eq_true,decide_eq_true_eq,Nat.reduceAdd]
  exact ⟨⟨rfl,rfl,rfl,rfl,⟨rfl,d.readWidth⟩,rfl,rfl,trivial⟩,
    rfl,rfl,rfl,rfl,⟨rfl,d.readDelta⟩,rfl,⟨rfl,d.readFirst⟩,rfl,rfl,rfl,trivial⟩

end Hence.Proof.Account.Proxy
