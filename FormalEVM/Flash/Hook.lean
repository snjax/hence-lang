import FormalEVM.Flash.Call
import FormalEVM.Flash.LoanPaths

namespace FormalEVM.Flash.Loan
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

def fee (n : Nat) := 1 + n / 1000

theorem feeWord {n : Nat} (word : n < EVM.modulus) : fee n < EVM.modulus := by
  unfold EVM.modulus at *
  unfold fee
  omega

def hook (a : Address) (n due : Nat) : Outbound :=
  ⟨.hook,a,0xcabcb5e8,n,fee n,[n,fee n,due]⟩

def received (n due : Nat) : Outbound :=
  ⟨.received,30,0x70a08231,256,fee n,[n,fee n,due]⟩

def send (a : Address) (n due : Nat) : Outbound :=
  ⟨.send,30,0xa9059cbb,a.val,n,[n,fee n,due]⟩

def cash (n : Nat) : Outbound :=
  ⟨.cash,30,0x70a08231,256,0,[n]⟩

def move (p : Process) (cost : Nat) (j : State) : Process :=
  {p with env := {p.env with gas := p.env.gas-cost},journal := j}

def opened (a : Address) (p : Process) :=
  move p 180 (writeTransient p.journal p.env.owner 0 a.val)

def shut (p : Process) :=
  move p 156 (writeTransient p.journal p.env.owner 0 closed)

variable {a : Address} {p : Process} {n due : Nat}

theorem expose (installed : image p = code) (rw : p.env.readOnly = false)
    (cpu : p.cpu = ⟨294,[],(send a n due).output 1⟩)
    (addr : arg (Pure.input p.env) 4 = a.val) (amount : arg (Pure.input p.env) 36 = n)
    (nonzero : a.val ≠ 0) (word : n < EVM.modulus) :
    Straight p 180 ((hook a n due).atCall (opened a p)) := by
  let m := (send a n due).output 1
  let j := writeTransient p.journal p.env.owner 0 a.val
  let q := next p 25 ⟨302,[a.val],m⟩ p.journal
  let r := next q 2 ⟨303,[0,a.val],m⟩ q.journal
  let t := next r 100 ⟨304,[],m⟩ j
  let u := next t 51 (hook a n due).gasFrame j
  have first : Straight p 25 q := Straight.unchanged (by
    rw [cpu,installed]
    have h := Block.borrower (Pure.input p.env) (context p.journal p.env)
      (project p.journal p.env.owner) m
    unfold arg at addr
    rw [addr,ite_eq_right nonzero] at h
    exact h)
  have key : Straight q 2 r := Straight.unchanged (by
    rw [show image q = code from installed]
    exact Block.allowed _ _ _ _ _)
  have op : opcode r = 0x5d := by rw [opcode,show image r = code from installed]; rfl
  have phase : Straight r 100 t :=
    .single (step_tstore (k := 0) (v := a.val) (stack := []) op rfl rw) (by decide) (by simp)
  have packet : Straight t 51 u := Straight.unchanged (by
    rw [show image t = code from installed]
    have h := Block.hook (Pure.input p.env) (context j p.env)
      (project j p.env.owner) a.val n (fee n) due (feeWord word)
    unfold arg at addr amount
    rw [addr,amount,show EVM.read 4 (code.drop 305) = 0xcabcb5e8 by decide +kernel] at h
    exact h)
  have gas := (hook a n due).gas u installed rfl
  simpa only [u,t,r,q,next,Outbound.atCall,opened,move,j,Nat.sub_sub] using
    (((first.trans key).trans phase).trans packet).trans gas

/-- All observations occur while the borrower's address is live in the
    lender's own transient namespace. Call data is determined by the DSL. -/
theorem exposed (a : Address) (n due : Nat) (p : Process) (word : n < EVM.modulus)
    (rw : p.env.readOnly = false) :
    let ticket := (hook a n due).ticket (opened a p)
    phaseWord ticket.entry p.env = a.val ∧
    ticket.child.sender = p.env.owner ∧ ticket.child.owner = a ∧
    ticket.child.value = 0 ∧ ticket.child.readOnly = false ∧
    Wire.request Wire.ethereum Examples.Flash.onFlash {args := [a.val,n]} =
      some ⟨ticket.child.codeAt,ticket.child.data,ticket.msg.kind⟩ := by
  have selector : EVM.methodID "onFlash(uint256,uint256)" = 0xcabcb5e8 := by decide +kernel
  refine ⟨?_,rfl,rfl,rfl,rw,?_⟩
  · rw [phaseWord,Outbound.entry]
    simp [opened,move,writeTransient,Journal.touch]
  · rw [Examples.Flash.encode (a := a) rfl word,Examples.Flash.calldata,selector]
    rfl

theorem closeGate (installed : image p = code) (rw : p.env.readOnly = false)
    (cpu : p.cpu = ⟨351,[],(hook a n due).output 1⟩) :
    Straight p 156 ((received n due).atCall (shut p)) := by
  let m := (hook a n due).output 1
  let j := writeTransient p.journal p.env.owner 0 closed
  let q := next p 11 ⟨357,[0,closed],m⟩ p.journal
  let r := next q 100 ⟨358,[],m⟩ j
  let t := next r 43 (received n due).gasFrame j
  have key : Straight p 11 q := Straight.unchanged (by
    rw [cpu,installed]; exact Block.shut _ _ _ _)
  have op : opcode q = 0x5d := by rw [opcode,show image q = code from installed]; rfl
  have phase : Straight q 100 r :=
    .single (step_tstore (k := 0) (v := closed) (stack := []) op rfl rw) (by decide) (by simp)
  have packet : Straight r 43 t := Straight.unchanged (by
    rw [show image r = code from installed]
    have h := Block.received (Pure.input p.env) (context j p.env)
      (project j p.env.owner) n (fee n) due
    rw [show EVM.read 4 (code.drop 179) = 0x70a08231 by decide +kernel] at h
    exact EVM.Storage.join (Block.again _ _ _ _) h)
  have gas := (received n due).gas t installed rfl
  simpa only [t,r,q,next,Outbound.atCall,shut,move,j,Nat.sub_sub] using
    ((key.trans phase).trans packet).trans gas

theorem sealedAgain (p : Process) (n due : Nat) :
    phaseWord ((received n due).ticket (shut p)).entry p.env = closed := by
  rw [phaseWord,Outbound.entry]
  simp [shut,move,writeTransient,Journal.touch]

end FormalEVM.Flash.Loan
