import FormalEVM.Market.Layout
import FormalEVM.Proof.Steps
import FormalEVM.World.GatedStorage
import FormalEVM.Market.Code
import FormalEVM.World.StaticRead
import FormalEVM.Proof.Blocks

namespace FormalEVM.Market.Query
open World World.Execution
open EVM
set_option maxRecDepth 40000
set_option maxHeartbeats 2400000

def header (m : EVM.Bytes) : EVM.Bytes := write 32 (0x70a08231 <<< 224) ++ m.drop 32
def payload (self : Address) (m : EVM.Bytes) := Balance.query self ++ m.drop 36
def firstFee (m : EVM.Bytes) := 12 + (3 + (memCost 32 - memCost m.length))
def lastFee (m : EVM.Bytes) (s : Storage.State) :=
  3 + (3 + (memCost 36 - memCost (header m).length)) + 12 + Storage.sloadCost (s.warm 0)

variable (i : Input) (e : Storage.Env) (s : Storage.State) (m : EVM.Bytes)
    (xs : List Nat) (room : xs.length ≤ 1018)
include room in
theorem selector :
    Storage.Plain code i e ⟨Layout.query,xs,m⟩ s (firstFee m) ⟨Layout.identity,xs,header m⟩ s := by
  have head : Storage.Plain code i e ⟨Layout.query,xs,m⟩ s 12
      ⟨(Layout.query + 10),0::(0x70a08231 <<< 224)::xs,m⟩ s := by
    refine Storage.first (g := 1) (b := ⟨(Layout.query + 1),xs,m⟩) (t := s) rfl (by simp; omega) ?_
    refine Storage.first (g := 3) (b := ⟨(Layout.query + 6),0x70a08231::xs,m⟩) (t := s) (Storage.step_next (Proof.Steps.push4 rfl (by decide +kernel))) (by simp; omega) ?_
    refine Storage.first (g := 3) (b := ⟨(Layout.query + 8),224::0x70a08231::xs,m⟩) (t := s) (Storage.step_next (Proof.Steps.push1 rfl (by decide +kernel))) (by simp; omega) ?_
    refine Storage.first (g := 3) (b := ⟨(Layout.query + 9),(0x70a08231 <<< 224)::xs,m⟩) (t := s) rfl (by simp; omega) ?_
    exact Storage.one rfl (by simp; omega)
  exact Storage.join head (Storage.one (Storage.mstore rfl rfl rfl rfl) (by simp; omega))

private theorem fill (self : Address) :
    EVM.put (header m) 4 (write 32 self.val) = payload self m := by
  simp only [EVM.put, EVM.write_length, show (write 32 self.val).isEmpty = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  have pre : EVM.slice (header m) 0 4 = write 4 0x70a08231 := rfl
  rw [pre]
  unfold header payload Balance.query
  rw [List.drop_append,EVM.write_length,List.drop_drop]
  rfl

include room in
theorem encode (self : Address) :
    Storage.Plain code i e ⟨Layout.account,self.val::xs,header m⟩ s (lastFee m s)
      ⟨Layout.getGas,s.current 0::0::36::0::32::xs,payload self m⟩ (s.touch 0) := by
  let buf := payload self m
  have off : Storage.Plain code i e ⟨Layout.account,self.val::xs,header m⟩ s 3
      ⟨(Layout.account + 2),4::self.val::xs,header m⟩ s := Storage.one rfl (by simp; omega)
  have arg := Storage.join off (Storage.one (g := 3 + (memCost 36 - memCost (header m).length))
    (b := ⟨(Layout.account + 3),xs,buf⟩) (t := s)
    (Storage.mstore rfl rfl rfl (fill m self)) (by simp; omega))
  have sizes : Storage.Plain code i e ⟨(Layout.account + 3),xs,buf⟩ s 12 ⟨Layout.reserveToken,0::0::36::0::32::xs,buf⟩ s := by
    refine Storage.first (g := 3) (b := ⟨(Layout.account + 5),32::xs,buf⟩) (t := s) rfl (by simp; omega) ?_
    refine Storage.first (g := 2) (b := ⟨(Layout.account + 6),0::32::xs,buf⟩) (t := s) rfl (by simp; omega) ?_
    refine Storage.first (g := 3) (b := ⟨(Layout.account + 8),36::0::32::xs,buf⟩) (t := s) rfl (by simp; omega) ?_
    refine Storage.first (g := 2) (b := ⟨(Layout.account + 9),0::36::0::32::xs,buf⟩) (t := s) rfl (by simp; omega) ?_
    exact Storage.one rfl (by simp; omega)
  exact Storage.join (Storage.join arg sizes) (IR.Region.load rfl (by simp; omega))


def fee (p : Process) := firstFee p.cpu.memory + 2 +
  lastFee p.cpu.memory (project p.journal p.env.owner)

def ready (p : Process) : Process :=
  let st := project p.journal p.env.owner
  applyStorage p (fee p)
    ⟨Layout.getGas,st.current 0::0::36::0::32::p.cpu.stack,payload p.env.owner p.cpu.memory⟩
    (st.touch 0)

variable {p : Process}

/-- This path starts at JUMPDEST with any prior scratch memory and a saved
    return stack. ADDRESS is the storage owner, even in a delegate frame. -/
theorem prepare (img : image p = code) (pc : p.cpu.pc = Layout.query)
    (width : p.cpu.stack.length ≤ 1018) : Gate.Linear p (fee p) (ready p) := by
  let s := project p.journal p.env.owner
  let m := p.cpu.memory
  let xs := p.cpu.stack
  let b : EVM.Frame := ⟨Layout.identity,xs,header m⟩
  let q := next p (firstFee m) b p.journal
  let r := next q 2 ⟨Layout.account,p.env.owner.val::xs,header m⟩ p.journal
  have pre : Storage.Plain (image p) (Pure.input p.env) (context p.journal p.env)
      p.cpu s (firstFee m) b s := by
    rw [img,show p.cpu = ⟨Layout.query,xs,m⟩ by exact congrArg (fun n => EVM.Frame.mk n xs m) pc]
    exact selector _ _ s m xs width
  have h : Gate.Linear p (firstFee m) q := by
    simpa only [s,q,next,applyStorage,patch_project] using Gate.Linear.storage (p := p) pre
  have op : opcode q = 0x30 := by
    rw [opcode,show image q = code from img]
    exact (show (code[Layout.identity]?.getD 0).toNat = 0x30 by decide +kernel)
  have mid : Gate.Linear q 2 r :=
    Gate.Linear.step (step_address op) (by decide) (by simp [xs]; omega)
  have post : Storage.Plain (image r) (Pure.input r.env) (context r.journal r.env)
      r.cpu (project r.journal r.env.owner) (lastFee m s)
      ⟨Layout.getGas,s.current 0::0::36::0::32::xs,payload p.env.owner m⟩ (s.touch 0) := by
    rw [show image r = code from img]
    exact encode _ _ s m xs width p.env.owner
  simpa only [r,q,ready,fee,s,m,xs,applyStorage,next,Nat.sub_sub] using
    (h.trans mid).trans (Gate.Linear.storage (p := r) post)

theorem site {token : Address} (img : image p = code)
    (asset : (project p.journal p.env.owner).current 0 = token.val)
    (width : p.cpu.stack.length ≤ 1018) :
    StaticRead.Site (ready p) token (Balance.query p.env.owner) p.cpu.stack := by
  have same : image (ready p) = code := img
  have pos : (ready p).cpu.pc = Layout.getGas := rfl
  refine ⟨?_,?_,?_,?_,?_,width⟩
  · rw [opcode,same,pos]
    decide +kernel
  · rw [same,pos]
    decide +kernel
  · simp only [ready,applyStorage,asset,Balance.query_length]
  · exact List.take_left
  · change 32 ≤ (payload p.env.owner p.cpu.memory).length
    simp only [payload,List.length_append,Balance.query_length]
    omega

end FormalEVM.Market.Query

