import FormalEVM.IR.Auto.ServiceEmit
import FormalEVM.DSL.Service.Source
import FormalEVM.World.GateWrites
import FormalEVM.World.ReadPath.Ops
import FormalEVM.World.GateFinish

/-! A successful callback reaches one of two receipts. The event declaration
    comes from the supplied DSL. The scratch and stack contracts of the
    preceding token call suffice for any indexing of the three fields. -/
namespace FormalEVM.IR.Auto
open EVM World.Execution
open World hiding Bytes
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

namespace ServiceCompletion
open ServiceEmit

def event (raw : List Nat) (deps : DSL.Service.Imports) (name : String) : DSL.Event :=
  let absent : DSL.Event := ⟨"",[],[]⟩
  match DSL.Service.parse raw deps with
  | .error _ => absent
  | .ok p => (p.events.find? (·.name == name)).getD absent

def declaration (ev : DSL.Event) (name : String) :=
  decide (ev.name = name ∧ ev.inputs = [.address,.uint,.uint] ∧ ev.indexed.length = 3)

def normal (c : Bytes) (done reply : Nat) :=
  decide (done ∈ jumpdests c ∧ reply ∈ jumpdests c) &&
  Region.sees c done [.op 0x5b,.op 0x5f,.op 0x5f,.op 0x5d,.lit 2 reply,.op 0x56] &&
  Region.sees c reply [.op 0x5b,.op 0x5f,.op 0x52,.lit 1 32,.op 0x5f,.op 0xf3]

def tokenBlock (c : Bytes) (start done : Nat) (ev : DSL.Event) :=
  let log := block c (start+3) ev
  declaration ev "TokenPurchase" && Region.sees c start [.op 0x5b,.op 0x90,.op 0x33] &&
  log.ok && Region.sees c log.stop
    [.op 0x36,.lit 2 done,.op 0x57,.op 0x5f,.op 0x5f,.op 0x5d,.op 0]

def ethBlock (c : Bytes) (start done : Nat) (ev : DSL.Event) :=
  let log := block c (start+2) ev
  declaration ev "EthPurchase" && Region.sees c start [.op 0x5b,.op 0x33] &&
  log.ok && Region.sees c log.stop [.lit 2 done,.op 0x56]

def check (raw : List Nat) (deps : DSL.Service.Imports) (c : Bytes)
    (tokenPaid ethPaid done reply : Nat) : Bool :=
  normal c done reply &&
  tokenBlock c tokenPaid done (event raw deps "TokenPurchase") &&
  ethBlock c ethPaid done (event raw deps "EthPurchase") &&
  decide (tokenPaid ∈ jumpdests c ∧ ethPaid ∈ jumpdests c)

structure Certificate (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (tokenPaid ethPaid done reply : Nat) : Prop where
  actual : check raw deps code tokenPaid ethPaid done reply = true

variable {raw : List Nat} {deps : DSL.Service.Imports} {code : Bytes}
  {tokenPaid ethPaid done reply pc : Nat} {p : Process}
  {m : Bytes} {v sold bought : Nat} {xs : List Nat}

theorem Certificate.destinations
    (h : Certificate raw deps code tokenPaid ethPaid done reply) :
    tokenPaid ∈ jumpdests code ∧ ethPaid ∈ jumpdests code :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h.actual).2

local macro "walk " steps:term,+ : tactic =>
  `(tactic| ($[refine ReadPath.first $steps (by decide) ?_]*))

/-- Shared entry at a valid destination. Both the slot and value of
    TSTORE are zero. The return overwrites only the first scratch word. -/
theorem finish (ok : normal code done reply = true)
    (img : image p = code) (cpu : p.cpu = ⟨done,v::xs,m⟩)
    (fits : 32 ≤ m.length) (room : xs.length ≤ 1021)
    (rw : p.env.readOnly = false) (j : State) :
    eval j p = Gate.finalResult j p 127 (writeTransient p.journal p.env.owner 0 0)
      (.returned (write 32 v)) := by
  simp only [normal,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,valid⟩,dest,z,k,w,⟨push,addr⟩,jump,_⟩,head,off,store,⟨size,n⟩,zero,ret,_⟩ := ok
  let q := next p 1 ⟨done+1,v::xs,m⟩ p.journal
  have start : Gate.Linear p 1 q :=
    ReadPath.dest (d:=snapshot p) dest (by simp;omega) p img rfl cpu
  have release : Gate.Release (image q) q.cpu.pc := by
    rw [show image q = code from img]
    exact ⟨z,k,w⟩
  have clear : Gate.Linear q 104 (Gate.release q) :=
    release.path_rw (by change (v::xs).length ≤ 1022; simp;omega) rw
  let buf := put m 0 (write 32 v)
  have path : ReadPath code (snapshot (Gate.release q)) ⟨done+4,v::xs,m⟩ 22
      ⟨reply+6,0::32::xs,buf⟩ := by
    walk ReadPath.push2 _ push addr (by simp;omega), ReadPath.jump jump valid (by simp;omega),
      ReadPath.dest head (by simp;omega), ReadPath.zero off (by simp;omega),
      ReadPath.one (storePaid store (by omega) rfl) (by simp;omega),
      ReadPath.push1 _ size n (by omega), ReadPath.zero zero (by simp;omega)
    exact ReadPath.refl _
  have endPath := (start.trans clear).trans (path (Gate.release q) img rfl rfl)
  refine endPath.returned ?_ j
  change EVM.step (image p) _ ⟨reply+6,0::32::xs,buf⟩ = _
  rw [img]
  change (code[reply+6]?.getD 0).toNat = 0xf3 at ret
  simp only [EVM.step,ret]
  have shape : buf = write 32 v ++ m.drop 32 := by
    simpa using putPrefix (x:=v) (left:=[]) (m:=m) (off:=0) rfl (by omega)
  have len : 0+32 ≤ buf.length := by simp [shape]
  rw [paidMemory len,sliceTaken len,List.drop_zero,shape]
  have take := List.take_left (l₁ := write 32 v) (l₂ := m.drop 32)
  rw [write_length] at take
  rw [take]

private theorem silent (ok : Region.sees code pc [.op 0x5f,.op 0x5f,.op 0x5d,.op 0] = true)
    (img : image p = code) (cpu : p.cpu = ⟨pc,v::xs,m⟩) (room : xs.length ≤ 1021)
    (rw : p.env.readOnly = false) (j : State) :
    eval j p = Gate.finalResult j p 104 (writeTransient p.journal p.env.owner 0 0)
      (.returned []) := by
  simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨z,k,w,halt,_⟩ := ok
  have release : Gate.Release (image p) p.cpu.pc := by rw [img,cpu]; exact ⟨z,k,w⟩
  have clear := release.path_rw (by rw [cpu]; simp;omega) rw
  apply clear.returned
  change EVM.step (image p) _ {p.cpu with pc := p.cpu.pc+3} = _
  rw [img,cpu]
  change (code[pc+3]?.getD 0).toNat = 0 at halt
  simp only [EVM.step,halt]

def settled (p : Process) (ev : DSL.Event) (sold bought : Nat) :=
  writeTransient (recorded p ⟨ev,[p.env.sender.val,sold,bought]⟩) p.env.owner 0 0

theorem doneValid (ok : normal code done reply = true) : done ∈ jumpdests code :=
  (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1

theorem space {ev : DSL.Event} (arity : ev.indexed.length = 3)
    (fits : 96 ≤ m.length) : scratch ev ≤ m.length := by
  have := List.count_le_length (a:=false) (l:=ev.indexed)
  unfold scratch
  omega

theorem Certificate.eth (h : Certificate raw deps code tokenPaid ethPaid done reply)
    (img : image p = code) (cpu : p.cpu = ⟨ethPaid,sold::bought::v::xs,m⟩)
    (room : xs.length ≤ 1017) (fits : 96 ≤ m.length)
    (rw : p.env.readOnly = false) (j : State) :
    eval j p = Gate.finalResult j p
      (3 + (block code (ethPaid+2) (event raw deps "EthPurchase")).fee + 11 + 127)
      (settled p (event raw deps "EthPurchase") sold bought) (.returned (write 32 v)) := by
  let ev := event raw deps "EthPurchase"
  let log := block code (ethPaid+2) ev
  have ok := h.actual
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨normalExit,_⟩,body⟩,_⟩ := ok
  change ethBlock code ethPaid done ev = true at body
  simp only [ethBlock,declaration,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at body
  obtain ⟨⟨⟨⟨_,_,arity⟩,dest,caller,_⟩,good⟩,⟨push,k⟩,jump,_⟩ := body
  let args := [p.env.sender.val,sold,bought]
  let q := next p 3 ⟨ethPaid+2,args ++ v::xs,m⟩ p.journal
  have pre : ReadPath code (snapshot p) ⟨ethPaid,sold::bought::v::xs,m⟩ 3
      ⟨ethPaid+2,args ++ v::xs,m⟩ := by
    walk ReadPath.dest dest (by simp;omega), ReadPath.caller caller (by simp;omega)
    exact ReadPath.refl _
  have entered : Gate.Linear p 3 q := pre p img rfl cpu
  obtain ⟨buf,len,logged⟩ := ServiceEmit.linear (p:=q) (args:=args) (xs:=v::xs) (m:=m)
    good arity.symm (by simp [args];omega) (space arity fits) rw img rfl
  let t := next q log.fee ⟨log.stop,v::xs,buf⟩ (recorded q ⟨ev,args⟩)
  have post : ReadPath code (snapshot t) ⟨log.stop,v::xs,buf⟩ 11 ⟨done,v::xs,buf⟩ := by
    walk ReadPath.push2 _ push k (by simp;omega)
    exact ReadPath.jump jump (doneValid normalExit) (by simp;omega)
  have path := (entered.trans logged).trans (post t img rfl rfl)
  exact path.finish (finish (p:=next t 11 ⟨done,v::xs,buf⟩ t.journal) (xs:=xs) (m:=buf)
    (v:=v) normalExit img rfl (by omega) (by omega) rw j)

def tokenResult (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (tokenPaid bought sold v : Nat) (j : State) (p : Process) :=
  Gate.finalResult j p
      (6 + (block code (tokenPaid+3) (event raw deps "TokenPurchase")).fee + 15 +
        (if p.env.data.length = 0 then 104 else 127))
      (settled p (event raw deps "TokenPurchase") sold bought)
      (.returned (if p.env.data.length = 0 then [] else write 32 v))

theorem Certificate.token (h : Certificate raw deps code tokenPaid ethPaid done reply)
    (img : image p = code) (cpu : p.cpu = ⟨tokenPaid,bought::sold::v::xs,m⟩)
    (room : xs.length ≤ 1017) (fits : 96 ≤ m.length)
    (rw : p.env.readOnly = false) (j : State) :
    eval j p = tokenResult raw deps code tokenPaid bought sold v j p := by
  unfold tokenResult
  let ev := event raw deps "TokenPurchase"
  let log := block code (tokenPaid+3) ev
  have ok := h.actual
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨normalExit,body⟩,_⟩,_⟩ := ok
  change tokenBlock code tokenPaid done ev = true at body
  simp only [tokenBlock,declaration,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at body
  obtain ⟨⟨⟨⟨_,_,arity⟩,dest,swap,caller,_⟩,good⟩,size,⟨push,k⟩,branch,z1,z2,w,stop,_⟩ := body
  let args := [p.env.sender.val,sold,bought]
  let q := next p 6 ⟨tokenPaid+3,args ++ v::xs,m⟩ p.journal
  have pre : ReadPath code (snapshot p) ⟨tokenPaid,bought::sold::v::xs,m⟩ 6
      ⟨tokenPaid+3,args ++ v::xs,m⟩ := by
    walk ReadPath.dest dest (by simp;omega), ReadPath.swap swap (by simp;omega),
      ReadPath.caller caller (by simp;omega)
    exact ReadPath.refl _
  have entered : Gate.Linear p 6 q := pre p img rfl cpu
  obtain ⟨buf,len,logged⟩ := ServiceEmit.linear (p:=q) (args:=args) (xs:=v::xs) (m:=m)
    good arity.symm (by simp [args];omega) (space arity fits) rw img rfl
  let t := next q log.fee ⟨log.stop,v::xs,buf⟩ (recorded q ⟨ev,args⟩)
  let to := if p.env.data.length = 0 then log.stop+5 else done
  have post : ReadPath code (snapshot t) ⟨log.stop,v::xs,buf⟩ 15 ⟨to,v::xs,buf⟩ := by
    walk ReadPath.size size (by simp;omega), ReadPath.push2 _ push k (by simp;omega)
    exact ReadPath.branch branch (doneValid normalExit) (by simp;omega)
  let z := next t 15 ⟨to,v::xs,buf⟩ t.journal
  have path : Gate.Linear p (6 + log.fee + 15) z :=
    (entered.trans logged).trans (post t img rfl rfl)
  by_cases empty : p.env.data.length = 0
  · have arm : Region.sees code (log.stop+5) [.op 0x5f,.op 0x5f,.op 0x5d,.op 0] = true := by
      simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨z1,z2,w,stop,trivial⟩
    simp only [empty,ite_true]
    exact path.finish (silent (p:=z) (xs:=xs) (m:=buf) (v:=v) arm img
      (by simp [z,next,to,empty]) (by omega) rw j)
  · simp only [empty,ite_false]
    exact path.finish (finish (p:=z) (xs:=xs) (m:=buf) (v:=v) normalExit img
      (by simp [z,next,to,empty]) (by omega) (by omega) rw j)

end ServiceCompletion
end FormalEVM.IR.Auto
