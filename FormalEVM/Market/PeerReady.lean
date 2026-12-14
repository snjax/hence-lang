import FormalEVM.Market.PeerCall

/-! The payment to the selected peer starts from a checked return stack.
    The peer's bytecode and behavior are unconstrained. -/
namespace FormalEVM.Market.Peer.Mode
open World World.Execution
set_option maxRecDepth 40000
set_option maxHeartbeats 2100000

variable (mode : Mode)

def ready (p : Process) (value : Nat) (peer recipient : Address) (xs : List Nat) :=
  let i := Pure.input p.env
  let s := mode.stack value peer recipient xs
  next p (mode.cost i p.cpu.memory)
    ⟨mode.pc,peer.val::value::0::100::0::32::s,mode.data i recipient ++ p.cpu.memory.drop 100⟩
    p.journal

variable {p : Process} {value : Nat} {peer recipient : Address} {xs : List Nat}

theorem prepare (img : image p = code) (pc : p.cpu.pc = mode.start)
    (stack : p.cpu.stack = mode.stack value peer recipient xs)
    (width : (mode.stack value peer recipient xs).length ≤ 1017) :
    Gate.Linear p (mode.cost (Pure.input p.env) p.cpu.memory)
      (mode.ready p value peer recipient xs) := by
  apply Gate.Linear.pure
  have cpu : p.cpu = ⟨mode.start,mode.stack value peer recipient xs,p.cpu.memory⟩ := by
    rw [←pc,←stack]
  rw [img,cpu]
  exact mode.path _ _ _ _ _ _ width

theorem site (img : image p = code)
    (width : (mode.stack value peer recipient xs).length ≤ 1017) :
    PeerCall.Site (mode.ready p value peer recipient xs) peer value
      (mode.data (Pure.input p.env) recipient) (mode.stack value peer recipient xs) := by
  have same : image (mode.ready p value peer recipient xs) = code := img
  have pos : (mode.ready p value peer recipient xs).cpu.pc = mode.pc := rfl
  refine ⟨?_,?_,?_,?_,?_,width⟩
  · rw [opcode,same,pos]
    cases mode <;> rfl
  · rw [same,pos]
    cases mode <;> rfl
  · simp only [ready,next,length]
  · exact List.take_left
  · simp only [ready,next,List.length_append,length]
    omega

theorem guard : PeerCall.Guard code mode.pc 63 := by
  cases mode
  · exact Guards.peerInput
  · exact Guards.peerOutput

def invoke (j : State) (q : Process) (peer : Address) (value : Nat) (args : Bytes)
    (s : List Nat) : Option Outcome :=
  if PeerCall.invalid q peer value then some ⟨j,.exception,0,q.observations⟩
  else if PeerCall.denied q value then
    PeerCall.settle j (PeerCall.declined q peer value s) s .refused
  else (run (PeerCall.entry q peer value) (PeerCall.child q peer value args)).bind
    (fun a => PeerCall.settle j (PeerCall.finish q peer value args s a) s a.exit)

theorem checked (img : image p = code) (pc : p.cpu.pc = mode.start)
    (stack : p.cpu.stack = mode.stack value peer recipient xs)
    (width : (mode.stack value peer recipient xs).length ≤ 1017) (j : State) :
    eval j p =
      if p.env.gas < mode.cost (Pure.input p.env) p.cpu.memory then
        some ⟨j,.exception,0,p.observations⟩
      else invoke j (mode.ready p value peer recipient xs) peer value
        (mode.data (Pure.input p.env) recipient) (mode.stack value peer recipient xs) := by
  have path := mode.prepare img pc stack width
  split
  · exact path.low (by assumption) j
  next paid =>
    let q := mode.ready p value peer recipient xs
    have same : image q = code := img
    have test : PeerCall.Guard (image q) q.cpu.pc 63 := by rw [same]; exact mode.guard
    rw [path.paid (Nat.le_of_not_lt paid) j]
    exact (mode.site img width).checked test j

end FormalEVM.Market.Peer.Mode
