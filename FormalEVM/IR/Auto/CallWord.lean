import FormalEVM.IR.Auto.StaticWord

/-! A metered continuation for GAS CALL with a one-word reply. A paid
    call can change the ledger. Resume on the actual post-call process,
    with the caller's code and the decoded first word available. -/
namespace FormalEVM.IR.Auto.CallWord
open World World.Execution
open StaticWord (Continuation settle)
set_option maxRecDepth 12000
set_option maxHeartbeats 650000

variable {q : Process} {target : Address} {value : Nat} {args : Bytes} {xs : List Nat}
  {a : Outcome} {x reject : Nat}

structure Received (q p : Process) (xs : List Nat) (x : Nat) : Prop where
  frame : p.env = {q.env with gas := p.env.gas}
  code : image p = image q
  pc : p.cpu.pc = q.cpu.pc+11
  stack : p.cpu.stack = xs
  room : 32 ≤ p.cpu.memory.length
  mload : EVM.read 32 p.cpu.memory = x

theorem received (site : PeerCall.Site q target value args xs)
    (ran : run (PeerCall.entry q target value) (PeerCall.child q target value args) = some a)
    (ok : PeerCall.result a.exit = some x) :
    Received q (PeerCall.proceed (PeerCall.finish q target value args xs a) xs) xs x := by
  refine ⟨rfl,PeerCall.image_eq ran xs,rfl,rfl,?_,PeerCall.mload ok _ _ _ _ _⟩
  change 32 ≤ (StaticRead.memory q a.exit).length
  rw [StaticRead.memory_length site.room]
  exact Nat.le_trans site.room (StaticRead.padded q)

def invoke (j : State) (q : Process) (target : Address) (value : Nat) (args : Bytes)
    (xs : List Nat) (cont : Continuation) : Option Outcome :=
  if PeerCall.invalid q target value then some ⟨j,.exception,0,q.observations⟩
  else if PeerCall.denied q value then settle j (PeerCall.declined q target value xs) xs .refused cont
  else (run (PeerCall.entry q target value) (PeerCall.child q target value args)).bind
    (fun a => settle j (PeerCall.finish q target value args xs a) xs a.exit cont)

theorem checked (site : PeerCall.Site q target value args xs)
    (guard : PeerCall.Guard (image q) q.cpu.pc reject) (j : State) (cont : Continuation)
    (next : ∀ p x, Received q p xs x → eval j p = cont p x) :
    eval j q = invoke j q target value args xs cont := by
  rw [site.checked guard]
  unfold invoke
  split
  · rfl
  split
  · rfl
  cases ran : run (PeerCall.entry q target value) (PeerCall.child q target value args) with
  | none => rfl
  | some a =>
    simp only [Option.bind_some,PeerCall.settle,settle]
    cases ok : PeerCall.result a.exit with
    | none => rfl
    | some x => simp only [Option.isSome_some,↓reduceIte,next _ x (received site ran ok)]

theorem blocked (gate : Gate.Installed (q.journal.ledger.code q.env.owner) reject)
    (busy : Gate.locked q.journal q.env.owner)
    (ran : run (PeerCall.entry q target value) (PeerCall.child q target value args) = some a) :
    let j := PeerCall.entry q target value
    let f := PeerCall.child q target value args
    Gate.Covered q.env.owner j f a ∧
    ∀ o ∈ (⟨.call value,f,a.exit,a.gasLeft⟩ :: a.observed), Gate.Blocked q.env.owner o := by
  intro j f
  have same : j.ledger.code = q.journal.ledger.code ∧ j.ledger.state = q.journal.ledger.state := by
    simp only [j,Send.entry,Calls.Ledger.transfer]
    split <;> exact ⟨rfl,rfl⟩
  have installed : Gate.Installed (j.ledger.code q.env.owner) reject := by rw [same.1]; exact gate
  have held : Gate.locked j q.env.owner := by rw [Gate.locked,same.2]; exact busy
  have tree := Gate.covered (j := j) installed held (fun h => h) ran
  exact ⟨tree,tree.observations (.call value)⟩

end FormalEVM.IR.Auto.CallWord
