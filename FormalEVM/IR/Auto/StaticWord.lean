import FormalEVM.World.PeerGuard
import FormalEVM.World.GateSites

/-! CPS replay rule for a STATICCALL with a checked one-word reply.
    A continuation can rely on the original ledger and the actual first
    word. It runs with the post-call gas, warmth, return data and observations. -/
namespace FormalEVM.IR.Auto.StaticWord
open World World.Execution
set_option maxRecDepth 12000
set_option maxHeartbeats 650000

variable {q : Process} {target : Address} {args : Bytes} {xs : List Nat}
  {a : Outcome} {x reject : Nat}

structure Received (q p : Process) (xs : List Nat) (x : Nat) : Prop where
  frame : p.env = {q.env with gas := p.env.gas}
  ledger : p.journal.ledger = q.journal.ledger
  pc : p.cpu.pc = q.cpu.pc+11
  stack : p.cpu.stack = xs
  room : 32 ≤ p.cpu.memory.length
  mload : EVM.read 32 p.cpu.memory = x
  size : q.cpu.memory.length ≤ 64 → p.cpu.memory.length ≤ 64

theorem received (site : StaticRead.Site q target args xs)
    (ran : run (StaticRead.entry q target) (StaticRead.child q target args) = some a)
    (ok : PeerCall.result a.exit = some x) :
    Received q (PeerCall.proceed (StaticRead.finish q target args xs a) xs) xs x := by
  refine ⟨rfl,StaticRead.ledger ran xs,rfl,rfl,?_,StaticRead.mload ok _ _ _ _,?_⟩
  · change 32 ≤ (StaticRead.memory q a.exit).length
    rw [StaticRead.memory_length site.room]
    exact Nat.le_trans site.room (StaticRead.padded q)
  · intro bound
    change (StaticRead.memory q a.exit).length ≤ 64
    rw [StaticRead.memory_length site.room]
    unfold EVM.words
    omega

abbrev Continuation := Process → Nat → Option Outcome

def settle (j : State) (q : Process) (xs : List Nat) (ex : Exit)
    (cont : Continuation) : Option Outcome :=
  match PeerCall.result ex with
  | none => if q.env.gas < 32 then some ⟨j,.exception,0,q.observations⟩
            else some ⟨j,.reverted [],q.env.gas-32,q.observations⟩
  | some x => if q.env.gas < 27 then some ⟨j,.exception,0,q.observations⟩
              else cont (PeerCall.proceed q xs) x

def invoke (j : State) (q : Process) (target : Address) (args : Bytes) (xs : List Nat)
    (cont : Continuation) : Option Outcome :=
  if q.env.gas < StaticRead.fee q target then some ⟨j,.exception,0,q.observations⟩
  else if q.journal.depth+1 > 1024 then settle j (StaticRead.declined q target xs) xs .refused cont
  else (run (StaticRead.entry q target) (StaticRead.child q target args)).bind
    (fun a => settle j (StaticRead.finish q target args xs a) xs a.exit cont)

private theorem replace (j : State) (cont : Continuation) (ex : Exit)
    (next : ∀ x, PeerCall.result ex = some x →
      eval j (PeerCall.proceed q xs) = cont (PeerCall.proceed q xs) x) :
    PeerCall.settle j q xs ex = settle j q xs ex cont := by
  unfold PeerCall.settle settle
  cases h : PeerCall.result ex with
  | none => rfl
  | some x => simp only [Option.isSome_some,↓reduceIte,next x h]

theorem checked (site : StaticRead.Site q target args xs)
    (guard : PeerCall.Guard (image q) q.cpu.pc reject) (j : State) (cont : Continuation)
    (next : ∀ p x, Received q p xs x → eval j p = cont p x) :
    eval j q = invoke j q target args xs cont := by
  rw [site.checkedWord guard]
  unfold invoke
  split
  · rfl
  split
  · rfl
  cases ran : run (StaticRead.entry q target) (StaticRead.child q target args) with
  | none => rfl
  | some a => exact replace j cont a.exit fun x ok => next _ x (received site ran ok)

theorem blocked (gate : Gate.Installed (q.journal.ledger.code q.env.owner) reject)
    (busy : Gate.locked q.journal q.env.owner)
    (ran : run (StaticRead.entry q target) (StaticRead.child q target args) = some a) :
    Gate.Covered q.env.owner (StaticRead.entry q target) (StaticRead.child q target args) a ∧
    ∀ o ∈ (⟨.staticCall,StaticRead.child q target args,a.exit,a.gasLeft⟩ :: a.observed),
      Gate.Blocked q.env.owner o := by
  have tree := Gate.covered (pool := q.env.owner) (d := reject) (j := StaticRead.entry q target)
    gate busy (fun h => h) ran
  exact ⟨tree,tree.observations .staticCall⟩

end FormalEVM.IR.Auto.StaticWord
