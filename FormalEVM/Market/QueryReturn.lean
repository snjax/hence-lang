import FormalEVM.Market.Layout
import FormalEVM.Market.Query
import FormalEVM.Market.Guards
import FormalEVM.World.GateSites

/-! Full balance query from the shared JUMPDEST at `Layout.query` through the
    checked result and SWAP1 JUMP. The external code need not be an ERC-20.
    A successfully decoded amount describes the reply, not its truth. -/
namespace FormalEVM.Market.Query
open World World.Execution
set_option maxRecDepth 16000
set_option maxHeartbeats 850000

def entry (p : Process) (token : Address) := StaticRead.entry (ready p) token

def child (p : Process) (token : Address) :=
  StaticRead.child (ready p) token (Balance.query p.env.owner)

def finish (p : Process) (token : Address) (x ret : Nat) (xs : List Nat) (a : Outcome) :=
  StaticRead.finish (ready p) token (Balance.query p.env.owner) (x::ret::xs) a

def back (p : Process) (token : Address) (x ret : Nat) (xs : List Nat) (a : Outcome) :=
  Gate.back (finish p token x ret xs a) ret (x::xs) 38

def invoke (j : State) (p : Process) (token : Address) (x ret : Nat) (xs : List Nat) :
    Option Outcome :=
  let q := ready p
  if q.env.gas < StaticRead.fee q token then some ⟨j,.exception,0,q.observations⟩
  else if q.journal.depth+1 > 1024 then
    Gate.rejected j (StaticRead.declined q token (x::ret::xs)) 32
  else (run (entry p token) (child p token)).bind
    (fun a => Gate.settle j (finish p token x ret xs a) ret (x::xs)
      (PeerCall.result a.exit).isSome 27 11)

variable {p : Process} {token : Address} {x ret n : Nat} {xs : List Nat} {a : Outcome}

theorem checked (img : image p = code) (pc : p.cpu.pc = Layout.query)
    (stack : p.cpu.stack = x::ret::xs)
    (asset : (project p.journal p.env.owner).current 0 = token.val)
    (width : xs.length ≤ 1016) (valid : ret ∈ EVM.jumpdests code) (j : State) :
    eval j p = if p.env.gas < fee p then some ⟨j,.exception,0,p.observations⟩
      else invoke j p token x ret xs := by
  have room : p.cpu.stack.length ≤ 1018 := by rw [stack]; simp; omega
  have path := prepare img pc room
  split
  · exact path.low (by assumption) j
  next paid =>
    have h := site img asset room
    rw [stack] at h
    have same : image (ready p) = code := img
    have g : StaticRead.WordGuard (image (ready p)) (ready p).cpu.pc Layout.reject := by
      rw [same]; exact Guards.balance
    rw [path.paid (Nat.le_of_not_lt paid) j]
    exact h.returnedWord g (same.symm ▸ valid) j

theorem readyLedger (p : Process) : (ready p).journal.ledger = p.journal.ledger :=
  by
    have h := congrArg Calls.Journal.ledger (patch_project p.journal p.env.owner)
    exact h

/-- Exact guarantee when the read branch proceeds to the caller's return address.
    The active frame is unchanged apart from gas. Only the warmth sets may
    differ on return. -/
structure Preserved (p q : Process) (token : Address) (x ret : Nat) (xs : List Nat)
    (a : Outcome) (n : Nat) : Prop where
  pc : q.cpu.pc = ret
  stack : q.cpu.stack = x::xs
  mload : EVM.read 32 q.cpu.memory = n
  size : p.cpu.memory.length ≤ 64 → q.cpu.memory.length = 64
  frame : q.env = {p.env with gas := q.env.gas}
  gas : q.env.gas = p.env.gas -
    (fee p + StaticRead.fee (ready p) token + (StaticRead.grant (ready p) token - a.gasLeft) + 38)
  data : q.returnData = Calls.data a.exit
  ledger : q.journal.ledger = p.journal.ledger
  depth : q.journal.depth = p.journal.depth
  observations : q.observations = p.observations ++
    (⟨.staticCall,child p token,a.exit,a.gasLeft⟩ :: a.observed)
  static : ∀ o ∈ a.observed, o.frame.readOnly = true

variable {q : Process}

theorem preserved (ran : run (entry p token) (child p token) = some a)
    (ok : PeerCall.result a.exit = some n) (x ret : Nat) (xs : List Nat) :
    Preserved p (back p token x ret xs a) token x ret xs a n := by
  have trace : run (StaticRead.entry (ready p) token)
      (StaticRead.child (ready p) token (Balance.query p.env.owner)) = some a := ran
  refine ⟨rfl,rfl,PeerCall.word ok (ready p),?_,rfl,?_,rfl,
    (StaticRead.ledger trace (x::ret::xs)).trans (readyLedger p),rfl,rfl,
    (StaticRead.observed trace (x::ret::xs)).2⟩
  · intro small
    have len : (ready p).cpu.memory.length = 36 + (p.cpu.memory.length - 36) := by
      simp only [ready,applyStorage,payload,List.length_append,Balance.query_length,List.length_drop]
    change (StaticRead.memory (ready p) a.exit).length = 64
    rw [StaticRead.memory_length (by omega),len]
    unfold EVM.words
    omega
  · change (StaticRead.finish _ _ _ _ _).env.gas - 38 = _
    rw [StaticRead.exactGas trace,show (ready p).env.gas = p.env.gas - fee p from rfl]
    omega

theorem Preserved.owner (h : Preserved p q token x ret xs a n) : q.env.owner = p.env.owner :=
  by rw [h.frame]

theorem Preserved.sender (h : Preserved p q token x ret xs a n) : q.env.sender = p.env.sender :=
  by rw [h.frame]

theorem Preserved.value (h : Preserved p q token x ret xs a n) : q.env.value = p.env.value :=
  by rw [h.frame]

theorem Preserved.input (h : Preserved p q token x ret xs a n) : Pure.input q.env = Pure.input p.env :=
  by rw [h.frame]; rfl

theorem Preserved.readOnly (h : Preserved p q token x ret xs a n) :
    q.env.readOnly = p.env.readOnly := by rw [h.frame]

theorem Preserved.image (h : Preserved p q token x ret xs a n) :
    Execution.image q = Execution.image p := by rw [Execution.image,h.ledger,h.frame]; rfl

theorem Preserved.storage (h : Preserved p q token x ret xs a n) :
    (project q.journal q.env.owner).current = (project p.journal p.env.owner).current := by
  unfold project; rw [h.ledger,h.owner]

theorem Preserved.balance (h : Preserved p q token x ret xs a n) :
    q.journal.ledger.balance q.env.owner = p.journal.ledger.balance p.env.owner := by
  rw [h.ledger,h.owner]

theorem Preserved.locked (h : Preserved p q token x ret xs a n) :
    Gate.locked q.journal q.env.owner ↔ Gate.locked p.journal p.env.owner := by
  unfold Gate.locked; rw [h.ledger,h.owner]

theorem Preserved.free (h : Preserved p q token x ret xs a n) :
    q.journal.ledger.state.transient q.env.owner 0 = p.journal.ledger.state.transient p.env.owner 0 := by
  rw [h.ledger,h.owner]

theorem Preserved.calldata (h : Preserved p q token x ret xs a n) :
    q.env.data = p.env.data := by rw [h.frame]

theorem Preserved.logs (h : Preserved p q token x ret xs a n) :
    q.journal.ledger.state.logs = p.journal.ledger.state.logs := by rw [h.ledger]

theorem success (img : image p = code) (pc : p.cpu.pc = Layout.query)
    (stack : p.cpu.stack = x::ret::xs)
    (asset : (project p.journal p.env.owner).current 0 = token.val)
    (width : xs.length ≤ 1016) (valid : ret ∈ EVM.jumpdests code)
    (paid : fee p ≤ p.env.gas) (access : StaticRead.fee (ready p) token ≤ (ready p).env.gas)
    (depth : p.journal.depth+1 ≤ 1024)
    (ran : run (entry p token) (child p token) = some a)
    (ok : PeerCall.result a.exit = some n)
    (left : 38 ≤ (finish p token x ret xs a).env.gas) (j : State) :
    eval j p = eval j (back p token x ret xs a) ∧
    Preserved p (back p token x ret xs a) token x ret xs a n := by
  refine ⟨?_,preserved ran ok _ _ _⟩
  rw [checked img pc stack asset width valid,ite_eq_right (Nat.not_lt.mpr paid)]
  have safe : ¬((ready p).journal.depth+1 > 1024) := Nat.not_lt.mpr depth
  simp only [invoke,ite_eq_right (Nat.not_lt.mpr access),ite_eq_right safe,ran,
    Option.bind,Gate.settle,ok,Option.isSome_some,↓reduceIte]
  exact ite_eq_right (Nat.not_lt.mpr left)

/-- Includes all entered frames even if the response fails the ABI check. -/
theorem snapshot (ran : run (entry p token) (child p token) = some a) :
    Gate.Snapshot p.journal.ledger (entry p token) (child p token) a ∧
    Watched (Gate.Snapshot p.journal.ledger) (entry p token)
      (start (entry p token) (child p token)) a := by
  have same : (entry p token).ledger = p.journal.ledger := readyLedger p
  have all := Gate.staticRun ran rfl
  rw [same] at all
  exact all

/-- At an installed owner with a held gate, all reentries in the read
    subtree fail, including views on paths which later roll back. -/
theorem blocked {d : Nat} (gate : Gate.Installed (p.journal.ledger.code p.env.owner) d)
    (busy : Gate.locked p.journal p.env.owner)
    (ran : run (entry p token) (child p token) = some a) :
    Gate.Covered p.env.owner (entry p token) (child p token) a ∧
    ∀ o ∈ (⟨.staticCall,child p token,a.exit,a.gasLeft⟩ :: a.observed),
      Gate.Blocked p.env.owner o := by
  have same : (entry p token).ledger = p.journal.ledger := readyLedger p
  have held : Gate.locked (entry p token) p.env.owner := by
    unfold Gate.locked;rw [same];exact busy
  have tree := Gate.covered (d:=d) (by rw [same]; exact gate) held (fun h => h) ran
  exact ⟨tree,tree.observations .staticCall⟩

end FormalEVM.Market.Query
