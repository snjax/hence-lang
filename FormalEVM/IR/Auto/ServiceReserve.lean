import FormalEVM.IR.Auto.ServiceQuery
import FormalEVM.World.GateWrites

/-! Relocatable acquire and reserve-reader calls. A route supplies the
    acquire PC and the stack it reaches. All transfer destinations are
    checked against the same bytes as the shared quotation routine. -/
namespace FormalEVM.IR.Auto.ServiceReserve
open EVM World.Execution
open World hiding Bytes
open Market
open DSL.Exchange (Direction Exact)

set_option maxRecDepth 16000
set_option maxHeartbeats 900000

structure Site where
  acquire : Nat
  reserve : Nat

abbrev Sites := Direction → Exact → Site

def check (code : Bytes) (queryAt : Nat) (s : Site) : Bool :=
  Region.sees code s.acquire [.lit 1 1, .op 0x5f, .op 0x5d, .lit 2 s.reserve,
    .op 0x90, .lit 2 queryAt, .op 0x56] &&
  decide (s.reserve = s.acquire + 12 ∧ s.reserve ∈ jumpdests code ∧ queryAt ∈ jumpdests code)

def checks (code : Bytes) (queryAt : Nat) (sites : Sites) : Bool :=
  check code queryAt (sites .ethToToken .input) && check code queryAt (sites .ethToToken .output) &&
  check code queryAt (sites .tokenToEth .input) && check code queryAt (sites .tokenToEth .output)

structure Checked (code : Bytes) (queryAt reject : Nat) (s : Site) : Prop where
  acquire : Gate.Acquire code s.acquire
  resume : s.reserve = s.acquire + 12
  valid : s.reserve ∈ jumpdests code
  path : ∀ (d : Snapshot) (x : Nat) (xs : List Nat), xs.length ≤ 1016 →
    ReadPath code d ⟨s.acquire+4,x::xs,[]⟩ 17 ⟨queryAt,x::s.reserve::xs,[]⟩
  gate : Gate.Installed code reject
  query : ∃ reply exit, ServiceQuotes.balance code queryAt reply exit reject = true

structure Certificate (code : Bytes) (queryAt reject : Nat) (sites : Sites) : Prop where
  site : ∀ d e, Checked code queryAt reject (sites d e)

variable {code : Bytes} {queryAt reject : Nat} {s : Site} {p : Process}
  {token : Address} {x n : Nat} {xs : List Nat} {a : Outcome}

theorem checked {reply exit : Nat} (ok : check code queryAt s = true)
    (gate : Gate.Installed code reject)
    (query : ServiceQuotes.balance code queryAt reply exit reject = true) :
    Checked code queryAt reject s := by
  simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨push,one⟩,key,store,⟨ret,rv⟩,swap,⟨jump,qv⟩,go,_⟩,aligned,valid,dest⟩ := ok
  refine ⟨⟨push,one,key,store⟩,aligned,valid,?_,gate,reply,exit,query⟩
  intro d x xs width
  refine ReadPath.first (ReadPath.push2 _ ret rv (by simp; omega)) (by decide) ?_
  refine ReadPath.first (ReadPath.swap swap (by simp; omega)) (by decide) ?_
  refine ReadPath.first (ReadPath.push2 _ jump qv (by simp; omega)) (by decide) ?_
  exact ReadPath.jump go dest (by simp; omega)

theorem certify {raw deps plan ts receiver hs rs routes reply exit sites}
    (prices : ServiceQuotes.Certificate raw deps code plan ts receiver hs rs routes queryAt reply exit)
    (ok : checks code queryAt sites = true) :
    Certificate code queryAt (GatedBucket.rejectPC plan) sites := by
  simp only [checks,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨ei,eo⟩,ti⟩,to'⟩ := ok
  constructor
  intro d e
  apply checked _ (GatedBucket.installed prices.decoded.admission.router.checked) prices.query
  cases d <;> cases e
  · exact ei
  · exact eo
  · exact ti
  · exact to'

def atQuery (p : Process) (queryAt : Nat) (s : Site) (x : Nat) (xs : List Nat) : Process :=
  next (Gate.acquire p) 17 ⟨queryAt,x::s.reserve::xs,[]⟩ (Gate.acquire p).journal

/-- Exact gas and failure boundaries up to the continuation. The child is
    executed with the lock held. A missing child result propagates through
    Query.invoke, which also checks the ABI before returning control. -/
def outcome (j : State) (p : Process) (token : Address) (queryAt : Nat) (s : Site)
    (x : Nat) (xs : List Nat) : Option Outcome :=
  let q := atQuery p queryAt s x xs
  if p.env.readOnly then some ⟨j,.exception,0,p.observations⟩
  else if p.env.gas < 122 then some ⟨j,.exception,0,p.observations⟩
  else if q.env.gas < Query.fee q then some ⟨j,.exception,0,p.observations⟩
  else Query.invoke j q token x s.reserve xs

theorem Checked.eval (h : Checked code queryAt reject s) (img : image p = code)
    (cpu : p.cpu = ⟨s.acquire,x::xs,[]⟩)
    (asset : (project p.journal p.env.owner).current 0 = token.val)
    (width : xs.length ≤ 1016) (j : State) :
    eval j p = outcome j p token queryAt s x xs := by
  have lock : Gate.Acquire (image p) p.cpu.pc := by rw [img,cpu]; exact h.acquire
  have room : p.cpu.stack.length ≤ 1022 := by rw [cpu]; simp; omega
  unfold outcome
  dsimp only
  split
  · exact lock.static room (by assumption) j
  next rw =>
    have path : Gate.Linear p 122 (atQuery p queryAt s x xs) := by
      refine (lock.path_rw room (Bool.eq_false_iff.mpr rw)).trans (more := 17) ?_
      apply h.path (snapshot p) x xs width (Gate.acquire p) img rfl
      change {p.cpu with pc := p.cpu.pc+4} = _
      rw [cpu]
    split
    · exact path.low (by assumption) j
    next paid =>
      rw [path.paid (Nat.le_of_not_lt paid) j]
      obtain ⟨_,_,query⟩ := h.query
      exact ServiceQuotes.invoke (p := atQuery p queryAt s x xs)
        query h.gate img rfl rfl rfl asset width h.valid j

theorem request (p : Process) (token : Address) (queryAt : Nat) (s : Site) (x : Nat)
    (xs : List Nat) :
    let q := atQuery p queryAt s x xs
    Request.Binds q (Request.read token p.env.owner) (Query.child q token) :=
  Request.balance _ _

/-- The response word describes what the child returned, with no assumption
    about its implementation. The same lock protects the continuation. -/
theorem response (ran : run (Query.entry (atQuery p queryAt s x xs) token)
      (Query.child (atQuery p queryAt s x xs) token) = some a)
    (ok : PeerCall.result a.exit = some n) :
    let q := atQuery p queryAt s x xs
    let b := Query.back q token x s.reserve xs a
    Query.Preserved q b token x s.reserve xs a n ∧
    b.cpu.memory.length = 64 ∧ Gate.locked b.journal p.env.owner := by
  have h := Query.preserved ran ok x s.reserve xs
  refine ⟨h,h.size (by change 0 ≤ 64; decide),?_⟩
  have lock := h.locked.mpr (Gate.acquired p)
  rw [h.owner] at lock
  exact lock

/-- The bytecode installed at the owner must be covered by the gate too.
    This condition is explicit because a frame can delegate to other code. -/
theorem Checked.blocked (h : Checked code queryAt reject s)
    (owner : p.journal.ledger.code p.env.owner = code)
    (ran : run (Query.entry (atQuery p queryAt s x xs) token)
      (Query.child (atQuery p queryAt s x xs) token) = some a) :
    let q := atQuery p queryAt s x xs
    Gate.Covered p.env.owner (Query.entry q token) (Query.child q token) a ∧
    ∀ o ∈ (⟨.staticCall,Query.child q token,a.exit,a.gasLeft⟩ :: a.observed),
      Gate.Blocked p.env.owner o :=
  Query.blocked (d := reject) (p := atQuery p queryAt s x xs)
    (by change Gate.Installed (p.journal.ledger.code p.env.owner) _; rw [owner]; exact h.gate)
    (Gate.acquired p) ran

end FormalEVM.IR.Auto.ServiceReserve
