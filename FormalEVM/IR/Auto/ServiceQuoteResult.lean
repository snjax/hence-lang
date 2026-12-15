import FormalEVM.IR.Auto.ServicePriceInputs
import FormalEVM.IR.Auto.StaticWord
import FormalEVM.Market.Exact.Read

/-! Relocatable cut points for exchange calls. A continuation sees the actual
    child receipt, including observations, and the metered process after the
    successful jump. No assumption on the token's implementation is used. -/
namespace FormalEVM.IR.Auto
open EVM World.Execution
open World hiding Bytes
open Market
open DSL.Exchange (Direction Exact ordered)
open ServiceReserve (atQuery)
open ServicePriceInputs (amount charge)
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

variable {code : Bytes} {p b : Process} {token : Address} {queryAt reject exit head n : Nat}
  {s : ServiceReserve.Site} {xs : List Nat} {locks : ServiceReserve.Sites}
  {sites : ServicePriceInputs.Sites}

namespace ServiceQuoteResult

structure Context (code : Bytes) (p : Process) (token : Address) (b : Process) : Prop where
  img : image b = code
  snap : snapshot b = snapshot p
  size : b.cpu.memory.length = 64
  rw : b.env.readOnly = false
  busy : Gate.locked b.journal b.env.owner
  slot : (project b.journal b.env.owner).current 0 = token.val
  frame : b.env = {p.env with gas := b.env.gas}

structure Answer (code : Bytes) (p : Process) (token : Address) (queryAt : Nat)
    (s : ServiceReserve.Site) (head : Nat) (xs : List Nat) (b : Process) (n : Nat)
    : Prop extends Context code p token b where
  receipt : let q := atQuery p queryAt s head xs
    ∃ a, run (Query.entry q token) (Query.child q token) = some a ∧
      PeerCall.result a.exit = some n ∧ b = Query.back q token head s.reserve xs a ∧
      Query.Preserved q b token head s.reserve xs a n

/-- The reserve is the word actually loaded from the 64-byte buffer. -/
def readReserve (j : State) (p : Process) (token : Address) (queryAt : Nat)
    (s : ServiceReserve.Site) (head : Nat) (xs : List Nat) (cont : StaticWord.Continuation) :=
  let q := atQuery p queryAt s head xs
  if p.env.readOnly then some ⟨j,.exception,0,p.observations⟩
  else if p.env.gas < 122 then some ⟨j,.exception,0,p.observations⟩
  else if q.env.gas < Query.fee q then some ⟨j,.exception,0,p.observations⟩
  else Market.Exact.query j q token head s.reserve xs fun b => cont b (read 32 b.cpu.memory)

private theorem snapshot_eq {q : Process} {ret : Nat} {a : Outcome}
    (h : Query.Preserved q b token head ret xs a n) : snapshot b = snapshot q := by
  unfold snapshot
  rw [h.ledger,h.frame]
  rfl

end ServiceQuoteResult
open ServiceQuoteResult

theorem ServiceReserve.Checked.withContinuation (h : ServiceReserve.Checked code queryAt reject s)
    (img : image p = code) (cpu : p.cpu = ⟨s.acquire,head::xs,[]⟩)
    (asset : (project p.journal p.env.owner).current 0 = token.val)
    (width : xs.length ≤ 1016) (j : State) (cont : StaticWord.Continuation)
    (resume : ∀ b n, Answer code p token queryAt s head xs b n →
      World.Execution.eval j b = cont b n) :
    World.Execution.eval j p = readReserve j p token queryAt s head xs cont := by
  rw [h.eval img cpu asset width j]
  unfold ServiceReserve.outcome readReserve
  dsimp only
  split
  · rfl
  next rw =>
    split
    · rfl
    split
    · rfl
    apply Market.Exact.read
    intro a n ran ok b
    obtain ⟨back,size,busy⟩ := ServiceReserve.response ran ok
    rw [back.mload]
    refine resume b n ⟨⟨back.image.trans img,?_,size,
      back.readOnly.trans (Bool.eq_false_iff.mpr rw),?_,?_,back.frame⟩,a,ran,ok,rfl,back⟩
    · exact snapshot_eq (q := atQuery p queryAt s head xs) back
    · rw [back.owner]
      exact busy
    · rw [back.storage]
      exact asset

namespace ServiceQuoteResult

def quote (d : Snapshot) (dir : Direction) (e : Exact) (r : Nat) :=
  ordered dir e (d.balance-d.input.value) r (amount d dir e)

def advance (b : Process) (resume cost x head : Nat) (xs : List Nat) :=
  next b cost ⟨resume,x::head::xs,b.cpu.memory⟩ b.journal

/-- Successful price result at the exact PC consumed by the limit check.
    The receipt also relates the journal, return data and charged gas to the
    token call, independently of the kind of stack saved on entry. -/
structure Ready (code : Bytes) (p : Process) (token : Address)
    (queryAt reject exit : Nat) (s : ServiceReserve.Site) (resume : Nat)
    (dir : Direction) (e : Exact) (head : Nat) (xs : List Nat) (b : Process) (x : Nat)
    : Prop extends Context code p token b where
  cpu : b.cpu = ⟨resume,x::head::xs,b.cpu.memory⟩
  result : quote (snapshot p) dir e (read 32 b.cpu.memory) = .success x
  fit : x < modulus
  receipt : let cost := charge reject exit dir e (.success x)
    ∃ q, Answer code p token queryAt s head xs q (read 32 b.cpu.memory) ∧
      cost ≤ q.env.gas ∧ b = advance q resume cost x head xs

def priced (j : State) (d : Snapshot) (dir : Direction) (e : Exact)
    (reject exit resume head : Nat) (xs : List Nat) (cont : StaticWord.Continuation) :
    StaticWord.Continuation := fun b n =>
  let result := quote d dir e n
  let cost := charge reject exit dir e result
  match result with
  | .failure _ => Gate.rejected j b (cost+5)
  | .success x => Market.Exact.low j b cost (cont (advance b resume cost x head xs) x)

def outcome (j : State) (p : Process) (token : Address)
    (queryAt reject exit : Nat) (s : ServiceReserve.Site) (resume : Nat)
    (dir : Direction) (e : Exact) (head : Nat) (xs : List Nat) (cont : StaticWord.Continuation) :=
  readReserve j p token queryAt s head xs
    (priced j (snapshot p) dir e reject exit resume head xs cont)

theorem Answer.word (h : Answer code p token queryAt s head xs b n) :
    read 32 b.cpu.memory = n := by
  obtain ⟨_,_,_,_,back⟩ := h.receipt
  exact back.mload

theorem Answer.advance {resume x : Nat} {dir : Direction} {e : Exact}
    (h : Answer code p token queryAt s head xs b n) (ok : quote (snapshot p) dir e n = .success x)
    (paid : charge reject exit dir e (.success x) ≤ b.env.gas) :
    Ready code p token queryAt reject exit s resume dir e head xs
      (ServiceQuoteResult.advance b resume (charge reject exit dir e (.success x)) x head xs) x := by
  refine ⟨⟨h.img,h.snap,h.size,h.rw,h.busy,h.slot,?_⟩,rfl,?_,?_,b,?_,paid,rfl⟩
  · let left := b.env.gas - charge reject exit dir e (.success x)
    exact congrArg (fun f : World.Frame => {f with gas := left}) h.frame
  · change quote (snapshot p) dir e (read 32 b.cpu.memory) = _
    rw [h.word]
    exact ok
  · unfold quote at ok
    rw [Exchange.Trade.same] at ok
    exact Market.Direct.quoteFits ok
  · exact h.word.symm ▸ h

end ServiceQuoteResult

/-- Any gas budget, either reserve order and either exactness. Only the
    successful price invokes the continuation. A failed price still pays
    for the rejecting branch or exhausts the frame's remaining gas. -/
theorem ServicePriceInputs.Certificate.direct
    (h : ServicePriceInputs.Certificate code queryAt reject exit locks sites)
    (dir : Direction) (e : Exact)
    (img : image p = code) (cpu : p.cpu = ⟨(locks dir e).acquire,head::xs,[]⟩)
    (asset : (project p.journal p.env.owner).current 0 = token.val)
    (width : xs.length ≤ 1016)
    (bound : (snapshot p).balance < modulus)
    (paid : (snapshot p).input.value ≤ (snapshot p).balance)
    (free : dir = .tokenToEth → (snapshot p).input.value = 0)
    (pos : 0 < amount (snapshot p) dir e)
    (j : State) (cont : StaticWord.Continuation)
    (resume : ∀ b x, Ready code p token queryAt reject exit (locks dir e) (sites dir e).resume
      dir e head xs b x → eval j b = cont b x) :
    eval j p = outcome j p token queryAt reject exit (locks dir e) (sites dir e).resume
      dir e head xs cont := by
  unfold outcome
  apply (h.reader.site dir e).withContinuation img cpu asset width j
  intro b n ans
  obtain ⟨a,ran,ok,back,_⟩ := ans.receipt
  have path := (h.fromAnswer dir e img width bound paid free pos ran ok).2
  rw [←back] at path
  unfold priced quote
  cases result : ordered dir e ((snapshot p).balance-(snapshot p).input.value) n
      (amount (snapshot p) dir e) with
  | failure _ =>
    rw [result] at path
    have deny : Gate.Deny (image b) reject := ans.img.symm ▸ (h.reader.site dir e).gate.deny
    refine Gate.Deny.linear (d:=reject) ?_ path rfl ?_ j
    · exact deny
    · simp; omega
  | success x =>
    rw [result] at path
    dsimp only [Market.Exact.low]
    split
    · exact path.low (by assumption) j
    next enough =>
      have fuel := Nat.le_of_not_lt enough
      exact (path.paid fuel j).trans (resume _ x (ans.advance result fuel))

end FormalEVM.IR.Auto
