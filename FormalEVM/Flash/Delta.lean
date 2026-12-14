import FormalEVM.Flash.Profile

namespace FormalEVM.Flash.Client
open World World.Execution World.Calls
open DSL.Examples.Token
variable [ClientSite]
theorem borrowerNonzero : borrowerSite ≠ 0 := fun h => borrowerNZ (congrArg Fin.val h)
attribute [local simp high] borrowerNonzero borrowerNZ borrowerDistinct poolDistinct
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

def transfer (src dst n : Nat) : EVM.Storage.Log :=
  ⟨30,[Token.eventTopic "Transfer",src,dst],EVM.write 32 n⟩

def permit := limit borrowerId 256

structure Shift (s t : DSL.State) (src dst n charged : Nat) : Prop where
  debit : t (bal src) + n = s (bal src)
  credit : t (bal dst) = s (bal dst) + n
  limit : t permit = if s permit = unlimited then unlimited else s permit - charged
  covered : charged ≤ s permit
  others : ∀ key, key ≠ bal src → key ≠ bal dst → key ≠ permit → t key = s key

variable {s t : DSL.State} {n src dst : Nat} {events : List DSL.Effect}

private theorem applySend (pre : DSL.Examples.Token.invariant s) (word : n < EVM.modulus)
    (ok : DSL.Examples.Token.admits "transfer" (sendContext s 256 borrowerId n false) []
      ⟨.success 1,events⟩ t) : Shift s t 256 borrowerId n 0 ∧ events = [.log "Transfer" [256,borrowerId,n]] := by
  obtain ⟨out,next⟩ := (transfer_iff pre (by decide) borrowerBound word).mp ok
  have enough : n ≤ s (bal 256) := by
    apply Classical.byContradiction
    intro low
    simp [sendPlan,low] at out
  have logs : events = [.log "Transfer" [256,borrowerId,n]] := by simpa [sendPlan,enough] using out
  have post : t = DSL.move s (bal 256) (bal borrowerId) n := by simpa [sendNext,enough] using next
  refine ⟨⟨?_,?_,?_,Nat.zero_le _,?_⟩,logs⟩
  · simp [post,DSL.move,DSL.credit,DSL.replace,bal]
    exact Nat.sub_add_cancel enough
  · simp [post,DSL.move,DSL.credit,DSL.replace,bal]
  · split
    next h => simpa [post,DSL.move,DSL.credit,DSL.replace,bal,permit,limit] using h
    · simp [post,DSL.move,DSL.credit,DSL.replace,bal,permit,limit]
  · intro key a b _
    simp [post,DSL.move,DSL.credit,DSL.replace,Ne.symm a,Ne.symm b]

private theorem applyPay (pre : DSL.Examples.Token.invariant s) (word : n < EVM.modulus)
    (ok : DSL.Examples.Token.admits "transferFrom" (fromContext s borrowerId 256 256 n false) []
      ⟨.success 1,events⟩ t) : Shift s t borrowerId 256 n n ∧ events = [.log "Transfer" [borrowerId,256,n]] := by
  obtain ⟨out,next⟩ := (transferFrom_iff pre (by decide) borrowerBound (by decide) word).mp ok
  have allowed : n ≤ s (limit borrowerId 256) := by
    apply Classical.byContradiction
    intro low
    simp [fromPlan,low] at out
  have enough : n ≤ s (bal borrowerId) := by
    apply Classical.byContradiction
    intro low
    by_cases free : n = 0 ∨ s (limit borrowerId 256) = unlimited <;>
      simp [fromPlan,sendPlan,low,allowed,free] at out
  have logs : events = [.log "Transfer" [borrowerId,256,n]] := by
    by_cases free : n = 0 ∨ s (limit borrowerId 256) = unlimited <;>
      simpa [fromPlan,sendPlan,enough,allowed,free] using out
  have post : t = DSL.move (spend s borrowerId 256 n) (bal borrowerId) (bal 256) n := by
    simpa [fromNext,enough,allowed] using next
  refine ⟨⟨?_,?_,?_,allowed,?_⟩,logs⟩
  · rw [post]
    unfold spend
    dsimp only
    split <;> simp [DSL.move,DSL.credit,DSL.replace,bal,limit] <;> exact Nat.sub_add_cancel enough
  · rw [post]
    unfold spend
    dsimp only
    split <;> simp [DSL.move,DSL.credit,DSL.replace,bal,limit]
  · unfold permit limit
    by_cases nz : n = 0 <;> by_cases free : s (.relation "limit" borrowerId 256) = unlimited <;>
      simp [post,spend,DSL.move,DSL.credit,DSL.replace,bal,limit,nz,free]
  · intro key a b d
    rw [post]
    unfold spend
    dsimp only
    unfold permit at d
    split <;> simp [DSL.move,DSL.credit,DSL.replace,Ne.symm a,Ne.symm b,Ne.symm d]

omit [ClientSite] in
private theorem event {e : EVM.Storage.Env} {st : EVM.Storage.State} {logs : List EVM.Storage.Log}
    (self : e.self = 30)
    (h : Token.Trace e st [.log "Transfer" [src,dst,n]] logs) :
    logs = st.logs ++ [transfer src dst n] := by
  cases h
  rw [self]
  rfl

variable {k : Token.Scope} {z : Nat} {p q : Process} {c : Route}
  {j : State} {f : Frame}

theorem Request.delta (h : Request k s t j f n p) (word : n < EVM.modulus) :
    Shift s t 256 borrowerId n 0 ∧
    p.journal.ledger.state.logs = j.ledger.state.logs ++ [transfer 256 borrowerId n] := by
  obtain ⟨x,y,_,read,sent,rfl⟩ := h
  obtain ⟨shift,logs⟩ := applySend read.asset.valid.valid.1 word sent.dsl
  have events := sent.logs
  rw [logs] at events
  have post := event rfl events
  exact ⟨shift,post.trans (congrArg (· ++ [transfer 256 borrowerId n]) read.logs)⟩

theorem Paid.delta (h : Paid k s t z c p q) (ready : Ready k s z p) :
    Shift s t borrowerId 256 c.amount c.amount ∧
    q.journal.ledger.state.logs = p.journal.ledger.state.logs ++ [transfer borrowerId 256 c.amount] := by
  obtain ⟨r,a,logs,_,receipt,after,_⟩ := h.paid
  have ok : DSL.Examples.Token.admits "transferFrom"
      (fromContext s (c.child p).sender.val 256 256 (arg (Pure.input (c.child p)) 4) false) []
      ⟨.success 1,logs⟩ t := receipt.child
  rw [h.argument,show (c.child p).sender.val = borrowerId from congrArg Fin.val ready.owner] at ok
  have word : c.amount < EVM.modulus := h.argument ▸ EVM.read_lt 32 _
  obtain ⟨shift,data⟩ := applyPay ready.asset.valid.valid.1 word ok
  have events := receipt.logs
  rw [data] at events
  have post := event rfl events
  rw [c.entry] at post
  rw [after]
  exact ⟨shift,post⟩

end FormalEVM.Flash.Client
