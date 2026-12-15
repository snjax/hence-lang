import FormalEVM.IR.Auto.Batch.RoleHistory

namespace FormalEVM.IR.Auto.Batch.Timed.TestRoleHistory
open EVM World.Execution DSL.Fixed Coverage FrameProof
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

-- The constructor chooses the token. The next request can occur in another
-- transaction, after an arbitrary number of invocations without children.
def methods : List (Endpoint Nat) :=
  [action "pay" [] (fun s c => show DSL.Fixed.Flow (DSL.Fixed.Result Nat) from do
     transfer s c.sender 1
     pure ⟨s,[],[]⟩),
   action "check" [] (fun s c => show DSL.Fixed.Flow (DSL.Fixed.Result Nat) from do
     let _ ← readWord s "balanceOf" [c.sender]
     pure ⟨s,[],[]⟩),
   action "idle" [] (fun s _ => show DSL.Fixed.Flow (DSL.Fixed.Result Nat) from pure ⟨s,[],[]⟩)]

def targets (s : Nat) := [s]
def roles : List (List Header) :=
  [[⟨"transfer",[.scalar .address,.scalar .uint],[.scalar .bool],false⟩,
    ⟨"balanceOf",[.scalar .address],[.scalar .uint],true⟩]]

theorem routed : Routes roles targets methods := by
  verify_routes methods with targets and roles [readWord,transfer,send,unchanged]

theorem fixed : FixedPeers targets methods := by
  verify_peers methods with targets [readWord,transfer,send,unchanged] [readWord,transfer,send,unchanged]

example {init rt plan ctor encode inv router events gs ready}
    (cert : Certified init rt plan ctor encode inv router events methods gs ready)
    (providers : Remote.Supplies roles [Token.code]) :
    TokenHistory init rt plan ctor targets [Token.code] :=
  cert.tokenHistory fixed routed providers (by decide +kernel)

-- The bytecode and the query header are both part of the check. A
-- terminating local runtime is insufficient for a mutable token role.
example : Calls.checkRoles roles [[0]] = false := by decide +kernel
def short : List (List Header) :=
  [[⟨"transfer",[.scalar .address,.scalar .uint],[.scalar .bool],false⟩]]
example : True := by
  fail_if_success
    have stale : Routes short targets methods := by
      verify_routes methods with targets and short [readWord,transfer,send,unchanged]
  trivial

variable {id : World.Address} {ps : Calls.Peers} {keys : Calls.Keys}
    {before after : Calls.Books} {pay read : Calls.Visit} {a b : Outcome}
    {receipts : List Outcome} {groups : List (List Calls.Visit)}
    (statement : Calls.Statements ps keys id (a :: b :: receipts)
      ([pay] :: [read] :: groups) before after)
    (write : pay.request.method.view = false) (paid : pay.outcome.exit.success = true)
    (token : read.entry.ledger.code read.frame.codeAt = Token.code)
    (getter : read.request.method.view = true)

-- The first transfer returned true but the enclosing invocation reverted.
-- Its transfer certificate is still available. The next balance query sees
-- the original token state even when a new transaction has been opened.
include statement write paid token getter in
example (aborted : a.exit.success = false) :
    (∃ t m, Calls.Payment (keys pay.frame.owner) pay.request pay.entry pay.frame pay.outcome
      (before pay.frame.owner) t m) ∧
    Calls.ReadOutcome read.request (before read.frame.owner) read.entry read.frame read.outcome := by
  obtain ⟨⟨_,within⟩,_,more⟩ := statement.reverted aborted
  obtain ⟨t,m,_,effect,_⟩ := within.payment write paid
  obtain ⟨_,query,_,_⟩ := more.first
  exact ⟨⟨_,_,effect⟩,(query.query token getter).1⟩

-- A successful parent commits the same child's payment. When the next
-- invocation reads this token the query uses precisely its new book.
include statement write paid token getter in
example (ok : a.exit.success = true) (same : read.frame.owner = pay.frame.owner) :
    ∃ t m, Calls.Payment (keys pay.frame.owner) pay.request pay.entry pay.frame pay.outcome
      (before pay.frame.owner) t m ∧
      Calls.ReadOutcome read.request t read.entry read.frame read.outcome := by
  obtain ⟨_,within,_,more⟩ := statement.committed ok
  obtain ⟨t,m,_,effect,done⟩ := within.payment write paid
  cases done
  obtain ⟨_,query,_,_⟩ := more.first
  have reply := (query.query token getter).1
  rw [show Calls.put before pay.frame.owner t read.frame.owner = t from ite_eq_left same] at reply
  exact ⟨_,_,effect,reply⟩

-- Do not silently advance the book on an outer failure.
example (out : Outcome) (failed : out.exit.success = false)
    (different : before ≠ after) : Calls.settle out before after ≠ after := by
  simpa [Calls.settle,failed] using different

example {out : Outcome} {entry : State} {f : World.Frame}
    (ran : World.Execution.run entry f = some out) (localOnly : out.observed = []) :
    Remote.Off f.owner entry out.pending := Remote.Off.unobserved ran localOnly

example {ledger : State} (base : Calls.Aligned ps keys id ledger before) :
    ∃ last, Calls.Statements ps keys id [] [] before last ∧ Calls.Aligned ps keys id ledger last :=
  Calls.Sessions.replay .nil base (by simp [Calls.Enough])

end FormalEVM.IR.Auto.Batch.Timed.TestRoleHistory
