import Hence.IR.Auto.Batch.ReadTotal

/-! Reusable strict read certification. No facts about a deployed contract
or observed output are used to establish forecast totality. -/
namespace Hence.Tests.StrictReads
open DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed.Calls
open ReadForecast JournalReplay.Participants FrameProof

def balance : Header := ⟨"balanceOf",[.scalar .address],[.scalar .uint],true⟩

def ask (peer owner : Nat) : Request := ⟨peer,balance,[owner]⟩

def read (q : Request) (fallback : Flow Nat) : Flow Nat :=
  .call q fun
    | .returned [n] => if n < 2^256 then .done n else .fail
    | _ => fallback

def one (fallback : Flow Nat) : Endpoint Nat :=
  query "funds" [] .uint fun peer c => read (ask peer c.self) fallback

def allowed (peer : Nat) (c : Context) (q : Request) := q = ask peer c.self

example : Endpoint.StrictReads allowed (one .fail) := by
  verify_strict_reads [allowed,read]

/-- A fault in a peer must terminate with an empty failure, even when
the provider can also produce a valid word. -/
example : ¬ Endpoint.StrictReads allowed (one (.done 1)) := by
  intro safe
  have path := safe 123 ⟨0,0,0⟩ (by decide) (by decide) []
  exact nomatch path.2.2.2.1

def hidden : Endpoint Nat :=
  query "check" [] .uint fun peer c => show Flow Nat from do
    let n ← read (ask peer c.self) .fail
    if n = 77 then .reason "unsupported" else .done n

example : ¬ Endpoint.StrictReads allowed hidden := by
  intro safe
  have path := safe 123 ⟨0,0,0⟩ (by decide) (by decide) []
  exact path.2.2.2.2 77

def refresh : Endpoint Nat :=
  ackAction "refresh" [.scalar .address] fun peer c who => show Flow (Result Nat) from do
    let a ← read (ask peer c.self) .fail
    let b ← read (ask peer who) .fail
    if b < a then
      let z ← read (ask peer c.sender) .fail
      return {state := z}
    return {state := b}

def policy (peer : Nat) (_ : Context) (q : Request) :=
  q.target = peer ∧ q.method = balance

theorem checked : Endpoint.StrictReads policy refresh := by
  verify_strict_reads [policy,ask,read]

-- Leaving one branch out of the policy, reading a mutable method or
-- supplying a non-address must all prevent a certificate.
example : True := by
  fail_if_success
    have : Endpoint.StrictReads allowed (one (.done 1)) := by
      verify_strict_reads [allowed,read]
  fail_if_success
    have : Endpoint.StrictReads allowed hidden := by
      verify_strict_reads [allowed,read]
  fail_if_success
    have : Endpoint.StrictReads allowed (query "wrong" [] .uint fun peer c =>
        read (ask (peer + 1) c.self) .fail) := by
      verify_strict_reads [allowed,ask,read]
  fail_if_success
    have : Endpoint.StrictReads allowed refresh := by
      verify_strict_reads [allowed,ask,read]
  fail_if_success
    have : Endpoint.StrictReads (fun _ _ _ => True)
        (query (σ:=Nat) "x" [] .uint fun peer c =>
          read ⟨peer,{balance with «view» := false},[c.self]⟩ .fail) := by
      verify_strict_reads [read]
  fail_if_success
    have : Endpoint.StrictReads policy (query "x" [] .uint fun peer _ =>
        read (ask peer (2^160)) .fail) := by
      verify_strict_reads [policy,ask,read]
  trivial

-- A request dependency policy cannot by itself imply reader totality.
def unavailable : Reader (σ:=Nat) (fun _ _ _ => True) :=
  ⟨trivial,trivial,fun _ _ => none⟩

example : ¬ unavailable.Supports (allowed 123 ⟨0,0,0⟩) := by
  intro supports
  obtain ⟨_,h⟩ := supports (ask 123 0) rfl rfl rfl
  contradiction

-- Reordered and repeated indices still select the exact row on which
-- strictness was checked. No gas lower bound or outcome is a premise.
example {readers : ServiceReplay.Request → Path Nat}
    (reader : ∀ i, Reader (readers i))
    {rt router encode events groups}
    (complete : Coverage.Complete rt router encode events [one .fail,refresh] groups)
    {owner k i} (admitted : NextResolved.envelope owner k refresh i 0)
    {peer : Nat}
    (supports : (reader i).Supports (policy peer (Surface.message (i.credit k) i.frame))) :
    ∃ r, allGas reader owner k peer [one .fail,refresh] [1,0,1] i = some r :=
  allGas_total reader complete List.mem_cons_self admitted checked supports

end Hence.Tests.StrictReads
