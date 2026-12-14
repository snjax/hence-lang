import FormalEVM.World

/- A logical flash-loan ledger. The two accounts are protected together.
   This example checks the protocol, without claiming a CALL implementation. -/
namespace FormalEVM.World.Examples.Flash

open Phase

structure Book where
  cash : Nat
  wallet : Nat
  deriving Repr, DecidableEq

structure Loan where
  lender : Address
  borrower : Address
  amount : Nat
  fee : Nat

def Conserves (entry current : Book) := current.cash + current.wallet = entry.cash + entry.wallet

def views (l : Loan) (b : Book) (q : Query) : Option Nat :=
  if q.owner ≠ l.lender ∨ q.args ≠ [] then none
  else if q.method = "cash" then some b.cash
  else if q.method = "wallet" then some b.wallet
  else none

def repay (_ : String) (s : Book) (q : Query) : Option (Book × Nat) :=
  match q.args with
  | [n] => if n ≤ s.wallet then some (⟨s.cash + n, s.wallet - n⟩, 1) else none
  | _ => none

def phase (l : Loan) (w : Book) : Config Book Book :=
  ⟨l.lender, l.borrower, .callback ["repay"] "flash", w, views l, repay⟩

theorem hook (l : Loan) (w : Book) : Preserves (phase l w) (Conserves w) := by
  intro s q _ t n same _ effect
  change repay "flash" s q = some (t,n) at effect
  unfold repay at effect
  split at effect
  · split at effect
    · cases effect
      simp only [Conserves] at *
      omega
    · contradiction
  · contradiction

theorem authorized {l : Loan} {w : Book} {q n}
    (ok : Consistent (phase l w) (q, .callback n)) :
    q.owner = l.lender ∧ q.sender = l.borrower ∧ q.method = "repay" ∧
    q.readOnly = false ∧ n = 1 := by
  obtain ⟨name, s, t, ⟨names, eq, owner, sender, writable, member⟩, effect⟩ := ok
  cases eq
  refine ⟨owner, sender, List.mem_singleton.mp member, writable, ?_⟩
  change repay "flash" s q = some (t,n) at effect
  unfold repay at effect
  split at effect
  · split at effect
    · cases effect; rfl
    · contradiction
  · contradiction

def stage (l : Loan) (w : Book) : Book := ⟨w.cash - l.amount, w.wallet + l.amount⟩

/-- Only a successful external call and actual repayment permit commitment.
    The gas field is unused in this logical protocol. -/
def settle (l : Loan) (w : Book) (remote : Exit) (tr : Episode) : Attempt Book Event :=
  if 0 < l.amount ∧ l.amount ≤ w.cash then
    let (result, seen) := run (phase l w) (.child remote tr) (stage l w)
    let success := remote.success = true ∧ Wire.decode .bool remote = .value 1 ∧ w.cash + l.fee ≤ result.cash
    ⟨result, if success then .returned [] else .reverted [], 0, seen⟩
  else ⟨w, .reverted [], 0, []⟩

/-- All finite trees including rejected, nested and reverted calls. -/
theorem sound (l : Loan) (w : Book) (remote : Exit) (tr : Episode) :
    let a := settle l w remote tr
    Conserves w (a.finish w) ∧
    (a.exit.success = true → remote.success = true ∧ Wire.decode .bool remote = .value 1 ∧ w.cash + l.fee ≤ (a.finish w).cash) ∧
    (a.exit.success = false → a.finish w = w) ∧
    ∀ e ∈ a.observed, Consistent (phase l w) e := by
  unfold settle
  split
  · next funded =>
    have start : Conserves w (stage l w) := by
      simp only [Conserves, stage]
      omega
    obtain ⟨keep, coherent⟩ := safe (phase l w) (hook l w) (.child remote tr) start
    dsimp only
    split
    · next ok => exact ⟨keep, fun _ => ok, by intro h; contradiction, coherent⟩
    · exact ⟨rfl, by intro h; contradiction, fun _ => rfl, coherent⟩
  · exact ⟨rfl, by intro h; contradiction, fun _ => rfl, by simp⟩

/-- Two separate reads, including reads during repayment, are consistent. -/
theorem snapshot {l : Loan} {w : Book} {remote : Exit} {tr : Episode} {a b : Query} {x y : Nat}
    (first : (a, .view x) ∈ (settle l w remote tr).observed)
    (second : (b, .view y) ∈ (settle l w remote tr).observed)
    (cash : a.method = "cash") (wallet : b.method = "wallet") :
    x = w.cash ∧ y = w.wallet := by
  have reads := (sound l w remote tr).2.2.2
  have left : views l w a = some x := reads _ first
  have right : views l w b = some y := reads _ second
  simp [views, cash, wallet] at left right
  exact ⟨left.2.symm, right.2.symm⟩

private def loan : Loan := ⟨256,20,30,1⟩
private def start : Book := ⟨100,5⟩
private def repayment : Query := ⟨256,20,"repay",[31],false⟩
private def readCash : Query := ⟨256,99,"cash",[],true⟩
private def readWallet : Query := ⟨256,99,"wallet",[],false⟩
private def sequenceOfCalls : Episode :=
  .seq (.visit readCash) (.seq (.visit repayment) (.visit readWallet))

example : (settle loan start (.returned (Wire.pack 32 1)) sequenceOfCalls).finish start = ⟨101,4⟩ := by decide
example : (settle loan start (.returned (Wire.pack 32 1)) sequenceOfCalls).observed =
    [(readCash, .view 100), (repayment, .callback 1), (readWallet, .view 5)] := by decide
example : (settle loan start (.reverted []) sequenceOfCalls).finish start = start := by decide
example : (settle loan start (.returned (Wire.pack 32 1)) (.child .exception sequenceOfCalls)).finish start =
    start := by decide
example : (settle loan start (.returned (Wire.pack 32 1)) (.visit {repayment with readOnly := true})).exit =
    .reverted [] := by decide
example : (settle loan start (.returned (Wire.pack 32 1)) (.visit {repayment with sender := 99})).exit =
    .reverted [] := by decide

example : (settle loan start (.returned (Wire.pack 32 0)) sequenceOfCalls).finish start =
    start := by decide +kernel
example : (settle loan start (.returned []) sequenceOfCalls).finish start =
    start := by decide +kernel

end FormalEVM.World.Examples.Flash
