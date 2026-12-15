import FormalEVM.IR.Auto.Batch.TokenRead
import FormalEVM.IR.Auto.Remote.Reserve

/-! Compile-time funding of a checked ERC-20 query, including the exact
response guard in the client. Only the ABI and resume shape affect the
estimate. State assumptions concern the peer at the call checkpoint. -/
namespace FormalEVM.IR.Auto.Batch.Timed.Calls
open EVM World.Execution DSL.Fixed FrameProof
open FrameProof.Remote (Checkpoint Continued resumed fund calldata)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

/-- Worst price per accepted token getter, independent of its arguments
and all access lists. Use only under the corresponding ABI certificate. -/
def queryCost (method : Header) : Nat :=
  match method.layout.length with
  | 1 => 173 + Storage.sloadCost false
  | 2 => 266 + Storage.sloadCost false
  | _ => Token.fee .totalSupply + Token.Metadata.cost .totalSupply

def queryBudget (method : Header) (ret : StaticRead.Resume) (tail : Nat) :=
  let n := queryCost method
  Remote.Reserve.call 2602 n n ret.cost tail

private theorem arity {ks : List Atom} {args : List Nat} (ok : accepts ks args = true) :
    ks.length = args.length := by
  induction ks generalizing args with
  | nil => cases args <;> simp_all [accepts]
  | cons k ks ih =>
    cases args with
    | nil => contradiction
    | cons n ns => exact congrArg Nat.succ (ih (Bool.and_eq_true_iff.mp ok).2)

variable {p : Process} {target : World.Address} {req : Request} {j : State}
    {f : World.Frame} {held : Bool} {ret : StaticRead.Resume} {xs : List Nat}
    {hs : List Header} {gas reserve cost need : Nat} {s : DSL.State} {keys : Token.Scope}

theorem tariff_le (valid : req.method.accepts req.args = true) (t : Storage.State) :
    readTariff req t ≤ queryCost req.method := by
  unfold queryCost
  rw [arity valid]
  match h : req.args with
  | [] | [_] | [_,_] | _::_::_::_ =>
    simp [readTariff, h, Storage.sloadCost]
    <;> split <;> decide

/-- Evidence for the actual calldata, grant, return value, remaining
budget and resumed execution, without assuming the child returned. -/
structure Answered (p : Process) (target : World.Address) (req : Request)
    (ret : StaticRead.Resume) (xs : List Nat) (s : DSL.State)
    (reserve : Nat) (a : Outcome) (n : Nat) : Prop extends Continued p target req ret xs a where
  read : readValue req s = some n
  fits : n < 2^256
  returned : a.exit = .returned (write 32 n)
  decoded : Remote.decode a.exit = .returned [n]
  left : a.gasLeft = StaticRead.grant p target -
    readTariff req (project (StaticRead.entry p target) target)
  remaining : reserve ≤ (resumed p target req ret xs a).env.gas

/-- A funded query cannot run out of gas in the child or in its ABI
check. No assumption on the success of the caller's continuation. -/
theorem queryFunded (effects : TokenPeer.Effects hs Token.code) (called : req.method ∈ hs)
    (point : Checkpoint j f held p target req ret xs)
    (depth : j.depth + 1 ≤ 1024) (native : World.Calls.precompile target = false)
    (loaded : p.journal.ledger.code target = Token.code)
    (reach : DSL.Examples.Token.Reachable s) (rep : Token.Represents keys (project p.journal target) s)
    (seen : ∀ k ∈ readCells req, keys k)
    (enough : queryBudget req.method ret reserve ≤ gas) :
    ∃ a n, Answered (fund p gas) target req ret xs s reserve a n ∧
      Remote.payment j p gas = eval j (resumed (fund p gas) target req ret xs a) := by
  let q := fund p gas
  have ok : p.journal.depth + 1 ≤ 1024 := by rw [point.depth]; exact depth
  have frame : Remote.Child p.journal.ledger.code p.env.owner req
      (StaticRead.entry q target) (StaticRead.child q target (calldata req)) := by
    exact ⟨rfl,Nat.zero_lt_succ _,ok,by
      change (target == target || p.journal.warm target) = true
      simp,point.address,rfl,rfl,rfl,rfl,fun _ => rfl⟩
  obtain ⟨a,ran,n,v,small,_,left,exit,decoded⟩ :=
    readRuns effects called point.abi.1 point.abi.2.1 frame native loaded reach rep seen
  have funded := Remote.Reserve.sufficient (Remote.Reserve.cold q target)
    (threshold := queryCost req.method) (spend := queryCost req.method)
    (guardFee := ret.cost) (tail := reserve) enough
  let fee := readTariff req (project (StaticRead.entry q target) target)
  have cap : fee ≤ queryCost req.method := tariff_le point.abi.2.1 _
  have paid : ¬ (StaticRead.child q target (calldata req)).gas < fee :=
    Nat.not_lt.mpr (Nat.le_trans cap funded.1)
  erw [ite_eq_right paid] at exit decoded
  change a.gasLeft = StaticRead.grant q target - fee at left
  have saved := Remote.Reserve.enough (ret.rest xs) ran funded.2 (by omega)
  have cont : Continued q target req ret xs a := by
    refine ⟨by omega,ok,ran,?_,?_,by omega⟩
    · rw [exit]; rfl
    · rw [exit]; exact write_length ..
  refine ⟨a,n,⟨cont,v,small,exit,decoded,left,?_⟩,?_⟩
  · change reserve ≤ (StaticRead.finish q target (calldata req) (ret.rest xs) a).env.gas - ret.cost
    omega
  · rw [point.eq]
    exact cont.bill


/-- Backwards rule for the invocation case in `Remote.Schedule`.
The continuation only has to be funded for real replies from the
checked getter. Compose using `Reserve.Runs.prepend` and `.returned`. -/
theorem queryRuns {Q : Outcome → Prop}
    (effects : TokenPeer.Effects hs Token.code) (called : req.method ∈ hs)
    (point : Checkpoint j f held p target req ret xs)
    (depth : j.depth + 1 ≤ 1024) (native : World.Calls.precompile target = false)
    (loaded : p.journal.ledger.code target = Token.code)
    (reach : DSL.Examples.Token.Reachable s) (rep : Token.Represents keys (project p.journal target) s)
    (seen : ∀ k ∈ readCells req, keys k)
    (next : ∀ g a n, Answered (fund p g) target req ret xs s reserve a n →
      Remote.Reserve.Runs (Remote.payment j (resumed (fund p g) target req ret xs a)) reserve Q) :
    Remote.Reserve.Runs
      (Remote.debit j p.observations cost need (Remote.readBill j p target req ret xs))
      (Remote.Reserve.localCost cost need (queryBudget req.method ret reserve)) Q := by
  apply Remote.Reserve.Runs.prepend
  intro g budget
  obtain ⟨a,n,answer,eq⟩ := queryFunded effects called point depth native loaded reach rep seen budget
  rw [←point.eq,eq]
  exact next g a n answer _ answer.remaining

end FormalEVM.IR.Auto.Batch.Timed.Calls
