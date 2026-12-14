import FormalEVM.V1.Batch

namespace FormalEVM.V1
open World World.Execution DSL.Examples.V1
set_option maxRecDepth 12000
set_option maxHeartbeats 130000
attribute [local irreducible] EVM.write EVM.read arg dx dy amount limit

inductive Returned : DSL.Ty → Nat → EVM.Bytes → Prop
  | unit : Returned .unit 0 []
  | uint {n : Nat} (wire : n < 2^256) : Returned .uint n (EVM.write 32 n)

namespace Job

def store (t : Job) (f : Frame) (s : DSL.State) (q : Process) : EVM.Storage.State :=
  let e := context q.journal q.env
  let st := project q.journal q.env.owner
  match t with
  | .seed => Commit.seeded e st (amount f) (limit f)
  | .trade d buy => Commit.traded e st d (s d.input) (s d.output) (dx d buy f s) (dy d buy f s)

def fee (t : Job) (f : Frame) (s : DSL.State) (q : Process) : EVM.Storage.Meter :=
  let e := context q.journal q.env
  let st := project q.journal q.env.owner
  match t with
  | .seed => (Commit.seedFee e st (packedReserves (amount f) (limit f))).seq (.fixed 100)
  | .trade d buy =>
    (Commit.tradeFee e st d (s d.input) (s d.output) (dx d buy f s) (dy d buy f s)).seq (.fixed 118)

variable {k : Scopes} {t : Job} {p q : Process} {z : System} {f : Frame}
  {a b : Outcome} {s sa sb : DSL.State}

private theorem encoded (buy : Bool) {x y : Nat} (a : x < 2^256) (b : y < 2^256) :
    Returned .uint (result buy x y) (Commit.reply buy x y) := by
  cases buy
  · exact Returned.uint b
  · exact Returned.uint a

theorem answerABI (h : Linked k p.journal z) (ok : t.allowed p.env z.pool) :
    ∃ n, (t.plan p.env z.pool).toOutcome.result = .success n ∧
      Returned (method t.api).output n (t.answer p.env z.pool) := by
  cases t with
  | seed => exact ⟨0,rfl,.unit⟩
  | trade d buy =>
    obtain ⟨inSize,outSize,_⟩ := sizes p.env d buy z.pool (h.bounds d).2 ok
    refine ⟨result buy (dx d buy p.env z.pool) (dy d buy p.env z.pool),rfl,?_⟩
    have ty : (method (trade d buy).api).output = .uint := by cases d <;> cases buy <;> rfl
    rw [ty]
    exact encoded buy inSize outSize

theorem recorded (h : Linked k p.journal z) (ok : t.allowed p.env z.pool)
    (same : q.env = {p.env with gas := q.env.gas}) :
    ∃ logs, PoolLogs p.env.owner.val (t.plan p.env z.pool).toOutcome.logs logs ∧
      (t.store p.env z.pool q).logs = q.journal.ledger.state.logs ++ logs := by
  have caller : q.env.sender.val = p.env.sender.val := by rw [same]
  have owner : q.env.owner.val = p.env.owner.val := by rw [same]
  cases t with
  | seed =>
    refine ⟨_,seed_logs p.env.owner.val p.env.sender.isLt (amount_lt p.env) (limit_lt p.env),?_⟩
    rw [←owner,←caller]; rfl
  | trade d buy =>
    obtain ⟨wire,fit,_⟩ := sizes p.env d buy z.pool (h.bounds d).2 ok
    refine ⟨_,trade_logs (result := result buy _ _) p.env.owner.val d p.env.sender.isLt wire fit,?_⟩
    rw [←owner,←caller]; rfl

theorem storeRep (same : q.env = {f with gas := q.env.gas})
    (rep : StorageRep (project q.journal q.env.owner) s) (valid : Custody (t.post f s) sa sb) :
    StorageRep (t.store f s q) (t.post f s) := by
  cases t with
  | seed =>
    have caller : q.env.sender.val = f.sender.val := by rw [same]
    exact StorageRep.seed valid f.sender.isLt rfl rfl caller
  | trade d buy => exact StorageRep.trade d rep valid rfl rfl rfl

theorem execution (h : Linked k p.journal z) (ok : t.allowed p.env z.pool)
    (kept : (t.order p.env z.pool).Kept p q) (endState : Settled k q z.pool sa sb)
    (valid : Custody (t.post p.env z.pool) sa sb) (entry : State) :
    eval entry q = some (Commit.receipt q (t.fee p.env z.pool q) (t.store p.env z.pool q)
      (t.answer p.env z.pool) entry) := by
  cases t with
  | seed =>
    obtain ⟨ha,hb⟩ := Custody.seed_bounds valid
    unfold amount at ha
    unfold limit at hb
    have eq : Pure.input q.env = Pure.input p.env := by rw [kept.env]; rfl
    have run := Commit.seedExec endState.installed endState.mutable
      (Order.Kept.seedStart kept) (by rw [eq]; exact Nat.lt_of_le_of_lt ha (by decide))
      (by rw [eq]; exact Nat.lt_of_le_of_lt hb (by decide)) entry
    rw [Commit.seedReceipt,eq] at run
    simp only [store,fee,answer,amount,limit]
    exact run
  | trade d buy =>
    obtain ⟨ha,hb⟩ := Custody.trade_bounds d valid
    have small := (sizes p.env d buy z.pool (h.bounds d).2 ok).2.2
    exact Commit.tradeExec endState.installed endState.mutable
      (Order.Kept.tradeStart (d := d) (buy := buy) kept)
      (Nat.lt_of_le_of_lt ha (by decide)) small (Nat.lt_of_le_of_lt hb (by decide)) entry

end Job
end FormalEVM.V1
