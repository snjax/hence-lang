import FormalEVM.V1.Complete
import FormalEVM.V1.Creation

namespace FormalEVM.V1
open World World.Execution DSL.Examples.V1
set_option maxRecDepth 12000
set_option maxHeartbeats 260000

/-- Observations are empty and the checkpoint is intact even on an
    exceptional halt before reaching the revert instruction. -/
def Rejects (j : State) (f : Frame) :=
  ∃ cost, run j f = if f.gas < cost then some ⟨j,.exception,0,[]⟩
    else some ⟨j,.reverted [],f.gas-cost,[]⟩

def ViewSpec (q : View.Query) (s : DSL.State) (j : State) (f : Frame) :=
  ∃ n, (method q.method).output = .uint ∧ n < 2^256 ∧
    (∀ out next, Admits q.method f s [] out next ↔ out = {result := .success n} ∧ next = s) ∧
    run j f = some (q.receipt j f n) ∧ (q.receipt j f n).pending.ledger = j.ledger

/-- Rejected preconditions, prohibited writes in a static frame, and
    settlement attempts have distinct, exhaustive postconditions. -/
inductive WriteSpec (t : Job) (k : Scopes) (z : System) (j : State) (f : Frame) : Prop
  | denied (bad : ¬ t.allowed f z.pool)
      (spec : Admits t.api f z.pool [] {result := .failure .empty} z.pool)
      (exec : Rejects j f)
  | readonly (ok : t.allowed f z.pool) (ro : f.readOnly = true)
      (spec : Admits t.api f z.pool [] {result := .failure .staticViolation} z.pool)
      (exec : run j f = some ⟨j,.exception,0,[]⟩)
  | execute (ok : t.allowed f z.pool) (rw : f.readOnly = false)
      (exec : Job.Rollback j f ∨ t.Success k z j f)
      (progress : j.depth + 1 ≤ 1024 → ∀ sa sb,
        Committed (t.plan f z.pool).toOutcome z.left z.right sa sb →
        ∀ gas, t.cost j f z.pool + (Order.reserve + Commit.reserve) ≤ gas → t.Success k z j {f with gas})

inductive Response (k : Scopes) (z : System) (j : State) (f : Frame) : Method → Prop
  | read (q : View.Query) (spec : ViewSpec q z.pool j f) : Response k z j f q.method
  | write (t : Job) (spec : WriteSpec t k z j f) : Response k z j f t.api

/-- The runtime argument appears as the actual code fetched by the world
    interpreter. Lock enforcement and ABI rejection have no custody, key
    separation or token assumptions, even for arbitrary intermediate states. -/
structure Implements (runtime : EVM.Bytes) : Prop where
  rejects : ∀ (j : State) (f : Frame), AtPool f → j.ledger.code 256 = runtime →
    (¬ Free j f ∨ ∀ m, ¬ Decodes m (Pure.input f)) → Rejects j f
  unique : ∀ (i : EVM.Input) (m n : Method), Decodes m i → Decodes n i → m = n
  responds : ∀ (k : Scopes) (z : System) (j : State) (f : Frame) (m : Method),
    AtPool f → j.ledger.code 256 = runtime →
    j.ledger.code 30 = Token.code → j.ledger.code 40 = Token.code →
    StorageRep (project j 256) z.pool →
    Token.Represents k.left (project j 30) z.left →
    Token.Represents k.right (project j 40) z.right →
    Custody z.pool z.left z.right → Tracked k f.sender.val →
    Free j f → Decodes m (Pure.input f) → Response k z j f m

variable {k : Scopes} {z : System} {j : State} {f : Frame} {m : Method}

theorem Job.checked (t : Job) (h : Linked k j z) (loc : AtPool f)
    (scope : Tracked k f.sender.val) (free : Free j f) (dec : Decodes t.api (Pure.input f)) :
    WriteSpec t k z j f := by
  by_cases ok : t.allowed f z.pool
  · cases rw : f.readOnly with
    | false =>
      exact .execute ok rw (t.allGas h loc scope free dec ok)
        (fun room _ _ => t.sufficient h loc scope free dec ok rw room)
    | true =>
      cases t with
      | seed =>
        have step := Seed.readonly loc.native (h.image loc) free dec (h.rep loc)
          h.valid.pool loc.fixed ok rw
        exact .readonly ok rw step.1 step.2
      | trade d buy =>
        have step := Quote.readonly (d := d) (buy := buy) loc.native (h.image loc) free dec
          (h.rep loc) h.valid loc.fixed ok rw
        refine .readonly ok rw ?_ step.2
        rw [api,Admits,message,trade_args]
        exact step.1
  · cases t with
    | seed =>
      have step := Seed.denied loc.native (h.image loc) free dec (h.rep loc)
        h.valid.pool loc.fixed ok
      exact .denied ok step.1 ⟨Seed.cost j f,step.2⟩
    | trade d buy =>
      have step := Quote.denied (d := d) (buy := buy) loc.native (h.image loc) free dec
        (h.rep loc) h.valid loc.fixed ok
      refine .denied ok ?_ ⟨Quote.cost j f d buy (z.pool d.input) (z.pool d.output) + 5,step.2⟩
      rw [api,Admits,message,trade_args]
      exact step.1

theorem respond (h : Linked k j z) (loc : AtPool f) (scope : Tracked k f.sender.val)
    (free : Free j f) (dec : Decodes m (Pure.input f)) : Response k z j f m := by
  have read : ∀ q : View.Query, Decodes q.method (Pure.input f) → Response k z j f q.method :=
    fun q yes => .read q (View.certified loc.native (h.image loc) free h.valid.pool (h.rep loc) yes)
  have write : ∀ t : Job, Decodes t.api (Pure.input f) → Response k z j f t.api :=
    fun t yes => .write t (t.checked h loc scope free yes)
  cases m with
  | seed => exact write .seed dec
  | reservesA => exact read .a dec
  | reservesB => exact read .b dec
  | totalShares => exact read .shares dec
  | balanceOf => exact read .units dec
  | swapA => exact write (.trade .aToB false) dec
  | swapB => exact write (.trade .bToA false) dec
  | buyB => exact write (.trade .aToB true) dec
  | buyA => exact write (.trade .bToA true) dec

theorem certified : Implements code := by
  constructor
  · intro j f loc installed bad
    exact rejected loc.native (by rw [loc.target]; exact installed) bad
  · exact fun _ _ _ => unambiguous
  · intro k z j f m loc pool left right rep ra rb valid
    exact respond ⟨pool,left,right,rep,ra,rb,valid⟩ loc

end FormalEVM.V1
