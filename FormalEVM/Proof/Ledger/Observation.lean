import FormalEVM.Proof.Ledger.Logs
import FormalEVM.IR.Trace

namespace FormalEVM.Proof.Ledger
open EVM IR IR.Trace IR.Ledger DSL.Ledger
open Token (arg)
set_option maxHeartbeats 800000
set_option maxRecDepth 7000

/-- One frame, including possible rollback at its parent. The evidence is
    computed from the receipt and persistent state, not a predicted event list. -/
def Observation (d : Scheme) (c : Bytes) (live : LP.Scope) (st : Storage.State)
    (s : DSL.State) (q : Request) :=
  q.response st c ≠ .unsupported ∧
    ∃ t, DSL.LP.Valid t ∧ d.Fixed t ∧ LP.Represents live (applyCall c st q) t ∧
      Journal.Explains s (recorded q.env.self (q.enter st) (applyCall c st q)) t

variable {d : Scheme} {c : Bytes} {live : LP.Scope} {st : Storage.State}
  {s : DSL.State} {q : Request}

/-- A frame without a storage delta still needs a proof that the machine
    actually classified the request, including on exceptional exits. -/
private theorem exception (v : DSL.LP.Valid s) (fixed : d.Fixed s) (r : LP.Represents live st s)
    (h : Storage.run c q.input q.env q.gas (q.enter st) = (.exception,q.enter st)) :
    Observation d c live st s q := by
  have idle : applyCall c st q = q.enter st := by simp [applyCall,h]
  unfold Observation
  rw [idle,recorded_empty rfl]
  exact ⟨by simp [Request.response,h],_,v,fixed,r.same (q.current st),Journal.empty _⟩

private theorem finish {u : Storage.State} {t : DSL.State} {cap : Nat} {rev : Bool}
    {data : Bytes}
    (v : DSL.LP.Valid s) (fixed : d.Fixed s) (r : LP.Represents live st s)
    (h : Finished c q.input q.env (q.enter st) cap rev data u)
    (next : DSL.LP.Valid t) (total : d.Fixed t) (rep : LP.Represents live u t)
    (events : Journal.Explains s (recorded q.env.self (q.enter st) u) t) :
    Observation d c live st s q := by
  obtain ⟨cost,need,_,_,run⟩ := h
  by_cases gas : q.gas < need
  · exact exception v fixed r ((run q.gas).trans (ite_eq_left gas))
  have ok : Storage.run c q.input q.env q.gas (q.enter st) =
      (.done rev data (q.gas-cost),u) := (run q.gas).trans (ite_eq_right gas)
  refine ⟨by simp [Request.response,ok],?_⟩
  cases keep : q.commit
  · simp only [applyCall,keep,Bool.false_eq_true,↓reduceIte,recorded_empty (st := q.enter st) rfl]
    exact ⟨_,v,fixed,r.same (q.current st),Journal.empty _⟩
  · simp only [applyCall,keep,ok,↓reduceIte]
    exact ⟨_,next,total,rep,events⟩

private theorem rejected {cap : Nat}
    (v : DSL.LP.Valid s) (fixed : d.Fixed s) (r : LP.Represents live st s)
    (h : Finished c q.input q.env (q.enter st) cap true [] (q.enter st)) :
    Observation d c live st s q :=
  finish v fixed r h v fixed (r.same (q.current st)) (by rw [recorded_empty rfl]; exact Journal.empty _)

private theorem denied {cost : Nat}
    (v : DSL.LP.Valid s) (fixed : d.Fixed s) (r : LP.Represents live st s)
    (h : ∀ gas, Storage.run c q.input q.env gas (q.enter st) =
      Region.denied (q.enter st) cost gas) : Observation d c live st s q := by
  apply rejected (cap := cost) v fixed r
  exact ⟨cost,cost,Nat.le_refl _,Nat.le_refl _,h⟩

private theorem common {m : Token.Method} {pair : DSL.Outcome × DSL.State}
    (v : DSL.LP.Valid s) (fixed : d.Fixed s) (r : LP.Represents live st s)
    (next : d.Fixed pair.2) (events : Journal.Explains s pair.1.trace pair.2)
    (h : LP.Realization c live q.env q.input m (q.enter st) s pair) :
    Observation d c live st s q := by
  cases h with
  | failure done => exact rejected v fixed r done
  | staticViolation _ eq => exact exception v fixed r (eq q.gas)
  | success _ valid rep logs done =>
    exact finish v fixed r done valid next rep
      (by rw [recorded_lp logs events.standard]; exact events)

private theorem realized {op : Op} {pair : DSL.Outcome × DSL.State}
    (v : DSL.LP.Valid s) (fixed : d.Fixed s) (r : LP.Represents live st s)
    (next : d.Fixed pair.2) (events : Journal.Explains s pair.1.trace pair.2)
    (safe : op.fits d.amount = true)
    (h : Executed c live q.env q.input op (q.enter st) s pair) :
    Observation d c live st s q := by
  cases op <;> try exact common v fixed r next events h
  case split f =>
    change Split.Realization _ _ _ _ _ _ _ _ at h
    cases h with
    | failure done => exact rejected v fixed r done
    | staticViolation _ eq => exact exception v fixed r (eq q.gas)
    | success valid rep done =>
      exact finish v fixed r done valid next rep
        (by rw [recorded_split safe]; exact events)
  case formula =>
    obtain ⟨_,_,rep,_,logs,done⟩ := h
    exact finish v fixed r done v fixed rep (by rw [recorded_empty logs]; exact Journal.empty _)

theorem observe (ok : d.check = true) (runtime : Runtime d c) (v : DSL.LP.Valid s)
    (fixed : d.Fixed s) (r : LP.Represents live st s) (sep : LP.Separate live)
    (who : q.env.caller < 2^160)
    (use : ∀ m, Accepts d q.input m → LP.Uses live q.env q.input (action m.op)) :
    Observation d c live st s q := by
  rcases runtime live q.input q.env (q.enter st) s who v fixed (r.same (q.current st)) sep use with
    ⟨m,legal,_,out,t,spec,next,run⟩ | ⟨_,_,_,run⟩
  · have journal := Journal.explains ok legal.1 v fixed who legal.2.2.2
      (read_lt 32 _) (read_lt 32 _) ((spec out t).mpr rfl)
    unfold Satisfied at run
    split at run
    · exact realized v fixed r next journal ((Scheme.checked ok).2.2 m legal.1).1 run
    exact denied v fixed r run.2.2
  exact denied v fixed r run

end FormalEVM.Proof.Ledger
