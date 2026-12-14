import FormalEVM.Proof.StaticForward.ABI

namespace FormalEVM.Proof.StaticForward
open World World.Execution LibraryClient DSL.StaticForward
open OracleClient (decode encode wellFormed)
set_option maxRecDepth 9000
set_option maxHeartbeats 750000

variable {j : State} {s : Spec} {a : Address} {f : Frame} {out : Outcome} {data : Bytes}

/-- Unconditional client certificate. It quantifies over unknown, unsupported
    and adversarial callees and does not demand an existence premise. -/
structure Refines (s : Spec) (a : Address) (j : State) (f : Frame) (actual : Frame := f) : Prop where
  decoded : Surface.Single (s.contract a.val) (Pure.input f) ↔
    allowed (widths s.arity) (selector s) (Pure.input f)
  cost : run j actual = result s.arity (selector s) a j f (body s.arity a j f)
  unsupported : run j actual = none ↔ Requested s.arity (selector s) a j f ∧ body s.arity a j f = none
  request : Requested s.arity (selector s) a j f →
    let t := remote s.arity a j f
    Wire.frame Wire.ethereum (s.imported a.val) (ctx s f) f t.child.gas = some t.child
  entered : Requested s.arity (selector s) a j f →
    ∀ b, body s.arity a j f = some b →
      let r := decode b.exit
      let d := s.outcome a.val (ctx s f).args r
      let reply := afterChild s.arity a j f b
      run j actual = some reply ∧ b.gasLeft ≤ (remote s.arity a j f).child.gas ∧
      b.pending.ledger = j.ledger ∧ (∀ o ∈ b.observed, o.frame.readOnly = true) ∧
      (s.contract a.val).admits s.method (ctx s f) [r] d DSL.empty ∧
      (reply.exit = .exception ∨ reply.exit = encode d.result)
  declined : allowed (widths s.arity) (selector s) (Pure.input f) →
    let p := probe (widths s.arity) j f a
    setup (widths s.arity) ≤ f.gas → StaticRead.fee p a ≤ p.env.gas → 1024 < j.depth+1 →
    let r := decode .refused
    run j actual = some (refuse j (p.env.gas - StaticRead.fee p a) 29 []) ∧
    (s.contract a.val).admits s.method (ctx s f) [r] (s.outcome a.val (ctx s f).args r) DSL.empty

/-- A shared dispatcher may debit additional gas before entering the single-view logic. -/
theorem of_cost {actual : Frame} (small : s.arity ≤ 7) (valid : (s.contract a.val).valid = true)
    (eq : run j actual = result s.arity (selector s) a j f (body s.arity a j f)) :
    Refines s a j f actual := by
  refine ⟨unique small _,eq,by rw [eq]; exact unsupported,fun h => dispatch small h.1,?_,?_⟩
  · rintro ⟨hit,setupPaid,accessPaid,depth⟩ b ran
    have ⟨same,nested⟩ := readOnly ran rfl
    refine ⟨?_,metered ran,same,nested,observation valid b⟩
    rw [eq,result,ite_eq_left hit]
    dsimp only
    rw [ite_eq_right (not_or.mpr ⟨Nat.not_lt.mpr setupPaid,Nat.not_lt.mpr accessPaid⟩),
      ite_eq_right (Nat.not_lt.mpr depth),ran]
    rfl
  · intro hit p setupPaid accessPaid depth
    unfold p at *
    refine ⟨?_,(admits (c := ctx s f) valid (decide_eq_true a.isLt) (decide_eq_true f.sender.isLt)
      (args s _) (wellFormed .refused) _ _).mpr ⟨rfl,rfl⟩⟩
    rw [eq,result,ite_eq_left hit]
    dsimp only
    rw [ite_eq_right (not_or.mpr ⟨Nat.not_lt.mpr setupPaid,Nat.not_lt.mpr accessPaid⟩),
      ite_eq_left depth]

theorem checked (small : s.arity ≤ 7) (valid : (s.contract a.val).valid = true)
    (native : Calls.precompile f.codeAt = false)
    (loaded : j.ledger.code f.codeAt = code s.arity (selector s) a) :
    Refines s a j f := by
  have eq := exactRun (sig := selector s) small (EVM.methodID_lt s.signature.canonical) native loaded
  exact of_cost small valid eq

theorem Refines.refused (h : Refines s a j f) (bad : ¬ Surface.Single (s.contract a.val) (Pure.input f)) :
    Surface.Refused j f := by
  refine Surface.refused ⟨51,?_⟩
  rw [h.cost,result,ite_eq_right (mt h.decoded.mpr bad),refuse]
  split <;> rfl

private def Safe (j : State) (out : Outcome) :=
  out.pending.ledger = j.ledger ∧ ∀ o ∈ out.observed, o.frame.readOnly = true

private theorem safeFailure (j : State) (gas fee : Nat) : Safe j (refuse j gas fee []) := by
  unfold refuse
  split <;> simp [Safe]

private theorem children (b : Outcome) (same : b.pending.ledger = j.ledger)
    (nested : ∀ o ∈ b.observed, o.frame.readOnly = true) : Safe j (afterChild s.arity a j f b) := by
  have unchanged : (b.finish (j.touch a)).ledger = j.ledger := by
    unfold Attempt.finish
    split
    · exact same
    · rfl
  have static : (remote s.arity a j f).child.readOnly = true := rfl
  unfold afterChild
  dsimp only
  unfold OracleClient.finish
  split
  · split <;> simp [Safe,unchanged,static] <;> exact nested
  · unfold refuse
    split <;> simp [Safe,static] <;> exact nested

variable {actual : Frame}
/-- Includes all nested calls and rollbacks, even if the top-level frame is mutable. -/
theorem Refines.isolated (h : Refines s a j f actual) (ran : run j actual = some out) :
    out.pending.ledger = j.ledger ∧ ∀ o ∈ out.observed, o.frame.readOnly = true := by
  rw [h.cost,result] at ran
  split at ran
  · dsimp only at ran
    split at ran
    · cases ran; simp
    · split at ran
      · cases ran; exact safeFailure _ _ _
      · obtain ⟨b,child,rfl⟩ := Option.map_eq_some_iff.mp ran
        have ⟨same,nested⟩ := readOnly child rfl
        exact children b same nested
  · cases ran; exact safeFailure _ _ _

private theorem failed (j : State) (g k : Nat) (seen : List Observation) :
    (refuse j g k seen).exit ≠ .returned data := by
  unfold refuse
  split <;> intro impossible <;> contradiction

theorem Refines.called (h : Refines s a j f actual) (ran : run j actual = some out)
    (success : out.exit = .returned data) :
    Requested s.arity (selector s) a j f ∧
      ∃ b, body s.arity a j f = some b ∧ out = afterChild s.arity a j f b := by
  rw [h.cost,result] at ran
  split at ran
  next hit =>
    dsimp only at ran
    split at ran
    · cases ran; contradiction
    next funded =>
      split at ran
      · cases ran; exact (failed _ _ _ _ success).elim
      next depth =>
        have ⟨b,child,eq⟩ := Option.map_eq_some_iff.mp ran
        exact ⟨⟨hit,Nat.le_of_not_lt (not_or.mp funded).1,
          Nat.le_of_not_lt (not_or.mp funded).2,Nat.le_of_not_lt depth⟩,b,child,eq.symm⟩
  · cases ran; exact (failed _ _ _ _ success).elim

/-- A successful response is always one locally validated ABI word from a real child. -/
theorem Refines.returned (h : Refines s a j f actual) (ran : run j actual = some out)
    (success : out.exit = .returned data) :
    Requested s.arity (selector s) a j f ∧
      ∃ b n, body s.arity a j f = some b ∧ decode b.exit = .returned n ∧
      n < 2^256 ∧ data = EVM.write 32 n := by
  obtain ⟨sent,b,child,rfl⟩ := h.called ran success
  have ex := (h.entered sent b child).2.2.2.2.2
  rw [success] at ex
  refine ⟨sent,b,?_⟩
  cases hr : decode b.exit with
  | returned n =>
    have ok := wellFormed b.exit
    rw [hr] at ok ex
    exact ⟨n,child,rfl,of_decide_eq_true ok,by simpa [Spec.outcome,replyResult,encode] using ex⟩
  | _ =>
    all_goals rw [hr] at ex
    all_goals simp [Spec.outcome,replyResult,encode] at ex

/-- The only promise here is about the meaning of a successful remote word.
    It implies neither availability nor sufficient gas. -/
def Assumes (s : Spec) (a : Address) (e : DSL.Expr) (j : State) (f : Frame) : Prop :=
  Requested s.arity (selector s) a j f → ∀ b n, body s.arity a j f = some b →
    decode b.exit = .returned n → e.eval (ctx s f) = some n

theorem Refines.conditional (h : Refines s a j f actual) {e : DSL.Expr} (_declared : s.mode = .assumed e)
    (trust : Assumes s a e j f) (ran : run j actual = some out) (success : out.exit = .returned data) :
    ∃ n, e.eval (ctx s f) = some n ∧ n < 2^256 ∧ data = EVM.write 32 n := by
  obtain ⟨sent,b,n,child,val,small,pack⟩ := h.returned ran success
  exact ⟨n,trust sent b n child val,small,pack⟩

end FormalEVM.Proof.StaticForward
