import FormalEVM.IR.Auto.Batch.PairProxy
import FormalEVM.DSL.Fixed.Read
import FormalEVM.DSL.Fixed.Send

/-! Check both kinds of return data on the DSL. A prefix may fail with a
    string or a typed error even if its successful result is unused. Calls must satisfy the
    same check for every possible reply, without trusting peer behavior. -/
namespace FormalEVM.IR.Auto.Batch.PairProxy
open World.Execution DSL.Fixed FrameProof Coverage

variable {α β σ : Type} {limit : Nat} {d : Endpoint σ} {ds : List (Endpoint σ)}

def FitsFlow (limit : Nat) (P : α → Prop) : Flow α → Prop
  | .done x => P x
  | .fail => True
  | .reason msg => (failureBytes (some msg)).length ≤ limit
  | .call _ resume => ∀ r, FitsFlow limit P (resume r)

namespace FitsFlow
variable {P : α → Prop} {m : Flow α}

theorem replay {tr : Transcript} {ans : Answer α} (ok : FitsFlow limit P m)
    (path : m.replay tr = some ans) :
    match ans with
    | .success x => P x
    | .revert reason => (failureBytes reason).length ≤ limit
    | .staticViolation => False := by
  induction m generalizing tr with
  | call _ _ ih =>
    obtain ⟨r,_,_,rest⟩ := Flow.required path
    cases ans <;> exact ih r (ok r) rest
  | fail => cases tr <;> simp [Flow.replay] at path; subst ans; exact Nat.zero_le _
  | done _ | reason _ => cases tr <;> simp [Flow.replay] at path; subst ans; exact ok

theorem bind {k : β → Flow α} {pre : Flow β}
    (safe : FitsFlow limit (fun _ => True) pre)
    (next : ∀ x, FitsFlow limit P (k x)) : FitsFlow limit P (pre >>= k) := by
  induction pre with
  | done x => exact next x
  | call _ _ ih => exact fun r => ih r (safe r)
  | reason _ => exact safe
  | fail => trivial

theorem pure {x : α} (ok : P x) : FitsFlow limit P (Pure.pure x) := ok
theorem done {x : α} (ok : P x) : FitsFlow limit P (.done x) := ok
theorem fail : FitsFlow limit P .fail := trivial
theorem reason {msg : Reason} (ok : (failureBytes (some msg)).length ≤ limit) :
    FitsFlow limit P (.reason msg) := ok

theorem branch {p : Prop} [Decidable p] {yes no : Flow α}
    (pos : FitsFlow limit P yes) (neg : FitsFlow limit P no) :
    FitsFlow limit P (if p then yes else no) := by
  split <;> assumption

theorem required {p : Prop} [Decidable p] :
    FitsFlow limit (fun _ => True) (require p) := by
  unfold require; split <;> trivial

theorem insisted {p : Prop} [Decidable p] {msg : String}
    (ok : (failureBytes (some msg)).length ≤ limit) :
    FitsFlow limit (fun _ => True) (insist p msg) := by
  unfold insist; split
  · trivial
  · exact ok

/-- Even in a symbolic context the error buffer size depends only on arity. -/
theorem typedGuard {p : Prop} [Decidable p] {decl : ErrorDecl} {values : List Nat}
    (ok : 4 + 32 * values.length ≤ limit) :
    FitsFlow limit (fun _ => True) (requireOr p decl values) := by
  unfold requireOr
  split
  · trivial
  · split
    · apply reason
      rw [failureBytes_custom_size]
      exact ok
    · trivial

theorem optional {v : Option α} : FitsFlow limit (fun _ => True) (liftM v) := by
  cases v <;> trivial

theorem sent {req : Request} : FitsFlow limit (fun _ => True) (send req) := by
  simp only [send, FitsFlow]
  intro reply
  split <;> trivial

theorem read {target : Nat} {method : String} {args : List Nat} {fields : List Field} :
    FitsFlow limit (fun _ => True) (readWord target method args fields) := by
  simp only [readWord, FitsFlow]
  intro reply
  split
  · split <;> trivial
  · trivial

end FitsFlow

def FitsMethod (d : Endpoint σ) (limit : Nat) : Prop :=
  ∀ s c xs, FitsFlow limit (fun r => 32 * r.values.length ≤ limit) (d.admit s c xs)

def ReplyBound (ds : List (Endpoint σ)) (limit : Nat) := ∀ d ∈ ds, FitsMethod d limit

theorem ReplyBound.nil : ReplyBound ([] : List (Endpoint σ)) limit := by simp [ReplyBound]

theorem ReplyBound.cons (hd : FitsMethod d limit) (tl : ReplyBound ds limit) :
    ReplyBound (d :: ds) limit := by
  intro e h
  rcases List.mem_cons.mp h with rfl | m
  · exact hd
  · exact tl e m

variable {name : String} {ts : List Field} {out : Atom}

theorem FitsMethod.query {fn : σ → Context → Args ts (Flow Nat)}
    (word : 32 ≤ limit) (ok : ∀ s c, Inputs (FitsFlow limit (fun _ => True)) ts (fn s c)) :
    FitsMethod (DSL.Fixed.query name ts out fn) limit := by
  intro s c xs
  unfold Endpoint.admit
  split
  next valid =>
    exact FitsFlow.bind ((ok s c).applied valid) fun _ =>
      FitsFlow.bind FitsFlow.required fun _ => FitsFlow.pure word
  · trivial

theorem FitsMethod.ack {fn : σ → Context → Args ts (Flow (DSL.Fixed.Result σ))}
    (word : 32 ≤ limit) (ok : ∀ s c, Inputs (FitsFlow limit (fun _ => True)) ts (fn s c)) :
    FitsMethod (ackAction name ts fn) limit := by
  intro s c xs
  unfold Endpoint.admit
  split
  next valid => exact FitsFlow.bind ((ok s c).applied valid) fun _ => FitsFlow.pure word
  · trivial

theorem FitsMethod.action {fn : σ → Context → Args ts (Flow (DSL.Fixed.Result σ))}
    (ok : ∀ s c, Inputs (FitsFlow limit (fun r : DSL.Fixed.Result σ =>
        32 * r.values.length ≤ limit)) ts (fn s c)) :
    FitsMethod (DSL.Fixed.action name ts fn) limit := by
  intro s c xs
  unfold Endpoint.admit
  split
  next valid => exact (ok s c).applied valid
  · trivial

macro "verify_reply_bound" : tactic =>
  `(tactic| (
    repeat' first
      | exact ReplyBound.nil
      | refine ReplyBound.cons ?_ ?_
      | apply FitsMethod.query
      | apply FitsMethod.ack
      | apply FitsMethod.action
    all_goals try (intro s c; simp only [Inputs]; intros)
    repeat' first
      | (with_reducible refine FitsFlow.bind ?_ (fun _ => ?_))
      | (with_reducible exact FitsFlow.required)
      | (with_reducible refine FitsFlow.insisted ?_)
      | (with_reducible refine FitsFlow.typedGuard ?_)
      | (with_reducible exact FitsFlow.optional)
      | (with_reducible exact FitsFlow.read)
      | (with_reducible exact FitsFlow.sent)
      | (with_reducible refine FitsFlow.pure ?_)
      | (with_reducible refine FitsFlow.done ?_)
      | (with_reducible exact FitsFlow.fail)
      | (with_reducible refine FitsFlow.reason ?_)
      | (with_reducible refine FitsFlow.branch ?_ ?_)
    all_goals first
      | exact True.intro
      | ((try simp only [failureBytes_custom_size,List.length_cons,List.length_nil]); decide +kernel)
      | fail "could not fit the DSL return or revert payload in the proxy buffer"))

theorem Model.Step.replyBound {m : Model σ} {j : State} {f : World.Frame} {o : Outcome}
    {a b : σ} (step : m.Step j f o a b) (bound : ReplyBound m.ds limit) :
    (World.Calls.data o.exit).length ≤ limit := by
  cases exit : o.exit with
  | exception | refused => exact Nat.zero_le _
  | reverted raw =>
    cases step.rejection exit with
    | @source _ d mem _ _ tr reason path =>
      exact (bound d mem _ _ _).replay path
    | _ => exact Nat.zero_le _
  | returned raw =>
    cases step.transition with
    | abort failed _ => rw [exit] at failed; contradiction
    | @commit d mem _ _ _ tr res path output _ _ =>
      have eq := World.Exit.returned.inj (exit.symm.trans output)
      change raw.length ≤ limit
      rw [eq,payload_size]
      exact (bound d mem _ _ _).replay path

end FormalEVM.IR.Auto.Batch.PairProxy
