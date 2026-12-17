import FormalEVM.DSL.Fixed.Trace

/-!
Source-level invariant checker for Fixed APIs. No bytecode or assumptions on
foreign contracts. Every continuation must work for every possible reply.
-/
namespace FormalEVM.DSL.Fixed

variable {α β σ : Type}

/-- A success postcondition, including successes behind arbitrary calls. -/
def Flow.All (P : α → Prop) : Flow α → Prop
  | .done x => P x
  | .call _ resume => ∀ reply, Flow.All P (resume reply)
  | .fail | .reason _ => True

/-- A prefix that computes a value may be skipped when the remainder is safe
for all values of the right type. This also skips arbitrary foreign calls. -/
theorem Flow.All.bind {P : β → Prop} {flow : Flow α} {k : α → Flow β}
    (rest : ∀ x, Flow.All P (k x)) : Flow.All P (flow >>= k) := by
  induction flow with
  | done x => exact rest x
  | call _ _ ih => exact fun r => ih r
  | _ => trivial

theorem Flow.All.weaken {P Q : α → Prop} {flow : Flow α}
    (safe : Flow.All P flow) (yield : ∀ x, P x → Q x) : Flow.All Q flow := by
  induction flow with
  | done x => exact yield x safe
  | call _ _ ih => exact fun r => ih r (safe r)
  | _ => trivial

theorem Flow.All.success {P : α → Prop} {flow : Flow α} {tr : Transcript} {r : α}
    (safe : Flow.All P flow) (ok : flow.replay tr = some (.success r)) : P r := by
  induction flow generalizing tr with
  | call _ _ ih =>
    obtain ⟨reply,_,_,h⟩ := Flow.required ok
    exact ih reply (safe reply) h
  | done x =>
    cases tr <;> simp [Flow.replay] at ok
    exact ok ▸ safe
  | _ => cases tr <;> simp [Flow.replay] at ok

/-- ABI refinements travel with the typed arguments, including every
component of fixed-size arrays. -/
def Atom.Legal : (t : Atom) → t.Denote → Prop
  | .uint,n => n < 2^256
  | .address,n => n < 2^160
  | .bool,_ => True
  | .int128,n => -(2^127 : Int) ≤ n ∧ n < 2^127

def Field.Legal : (f : Field) → f.Denote → Prop
  | .scalar t,x => t.Legal x
  | .vector t n,v => ∀ (i : Nat) (_h : i < n), t.Legal v[i]

theorem Atom.legal {t : Atom} {x : Nat} (ok : t.accepts x = true) :
    t.Legal (t.decode x) := by
  cases t with
  | int128 => exact ⟨(canonical_signed ok).1,(canonical_signed ok).2.1⟩
  | bool => trivial
  | _ => simpa [Atom.accepts,Atom.Legal,Atom.decode] using ok

private theorem acceptsTail {pre post : List Atom} {xs : List Nat}
    (ok : accepts (pre ++ post) xs = true) :
    accepts post (xs.drop pre.length) = true := by
  induction pre generalizing xs with
  | nil => exact ok
  | cons t ts ih =>
    cases xs with
    | nil => contradiction
    | cons x xs => exact ih (Bool.and_eq_true_iff.mp ok).2

private theorem acceptsAt {t : Atom} {n i : Nat} {post : List Atom} {xs : List Nat}
    (ok : accepts (List.replicate n t ++ post) xs = true) (lt : i < n) :
    t.accepts (xs[i]?.getD 0) = true := by
  induction n generalizing xs i with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append] at ok
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases i with
      | zero => exact (Bool.and_eq_true_iff.mp ok).1
      | succ i => exact ih (xs := xs) (i := i) (Bool.and_eq_true_iff.mp ok).2 (Nat.lt_of_succ_lt_succ lt)

theorem Field.legal {f : Field} {post : List Atom} {xs : List Nat}
    (ok : accepts (f.layout ++ post) xs = true) : f.Legal (f.decode xs) := by
  cases f with
  | scalar t =>
    cases xs with
    | nil => contradiction
    | cons x xs => exact Atom.legal (Bool.and_eq_true_iff.mp ok).1
  | vector t n =>
    intro i h
    simp only [Field.decode,Vector.getElem_ofFn]
    exact Atom.legal (acceptsAt ok h)

/-- Traverse a curried DSL method, introducing one typed argument at a time. -/
def Inputs (P : α → Prop) : (ts : List Field) → Args ts α → Prop
  | [],f => P f
  | t::ts,f => ∀ x, t.Legal x → Inputs P ts (f x)

theorem Inputs.applied {P : α → Prop} {ts : List Field} {f : Args ts α}
    {xs : List Nat} (safe : Inputs P ts f)
    (ok : accepts (ts.flatMap Field.layout) xs = true) : P (applyArgs ts f xs) := by
  induction ts generalizing xs with
  | nil => exact safe
  | cons t ts ih =>
    rw [List.flatMap_cons] at ok
    exact ih (safe _ (Field.legal ok)) (acceptsTail ok)

def Preserves (P : σ → Prop) (d : Endpoint σ) : Prop :=
  ∀ s c xs, P s → Flow.All (fun r => P r.state) (d.admit s c xs)

def Invariant (P : σ → Prop) (ds : List (Endpoint σ)) : Prop :=
  ∀ d ∈ ds, Preserves P d

variable {P : σ → Prop} {d : Endpoint σ} {ds : List (Endpoint σ)}

theorem Preserves.run {s : σ} {c : Context} {xs : List Nat} {locked static : Bool}
    {tr : Transcript} {r : Result σ} (safe : Preserves P d) (init : P s)
    (ok : d.run s c xs locked static tr = some (.success r)) : P r.state := by
  unfold Endpoint.run at ok
  split at ok
  · cases tr <;> simp [Flow.replay] at ok
  next valid =>
    split at ok
    · split at ok <;> simp at ok
    have h := safe s c xs init
    simp at valid
    simp only [Endpoint.admit,valid.2,ite_true] at h
    exact h.success ok

theorem Preserves.query {name : String} {ts : List Field} {out : Atom}
    {f : σ → Context → Args ts (Flow Nat)} : Preserves P (query name ts out f) := by
  intro s c xs init
  unfold Endpoint.admit
  split
  · apply Flow.All.bind
    intro value
    apply Flow.All.bind
    exact fun _ => init
  · trivial

theorem Preserves.action {name : String} {ts : List Field}
    {f : σ → Context → Args ts (Flow (Result σ))}
    (safe : ∀ s c, P s → Inputs (Flow.All (fun r => P r.state)) ts (f s c)) :
    Preserves P (action name ts f) := by
  intro s c xs init
  unfold Endpoint.admit
  split
  next valid => exact (safe s c init).applied valid
  · trivial

theorem Flow.All.acknowledge {x : Flow (Result σ)}
    (h : Flow.All (fun r => P r.state) x) :
    Flow.All (fun r => P r.state) (do
      let r ← x
      return {r with values := [1]}) := by
  induction x with
  | done _ => exact h
  | call _ _ ih => exact fun reply => ih reply (h reply)
  | _ => trivial

theorem Preserves.ackAction {name : String} {ts : List Field}
    {f : σ → Context → Args ts (Flow (Result σ))}
    (safe : ∀ s c, P s → Inputs (Flow.All (fun r => P r.state)) ts (f s c)) :
    Preserves P (ackAction name ts f) := by
  intro s c xs init
  unfold Endpoint.admit
  split
  next valid => exact Flow.All.acknowledge <| (safe s c init).applied valid
  · trivial

theorem Invariant.nil : Invariant P [] := by simp [Invariant]

theorem Invariant.cons (hd : Preserves P d) (tl : Invariant P ds) :
    Invariant P (d :: ds) := by
  intro e h
  rcases List.mem_cons.mp h with eq|mem
  · exact eq.symm ▸ hd
  · exact tl e mem

/-- True for all successful initializations, including all possible replies
to any external queries in the constructor. -/
def Initially (P : σ → Prop) (ctor : Constructor σ) : Prop :=
  ∀ c xs, Flow.All P (ctor.init c xs)

theorem Initially.boot {ts : List Field} {f : Context → Args ts (Flow σ)}
    (safe : ∀ c, Inputs (Flow.All P) ts (f c)) :
    Initially P (boot ts f) := by
  intro c xs
  simp only [Fixed.boot]
  split
  next valid => exact (safe c).applied valid
  · trivial

/-- A failed transaction with a valid transcript leaves the state unchanged.
An invalid transcript (run = none) is never a step of a history. -/
def Answer.after (s : σ) : Answer (Result σ) → σ
  | .success r => r.state
  | .revert _ | .staticViolation => s

inductive History (ds : List (Endpoint σ)) (start : σ) : σ → Prop
  | nil : History ds start start
  | step {s c xs locked static tr d ans}
      (past : History ds start s) (mem : d ∈ ds)
      (ok : d.run s c xs locked static tr = some ans) :
      History ds start (ans.after s)

theorem Invariant.history {start last : σ} (safe : Invariant P ds)
    (init : P start) (history : History ds start last) : P last := by
  induction history with
  | nil => exact init
  | @step s c xs locked static tr d ans past mem ok ih =>
    cases ans with
    | success r => exact (safe d mem).run ih ok
    | _ => exact ih

/-- Preserve explicit preconditions. A word narrowed by a DSL guard can be
stored in a narrower field even if the wire type itself was wide. -/
theorem Flow.All.required {P : α → Prop} {p : Prop} [Decidable p] {k : Unit → Flow α}
    (rest : p → Flow.All P (k ())) : Flow.All P (require p >>= k) := by
  unfold require
  split
  · exact rest ‹_›
  · trivial

theorem Flow.All.insisted {P : α → Prop} {p : Prop} [Decidable p]
    {message : String} {k : Unit → Flow α}
    (rest : p → Flow.All P (k ())) : Flow.All P (insist p message >>= k) := by
  unfold insist
  split
  · exact rest ‹_›
  · trivial

/-- Success-only analyses can use the guard without reducing the error ABI.
    Bytecode replay separately checks the error payload on rejection. -/
theorem requireOr_cases {p : Prop} [Decidable p] {decl : ErrorDecl} {values : List Nat}
    {P : Flow Unit → Prop} (ok : p → P (.done ())) (failed : P .fail)
    (reason : ∀ r, P (.reason r)) : P (requireOr p decl values) := by
  unfold requireOr
  split
  · exact ok ‹_›
  · split
    · exact reason _
    · exact failed

theorem Flow.All.requireOrBind {P : α → Prop} {p : Prop} [Decidable p]
    {decl : ErrorDecl} {values : List Nat} {k : Unit → Flow α}
    (rest : p → Flow.All P (k ())) : Flow.All P (requireOr p decl values >>= k) :=
  requireOr_cases (P := fun h => Flow.All P (h >>= k)) rest (by trivial) (fun _ => by trivial)

theorem Flow.All.ret {P : α → Prop} {x : α} (h : P x) :
    Flow.All P (pure x) := h

theorem Flow.All.branch {P : α → Prop} {c : Prop} [Decidable c] {yes no : Flow α}
    (pos : c → Flow.All P yes) (neg : ¬c → Flow.All P no) :
    Flow.All P (if c then yes else no) := by
  split
  · exact pos ‹_›
  · exact neg ‹_›

theorem Flow.All.call {P : α → Prop} {req : Request} {resume : Reply → Flow α}
    (rest : ∀ reply, Flow.All P (resume reply)) : Flow.All P (.call req resume) := rest

theorem Flow.All.fail {P : α → Prop} : Flow.All P .fail := trivial
theorem Flow.All.reason {P : α → Prop} {message : Reason} :
    Flow.All P (.reason message) := trivial

/-- Process one bind at a time. Using refine with reducible transparency avoids
evaluating a symbolic continuation while inferring its inputs. -/
macro "preserve_flow " "[" pre:ident,* "]" " [" rules:ident,* "]" : tactic =>
  `(tactic| (
    simp only [Inputs,Field.Legal,Atom.Legal, $[$rules:ident],*]
    intros
    repeat' first
      | (with_reducible refine Flow.All.required ?_; intro)
      | (with_reducible refine Flow.All.insisted ?_; intro)
      | (with_reducible refine Flow.All.requireOrBind ?_; intro)
      | (with_reducible refine Flow.All.bind ?_; intro)
      | (with_reducible refine Flow.All.call ?_; intro)
      | (with_reducible refine Flow.All.ret ?_)
      | (with_reducible exact Flow.All.fail)
      | (with_reducible exact Flow.All.reason)
      | (with_reducible refine Flow.All.branch ?_ ?_ <;> intro)
    all_goals try dsimp only
    all_goals try simp only [$[$rules:ident],*, $[$pre:ident],*, *, and_true, true_and]
    all_goals solve
      | assumption
      | (repeat' first
          | apply And.intro
          | assumption
          | rfl
          | exact of_decide_eq_true rfl
          | (apply_assumption <;> decide))))

/-- Check the entire declaration. Query bodies preserve the state by
construction. Action bodies must re-establish the predicate after any calls. -/
macro "verify_preservation " table:ident " with " "[" rules:ident,* "]" : tactic =>
  `(tactic| (
    unfold $table:ident
    repeat' with_reducible apply Invariant.cons
    all_goals first
      | exact Invariant.nil
      | exact Preserves.query
      | ((first | apply Preserves.action | apply Preserves.ackAction)
         intro s c before
         simp only [$[$rules:ident],*] at before
         preserve_flow [before] [$[$rules:ident],*])))

macro "verify_initial " ctor:ident " with " "[" rules:ident,* "]" : tactic =>
  `(tactic| (
    unfold $ctor:ident
    apply Initially.boot
    intro c
    preserve_flow [] [$[$rules:ident],*]))

end FormalEVM.DSL.Fixed
