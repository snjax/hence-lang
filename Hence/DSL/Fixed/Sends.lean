import Hence.DSL.Fixed.Post
import Hence.DSL.Fixed.Send

/-! Exact ordered outbound calls. Unlike an invariant on local storage, this
check may not skip any producer that might issue a call. Every listed send
must have received the single ABI word true on a successful path. -/
namespace Hence.DSL.Fixed.Sends

abbrev Spec (σ : Type) := σ → Context → List Nat → σ → PostExpr.Expected
variable {α σ : Type} {P : σ → Prop} {ds : List (Endpoint σ)} {name : String}
  {spec : Spec σ} {d : Endpoint σ} {Q : List Request → α → Prop}

def ack (req : Request) : Request × Reply := (req, .returned [1])

def All (Q : List Request → α → Prop) (flow : Flow α) :=
  ∀ ⦃tr r⦄, flow.replay tr = some (.success r) →
    ∃ calls, tr = calls.map ack ∧ Q calls r

def Check (P : σ → Prop) (d : Endpoint σ) (spec : Spec σ) : Prop :=
  ∀ s c xs, P s → c.Canonical →
    All (fun calls r =>
      let expected := spec s c xs r.state
      expected.defined ∧ calls = expected.calls) (d.admit s c xs)

def Claim (P : σ → Prop) (ds : List (Endpoint σ)) (name : String) (spec : Spec σ) : Prop :=
  ∃ d, ds.filter (fun e => e.header.name == name) = [d] ∧ Check P d spec

theorem Claim.atMethod (h : Claim P ds name spec) (mem : d ∈ ds) (method : d.header.name = name) :
    Check P d spec := by
  obtain ⟨e,unique,safe⟩ := h
  have selected : d ∈ ds.filter (fun e => e.header.name == name) := List.mem_filter.mpr
    ⟨mem, by simp [method]⟩
  rw [unique, List.mem_singleton] at selected
  subst e
  exact safe

theorem All.failed : All Q .fail := by
  intro tr r ok
  cases tr <;> simp [Flow.replay] at ok

theorem All.reason {message : Reason} : All Q (.reason message) := by
  intro tr r ok
  cases tr <;> simp [Flow.replay] at ok

/-- An early exit in a do-block can have a syntactic continuation. -/
private theorem failBind {β : Type} (k : β → Flow α) : ((.fail : Flow β) >>= k) = .fail := rfl
private theorem reasonBind {β : Type} (msg : Reason) (k : β → Flow α) :
    ((.reason msg : Flow β) >>= k) = .reason msg := rfl

theorem All.ret {x : α} (h : Q [] x) : All Q (pure x) := by
  intro tr r ok
  cases tr with
  | nil => cases ok; exact ⟨[],rfl,h⟩
  | cons => contradiction

theorem All.done {x : α} (h : Q [] x) : All Q (.done x) := All.ret h

theorem All.sendBind {req : Request} {k : Unit → Flow α}
    (rest : All (fun xs => Q (req :: xs)) (k ())) : All Q (send req >>= k) := by
  intro tr r ok
  change (Flow.call req _).replay tr = _ at ok
  obtain ⟨reply,tail,rfl,path⟩ := Flow.required ok
  match reply with
  | .returned [1] =>
    obtain ⟨xs,rfl,safe⟩ := rest path
    exact ⟨req :: xs,rfl,safe⟩
  | .returned [] | .returned [0] | .returned [_+2] | .returned (_::_::_)
  | .malformed | .reverted => cases tail <;> simp [Flow.replay, Flow.bind] at path

theorem All.checked {v : Option Nat} {R : Nat → Prop} {k : Nat → Flow α}
    (given : Optional R v) (next : ∀ x, R x → All Q (k x)) : All Q (liftM v >>= k) := by
  cases v with
  | none => exact .failed
  | some x => exact next x (given x rfl)

theorem All.required {p : Prop} [Decidable p] {k : Unit → Flow α}
    (rest : p → All Q (k ())) : All Q (require p >>= k) := by
  unfold require
  split
  · exact rest ‹_›
  · exact .failed

theorem All.insisted {p : Prop} [Decidable p] {message : String} {k : Unit → Flow α}
    (rest : p → All Q (k ())) : All Q (insist p message >>= k) := by
  unfold insist
  split
  · exact rest ‹_›
  · exact .reason

theorem All.requireOrBind {p : Prop} [Decidable p]
    {decl : ErrorDecl} {values : List Nat} {k : Unit → Flow α}
    (rest : p → All Q (k ())) : All Q (requireOr p decl values >>= k) :=
  requireOr_cases (P := fun h => All Q (h >>= k)) rest .failed (fun _ => .reason)

theorem All.branch {p : Prop} [Decidable p] {yes no : Flow α}
    (a : p → All Q yes) (b : ¬p → All Q no) : All Q (if p then yes else no) := by
  split
  · exact a ‹_›
  · exact b ‹_›

theorem actionCheck {ts : List Field} {f : σ → Context → Args ts (Flow (Result σ))}
    (safe : ∀ s c, P s → c.Canonical → Post.Words (ts.flatMap Field.layout) (fun xs =>
      All (fun calls r =>
        let expected := spec s c xs r.state
        expected.defined ∧ calls = expected.calls) (applyArgs ts (f s c) xs))) :
    Check P (action name ts f) spec := by
  intro s c xs init env
  unfold Endpoint.admit
  split
  next valid => exact (safe s c init env).apply valid
  · exact .failed

macro "verify_fixed_sends " "with " "[" defs:ident,* "]" " finish " close:tacticSeq : tactic =>
  `(tactic| (
    unfold Claim
    refine ⟨_, rfl, ?_⟩
    apply actionCheck
    intro s c pre ctx
    simp only [Post.Words, List.flatMap_cons, List.flatMap_nil, Field.layout, List.cons_append,
      List.nil_append, List.replicate_succ, List.replicate_zero, Atom.accepts, decide_eq_true_eq,
      applyArgs, Field.decode, Atom.decode, List.headD_cons, List.drop_succ_cons, List.drop_zero,
      List.length_cons, List.length_nil, Field.Denote, Atom.Denote, transfer, transferFrom,
      failBind, reasonBind]
    intros
    repeat' first
      | (with_reducible refine All.checked Optional.exactAdd ?_; intro x hx)
      | (with_reducible refine All.checked Optional.exactSub ?_; intro x hx)
      | (with_reducible refine All.checked Property.exactMul ?_; intro x hx)
      | (with_reducible refine All.checked Property.exactDiv ?_; intro x hx)
      | (with_reducible refine All.required ?_; intro)
      | (with_reducible refine All.insisted ?_; intro)
      | (with_reducible refine All.sendBind ?_)
      | (with_reducible exact All.failed)
      | (with_reducible exact All.reason)
      | (with_reducible refine All.ret ?_)
      | (with_reducible refine All.done ?_)
      -- The Decidable instance may still refer to a decoded ABI field type.
      | (refine All.requireOrBind ?_; intro)
      | (refine All.branch ?_ ?_ <;> intro)
    all_goals try simp only [InWord, Context.Canonical, PostExpr.word, PostExpr.payment, PostExpr.collect, $[$defs:ident],*] at *
    all_goals try simp only [List.cons.injEq, Request.mk.injEq]
    repeat' first | rfl | apply And.intro
    all_goals first | exact True.intro | assumption | ($close:tacticSeq)))

end Hence.DSL.Fixed.Sends
