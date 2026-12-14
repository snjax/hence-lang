import FormalEVM.DSL.Examples.StableTotal
import FormalEVM.DSL.Examples.StableSeparation

namespace FormalEVM.DSL.Examples.Stable
open StableMath

/- Aggregate wallet flows for a sequence of calls after seeding.
   The trace of a reverted frame may include a successful transferFrom.
   It contributes nothing because the frame and its children roll back.
   Amounts in the trace are in the native units of the respective token. -/

def committed (out : Outcome) : List Effect :=
  match out.result with
  | .failure _ => []
  | .success _ => out.trace

def pulled (coin : Nat) : Effect → Nat
  | .call token method [_,257,n] (.certified "Token") .closed (.returned 1) =>
      if token = coin ∧ method = Terms.pull then n else 0
  | _ => 0

def pushed (coin : Nat) : Effect → Nat
  | .call token method [_,n] (.certified "Token") .closed (.returned 1) =>
      if token = coin ∧ method = Terms.push then n else 0
  | _ => 0

def sent (log : List Effect) (coin : Nat) := (log.map (pulled coin)).sum
def received (log : List Effect) (coin : Nat) := (log.map (pushed coin)).sum

/-- The pool's accounting balance includes the administrator's accrued claim,
    which is no longer part of the reserves used for pricing. -/
def accounted (s : State) (coin : Nat) := s (reserve coin) + s (treasury coin)*unit coin

structure Accounting (s : State) (log : List Effect) (t : State) : Prop where
  shares : t (.scalar "shares") = s (.scalar "shares")
  admin : ∀ coin, s (treasury coin) ≤ t (treasury coin)
  balance : ∀ coin, accounted t coin + received log coin * unit coin =
    accounted s coin + sent log coin * unit coin
  moved : (log = [] ∧ t = s) ∨ Separated s t

variable {s t u : State} {log more : List Effect} {coin : Nat}

theorem Accounting.idle (s : State) : Accounting s [] s :=
  ⟨rfl,fun _ => Nat.le_refl _,fun _ => rfl,Or.inl ⟨rfl,rfl⟩⟩

theorem Accounting.trans (h : Accounting s log t) (k : Accounting t more u) :
    Accounting s (log ++ more) u := by
  refine ⟨k.shares.trans h.shares,fun i => Nat.le_trans (h.admin i) (k.admin i),?_,?_⟩
  · intro i
    have a := h.balance i
    have b := k.balance i
    simp only [sent,received,List.map_append,List.sum_append,Nat.add_mul] at a b ⊢
    omega
  · rcases h.moved with ⟨rfl,rfl⟩|a
    · simpa using k.moved
    · right
      rcases k.moved with ⟨_,rfl⟩|b
      · exact a
      · exact a.trans b

theorem Accounting.loss (h : Accounting s log t) (rise : s (reserve coin) < t (reserve coin)) :
    received log coin < sent log coin := by
  have admin := Nat.mul_le_mul_right (unit coin) (h.admin coin)
  have balance := h.balance coin
  unfold accounted at balance
  apply Nat.lt_of_not_le
  intro le
  have more := Nat.mul_le_mul_right (unit coin) le
  omega

theorem Accounting.strict (h : Accounting s log t) (nonempty : log ≠ []) :
    received log 30 < sent log 30 ∨ received log 40 < sent log 40 ∨
    received log 50 < sent log 50 := by
  have move := h.moved.resolve_left fun unchanged => nonempty unchanged.1
  exact move.escape.imp h.loss (Or.imp h.loss h.loss)

variable {p : Route} {amount minimum d v : Nat}

theorem Priced.accounting (q : Priced p s amount minimum d v) (sender : Nat) :
    Accounting s (plan p sender amount (p.y s - v)).trace (post p s amount (p.y s - v)) := by
  refine ⟨scalar_post ..,?_,?_,Or.inr q.separated⟩
  · intro i
    simp [post,treasury,reserve]
    split <;> omega
  · intro i
    have covered := q.covered
    unfold debited Route.y at covered
    by_cases input : p.input = i
    · subst i
      simp [accounted,post,sent,received,plan,pulled,pushed,Route.u,Route.x,
        reserve,treasury,Ne.symm p.separate]
      omega
    by_cases output : p.output = i
    · subst i
      simp [accounted,post,sent,received,plan,pulled,pushed,Route.y,debited,
        reserve,treasury,p.separate,Nat.add_mul] at covered ⊢
      omega
    · simp [accounted,post,sent,received,plan,pulled,pushed,reserve,treasury,input,output]

private theorem casesOf {m : Method} {name : String} (found : Stable.method name = some m) :
    m.body = [] ∨ m = seedMethod ∨ ∃ p, m = Terms.method p := by
  have member := List.mem_of_find?_eq_some found
  have all : Stable.methods = Stable.methods.take 3 ++ [seedMethod,Terms.method .ab,
      Terms.method .ac,Terms.method .ba,Terms.method .bc,Terms.method .ca,Terms.method .cb] := rfl
  rw [all,List.mem_append] at member
  rcases member with view|trade
  · have empty : (Stable.methods.take 3).map (·.body) = [[],[],[]] := rfl
    left
    have h := List.mem_map_of_mem (f := Method.body) view
    simpa only [empty,List.mem_cons,List.not_mem_nil,or_false,or_self] using h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at trade
    right
    rcases trade with seed|ab|ac|ba|bc|ca|cb
    · exact Or.inl seed
    · exact Or.inr ⟨.ab,ab⟩
    · exact Or.inr ⟨.ac,ac⟩
    · exact Or.inr ⟨.ba,ba⟩
    · exact Or.inr ⟨.bc,bc⟩
    · exact Or.inr ⟨.ca,ca⟩
    · exact Or.inr ⟨.cb,cb⟩

variable {name : String} {args : List Nat} {sender : Nat} {static locked : Bool}
  {rs : List Reply} {out : Outcome}

theorem accounting (active : 0 < s (.scalar "shares"))
    (run : Stable.enter locked name {args,sender,read := s,static} rs out t) :
    Accounting s (committed out) t := by
  cases locked with
  | true =>
    rw [Contract.enter_locked (by rfl)] at run
    obtain ⟨_,rfl,rfl⟩ := run
    exact Accounting.idle _
  | false =>
    rw [Contract.enter_free] at run
    cases result : out.result with
    | failure err =>
      rw [(Contract.rollback run result).1]
      simpa [committed,result] using Accounting.idle s
    | success n =>
      have senderOk : sender < 2^160 := by simpa [Ty.fits] using run.2.1
      have admitted := run.2.2.2
      cases found : Stable.method name with
      | none =>
        rw [found] at admitted
        rw [admitted.2.1] at result
        contradiction
      | some m =>
        rw [found] at admitted
        obtain ⟨r,exec,rfl,realizes⟩ := admitted
        obtain ⟨accept,required⟩ := Method.required exec result
        have length := (beq_iff_eq.mp (Bool.and_eq_true_iff.mp accept).1).symm
        rcases casesOf found with pure|rfl|⟨p,rfl⟩
        · simp [pure,Required] at required
          subst rs
          obtain ⟨trace,unchanged⟩ := (Contract.admits_pure_iff run.1 found pure accept
            run.2.1 run.2.2.1).mp run
          rw [unchanged,trace]
          cases m.outputValue {args,sender,read := s,static} <;> exact Accounting.idle _
        · obtain ⟨lots,rfl⟩ : ∃ a, args = [a] := by
            match args with
            | [a] => exact ⟨a,rfl⟩
            | [] | _::_::_ => simp [seedMethod] at length
          exact False.elim (Nat.ne_of_gt active (seed_required exec result senderOk).1)
        · obtain ⟨a,b,rfl⟩ : ∃ a b, args = [a,b] := by
            match args with
            | [a,b] => exact ⟨a,b,rfl⟩
            | [] | [_] | _::_::_::_ => simp [Terms.method] at length
          obtain ⟨other,rfl,rfl,d,v,q⟩ := swap_required exec result senderOk
          cases Option.some.inj ((execute q senderOk other).symm.trans exec)
          rw [(q.realizes run.2.2.1).mp realizes]
          exact q.accounting sender

/-- Any sequence of DSL entries with its committed effect trace. Callers,
    calldata after decoding, replies, static mode and entry locks vary per frame. -/
inductive Journal : State → List Effect → State → Prop
  | start (s : State) : Journal s [] s
  | call {s t u : State} {name : String} {args : List Nat} {sender : Nat} {static locked : Bool}
      {rs : List Reply} {out : Outcome} {log : List Effect} :
      Journal s log t → Stable.enter locked name {args,sender,read := t,static} rs out u →
      Journal s (log ++ committed out) u

theorem Journal.history (run : Journal s log t) : History s t := by
  induction run with
  | start => exact .start _
  | call _ h ih => exact ih.call h

theorem History.journal (run : History s t) : ∃ log, Journal s log t := by
  induction run with
  | start => exact ⟨[],.start _⟩
  | call _ h ih =>
    obtain ⟨_,before⟩ := ih
    exact ⟨_,before.call h⟩

theorem Journal.accounting (run : Journal s log t) (active : 0 < s (.scalar "shares")) :
    Accounting s log t := by
  induction run with
  | start => exact Accounting.idle _
  | call _ h ih =>
    exact ih.trans (Stable.accounting (by rwa [ih.shares]) h)

theorem History.separated (run : History s t) (active : 0 < s (.scalar "shares"))
    (changed : t ≠ s) : Separated s t := by
  obtain ⟨_,journal⟩ := run.journal
  exact (journal.accounting active).moved.resolve_left fun h => changed h.2

/-- Even without recording a journal, every history returning to its
    starting state must leave all intermediate pool states unchanged. -/
theorem History.noReturn (before : History s t) (after : History t s)
    (active : 0 < s (.scalar "shares")) : t = s := by
  by_cases equal : t = s
  · exact equal
  obtain ⟨_,journal⟩ := before.journal
  have live : 0 < t (.scalar "shares") := by rwa [(journal.accounting active).shares]
  exact False.elim (Separated.irrefl s
    ((before.separated active equal).trans (after.separated live (Ne.symm equal))))

/-- For every nonempty sequence of committed exchanges, traders in aggregate
    lose a strictly positive amount in at least one token. No market prices
    nor honest intermediate ratios are assumed. This excludes a profitable
    round trip within this pool, even across all three assets. -/
theorem Journal.noRoundTrip (run : Journal s log t) (active : 0 < s (.scalar "shares"))
    (traded : log ≠ []) :
    received log 30 < sent log 30 ∨ received log 40 < sent log 40 ∨
    received log 50 < sent log 50 :=
  (run.accounting active).strict traded

/-- A cycle that repays every secondary asset must strictly lose the
    primary one. This instance chooses A as the primary token. -/
theorem Journal.lossA (run : Journal s log t) (active : 0 < s (.scalar "shares"))
    (traded : log ≠ []) (b : sent log 40 ≤ received log 40) (c : sent log 50 ≤ received log 50) :
    received log 30 < sent log 30 := by
  have debt := run.noRoundTrip active traded
  omega

end FormalEVM.DSL.Examples.Stable
