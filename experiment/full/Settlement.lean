import full.Payout

namespace Proof.Curve
open Curve3Pool Curve3Pool.Field
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

def order (p : Pool) (q : Request) : Order := ⟨p,q.i,q.j,q.received,q.ann⟩
def payoutOf (p : Pool) (q : Request) := Curve.paid (order p q).gross q.fee (unit q.j)
def quoteOf (p : Pool) (q : Request) := _root_.Curve.quote (order p q).gross q.fee (unit q.j)
def adminOf (p : Pool) (q : Request) :=
  adminAmount (order p q).gross q.fee q.adminFee (unit q.j)
def update (p : Pool) (q : Request) :=
  settled p q.i q.j q.received (payoutOf p q) (adminOf p q)
def checked (p : Pool) (q : Request) := admit (order p q) q.fee q.adminFee

theorem soundPrice (p : Pool) (q : Request) (ok : checked p q) :
    let o := order p q
    price p q o.d o.y o.gross := by
  have h := (settledTrade _ _ _ ok).2
  simp only [checked,admit,guardOK,Guard.valid,Bool.and_eq_true] at ok
  obtain ⟨_,⟨b,pre⟩,post⟩ := ok
  have hd := (of_decide_eq_true b).2.2.2.2.2.2.2
  exact ⟨h.1,hd,certified hd pre,certified hd post,h.2.2.1⟩

theorem soundQuote (p : Pool) (q : Request) (ok : checked p q) :
    quote p q (quoteOf p q) ∧ payoutOf p q ≤ quoteOf p q ∧ quoteOf p q ≤ payoutOf p q + 1 := by
  obtain ⟨_,_,_,_,view,le,hi,_⟩ := (settledTrade _ _ _ ok).2
  exact ⟨⟨_,_,_,soundPrice p q ok,view⟩,le,hi⟩

theorem soundFill (p : Pool) (q : Request) (ok : checked p q) (minOut : q.minimum ≤ payoutOf p q) :
    fill p q (payoutOf p q) (update p q) := by
  obtain ⟨ne,_,_,feesOk,_,_,_,t,⟨eq,supply,left⟩,_⟩ := (settledTrade _ _ _ ok).2
  have hd : t = update p q := ((ledger _ _ _ _ _ _ _ ne).mp eq).2
  subst t
  exact ⟨minOut,_,_,_,_,soundPrice p q ok,feesOk,eq,supply,left⟩

-- A view does not charge or test slippage. The swap uses the amount actually
-- received. Settlement is conditional on successful external transfers.
inductive Step
  | view (q : Request)
  | swap (q : Request) (paidOut : Bool)

def execute (p : Pool) : Step → Option Nat × Pool
  | .view q => (if checked p q then some (quoteOf p q) else none,p)
  | .swap q yes =>
    if checked p q && decide (q.minimum ≤ payoutOf p q) && yes then
      (some (payoutOf p q), update p q)
    else (none,p)

def allowed (p : Pool) : Step → Option Nat → Pool → Prop
  | .view q, some n, t => quote p q n ∧ t = p
  | .view q, none, t => checked p q = false ∧ t = p
  | .swap q yes, some n, t => yes ∧ fill p q n t
  | .swap q yes, none, t =>
    (checked p q = false ∨ payoutOf p q < q.minimum ∨ yes = false) ∧ t = p

theorem step (p : Pool) (c : Step) :
    let r := execute p c
    allowed p c r.1 r.2 ∧ r.2 shares = p shares ∧ (r.1 = none → r.2 = p) := by
  cases c with
  | view q =>
    by_cases ok : checked p q = true
    · exact by simp [execute,ok,allowed,(soundQuote p q ok).1]
    · simp [execute,ok,allowed]
  | swap q yes =>
    simp only [execute,Bool.and_eq_true,decide_eq_true_eq]
    split
    next ok =>
      obtain ⟨⟨h,minOut⟩,yes⟩ := ok
      exact ⟨⟨yes,soundFill p q h minOut⟩,rfl,by simp⟩
    next bad =>
      simp only [allowed, and_true, imp_true_iff]
      simp only [Bool.not_eq_true,not_and] at bad
      by_cases h : checked p q = true
      · by_cases g : q.minimum ≤ payoutOf p q
        · exact .inr (.inr (bad ⟨h,g⟩))
        · exact .inr (.inl (Nat.lt_of_not_ge g))
      · exact .inl (by simpa using h)

def run : Pool → List Step → List (Option Nat) × Pool
  | p, [] => ([],p)
  | p, c::cs =>
    let r := execute p c
    let tail := run r.2 cs
    (r.1 :: tail.1,tail.2)

inductive Legal : Pool → List Step → List (Option Nat) → Pool → Prop
  | nil (p) : Legal p [] [] p
  | cons {p c n t cs ns u} : allowed p c n t → Legal t cs ns u → Legal p (c::cs) (n::ns) u

theorem sequence (p : Pool) (calls : List Step) :
    let r := run p calls
    Legal p calls r.1 r.2 ∧ r.2 shares = p shares ∧ r.1.length = calls.length := by
  induction calls generalizing p with
  | nil => exact ⟨.nil p,rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨h,eq,_⟩ := step p c
    obtain ⟨tail,t,u⟩ := ih (execute p c).2
    exact ⟨.cons h tail,t.trans eq,congrArg Nat.succ u⟩
end Proof.Curve
