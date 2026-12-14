import FormalEVM.Liquidity.Custody
import FormalEVM.Token.VaultOutside

namespace FormalEVM.Liquidity
open DSL DSL.Examples.Liquidity Vault
open DSL.Examples (Token)

variable {s t a b a' b' : State} {lp who : Nat} {name : String}
  {args : List Nat} {static : Bool} {rs : List Reply} {p : Plan} {out : Outcome}

theorem Custody.outsideA (h : Custody s a b) (other : lp ≠ 256)
    (step : Token.admits name {args,sender := lp,read := a,static} [] out a') :
    Custody s a' b ∧ held 256 a ≤ held 256 a' := by
  obtain ⟨asset,more⟩ := h.left.outside other step
  exact ⟨{h with left := asset, coverA := Nat.le_trans h.coverA more},more⟩

theorem Custody.outsideB (h : Custody s a b) (other : lp ≠ 256)
    (step : Token.admits name {args,sender := lp,read := b,static} [] out b') :
    Custody s a b' ∧ held 256 b ≤ held 256 b' := by
  obtain ⟨asset,more⟩ := h.right.outside other step
  exact ⟨{h with right := asset, coverB := Nat.le_trans h.coverB more},more⟩

/-- For a fixed number of shares, an LP's claim to *each* token cannot
    decrease at any liquidity operation or transfer, even by one unit.
    A swap changes the relative price and has the joint bound instead. -/
theorem holder_protected (pre : Valid s)
    (step : DSL.Examples.Liquidity.admits name {args,sender := lp,read := s,static} rs out t)
    (localOnly : name ∉ ["swapA","swapB","buyA","buyB"]) (before : 0 < S s)
    (after : 0 < S t) (units : Nat) :
    payout (X s) units (S s) ≤ payout (X t) units (S t) ∧
    payout (Y s) units (S s) ≤ payout (Y t) units (S t) := by
  apply Rates.claims _ before after units
  cases result : out.result with
  | failure why =>
    rw [(Contract.rollback step result).1]
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | success n =>
    have user : lp < 2^160 := by simpa [Ty.fits] using step.2.1
    obtain ⟨_,ok,_⟩ := (success_iff pre user).mp ⟨step,n,result⟩
    cases ok with
    | seed _ _ vacant => exact rates_seed pre _ _ _ vacant
    | provide => exact rates_provide _ _ before
    | remove => exact rates_remove _ _ _
    | transfer => exact rates_transfer _ _ _ _
    | read => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | swap d => cases d <;> exact False.elim (localOnly (by decide))
    | buy d => cases d <;> exact False.elim (localOnly (by decide))

/-- The issuance cap cannot reject a mathematically priced, economically
    fundable deposit during a real seed epoch. It makes EVM intermediates
    small even on requests whose child calls would otherwise fail. -/
theorem cap_redundant {start : State} {m : Nat} (period : Epoch start s)
    (seeded : X start = S start) (active : 0 < S start) (positive : 0 < Y start)
    (supply : S start ≤ 10^24)
    (left : X s + charge (X s) m (S s) ≤ 10^24)
    (right : Y s + charge (Y s) m (S s) ≤ 10^24) :
    m ≤ 10^36 - S s := by
  obtain ⟨_,live,rate⟩ := period.preserves
  have upper := shares_bound (rate.trans (rates_provide 0 m live).noDilution live)
    seeded active positive supply left right
  change S s + m ≤ 10^36 at upper
  omega

/-- Successful methods have a fixed list of child responses. For other
    outcomes we can compare runs conditional on the same child responses.
    A donor who spent their own funds might no longer afford a later call. -/
inductive Comparison where
  | successful
  | fixed (rs : List Reply)

def Comparison.allows (rs : List Reply) (out : Outcome) : Comparison → Prop
  | .successful => ∃ n, out.result = .success n
  | .fixed expected => rs = expected

structure Query where
  name : String
  args : List Nat
  sender : Nat
  static : Bool := false
  compare : Comparison := .successful

def Query.step (q : Query) (s : State) (rs : List Reply) (out : Outcome) (t : State) :=
  DSL.Examples.Liquidity.admits q.name
    {args := q.args,sender := q.sender,read := s,static := q.static} rs out t

private def expected (name : String) : List Reply :=
  if name ∈ ["seed","provide","remove","swapA","swapB","buyB","buyA"]
    then DSL.Examples.V1.replies else []

private theorem expected_success (h : Success s lp name args static rs p t) : rs = expected name := by
  cases h with
  | seed | provide | remove | transfer => rfl
  | swap d | buy d => cases d <;> rfl
  | read found body =>
    unfold expected
    split
    · next members =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at members
      rcases members with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases found <;> contradiction
    · rfl

private theorem sameReplies {xs ys : List Reply} {o u : Outcome} {v : State}
    (pre : Valid s)
    (x : DSL.Examples.Liquidity.admits name {args,sender := lp,read := s,static} xs o t)
    (y : DSL.Examples.Liquidity.admits name {args,sender := lp,read := s,static} ys u v)
    (mode : Comparison) (first : mode.allows xs o) (second : mode.allows ys u) :
    xs = ys := by
  cases mode with
  | fixed => exact Eq.trans first (Eq.symm second)
  | successful =>
    have user : lp < 2^160 := by simpa [Ty.fits] using x.2.1
    obtain ⟨_,a,_⟩ := (success_iff pre user).mp ⟨x,first⟩
    obtain ⟨_,b,_⟩ := (success_iff pre user).mp ⟨y,second⟩
    exact (expected_success a).trans (expected_success b).symm

theorem Query.determined {q : Query} {xs ys : List Reply} {o u : Outcome} {v : State}
    (pre : Valid s) (x : q.step s xs o t) (y : q.step s ys u v)
    (first : q.compare.allows xs o) (second : q.compare.allows ys u) :
    o = u ∧ t = v := by
  have same := sameReplies pre x y q.compare first second
  subst ys
  have user : q.sender < 2^160 := by simpa [Ty.fits] using x.2.1
  have answer := total pre user q.name q.args q.static xs
  dsimp only at answer
  split at answer
  · exact False.elim (answer o t x)
  · obtain ⟨_,_,unique⟩ := answer
    obtain ⟨xo,xt⟩ := (unique _ _).mp x
    obtain ⟨yo,yt⟩ := (unique _ _).mp y
    exact ⟨xo.trans yo.symm,xt.trans yt.symm⟩

/-- Sequences admit arbitrary independent requests to each asset, not
    just transfers to the pool. The lists record only pool invocations.
    The optional continuity premise restricts the joint rate comparison
    to an unbroken LP epoch. Custody and noninterference do not require it. -/
inductive History (continuous : Bool) :
    State → State → State → List Query → List Outcome → State → State → State → Prop
  | nil (s a b : State) : History continuous s a b [] [] s a b
  | pool {s a b t a' b' r c d : State} {q : Query} {rs : List Reply} {out : Outcome}
      {qs : List Query} {os : List Outcome} :
      q.step s rs out t → q.compare.allows rs out → Committed out a b a' b' →
      (continuous = true → 0 < S t) →
      History continuous t a' b' qs os r c d →
      History continuous s a b (q::qs) (out::os) r c d
  | tokenA {s a a' b r c d : State} {sender : Nat} {name : String} {args : List Nat}
      {static : Bool} {out : Outcome} {qs : List Query} {os : List Outcome} :
      sender ≠ 256 → Token.admits name {args,sender,read := a,static} [] out a' →
      History continuous s a' b qs os r c d → History continuous s a b qs os r c d
  | tokenB {s a b b' r c d : State} {sender : Nat} {name : String} {args : List Nat}
      {static : Bool} {out : Outcome} {qs : List Query} {os : List Outcome} :
      sender ≠ 256 → Token.admits name {args,sender,read := b,static} [] out b' →
      History continuous s a b' qs os r c d → History continuous s a b qs os r c d

variable {continuous : Bool} {qs : List Query} {os : List Outcome}

theorem History.preserves (h : History continuous s a b qs os t a' b') (pre : Custody s a b) :
    Custody t a' b' ∧ held 256 a - X s ≤ held 256 a' - X t ∧
      held 256 b - Y s ≤ held 256 b' - Y t ∧ (continuous = true → NoDilution s t) := by
  induction h with
  | nil => exact ⟨pre,Nat.le_refl _,Nat.le_refl _,fun _ => .refl _⟩
  | tokenA other step _ ih =>
    obtain ⟨post,more⟩ := pre.outsideA other step
    obtain ⟨final,left,right,rate⟩ := ih post
    exact ⟨final,Nat.le_trans (Nat.sub_le_sub_right more _) left,right,rate⟩
  | tokenB other step _ ih =>
    obtain ⟨post,more⟩ := pre.outsideB other step
    obtain ⟨final,left,right,rate⟩ := ih post
    exact ⟨final,left,Nat.le_trans (Nat.sub_le_sub_right more _) right,rate⟩
  | pool step _ paid active _ ih =>
    obtain ⟨final,left,right,rate⟩ := ih (pre.call step paid)
    have margins := (pre.settlement step paid).surplus
    have gain := (step_properties pre.pool.valid step).2
    exact ⟨final,by rw [← margins.1]; exact left,by rw [← margins.2]; exact right,
      fun live => gain.trans (rate live) (active live)⟩

private inductive Replay : State → List Query → List Outcome → State → Prop
  | nil (s : State) : Replay s [] [] s
  | cons {s t r : State} {q : Query} {rs : List Reply} {out : Outcome}
      {qs : List Query} {os : List Outcome} :
      q.step s rs out t → q.compare.allows rs out → Replay t qs os r →
      Replay s (q::qs) (out::os) r

private theorem History.replay (h : History continuous s a b qs os t a' b') :
    Replay s qs os t := by
  induction h with
  | nil => exact .nil _
  | tokenA _ _ _ ih | tokenB _ _ _ ih => exact ih
  | pool step mode _ _ _ ih => exact .cons step mode ih

private theorem Replay.unique {trace : List Outcome} {u : State}
    (h : Replay s qs os t) (pre : Valid s) (j : Replay s qs trace u) : os = trace ∧ t = u := by
  induction h generalizing trace u with
  | nil => cases j; exact ⟨rfl,rfl⟩
  | cons x mode _ ih =>
    cases j with
    | cons y mode' rest =>
      obtain ⟨rfl,rfl⟩ := Query.determined pre x y mode mode'
      obtain ⟨rfl,rfl⟩ := ih (step_properties pre x).1 rest
      exact ⟨rfl,rfl⟩

/-- The two token ledgers and all direct calls may differ. For the same
    sequence of successful pool requests, or requests with fixed child
    responses, every output, log, call amount and final LP balance agrees. -/
theorem noninterference {live : Bool} {trace : List Outcome} {u c d c' d' : State}
    (pre : Valid s)
    (first : History continuous s a b qs os t a' b')
    (second : History live s c d qs trace u c' d') : os = trace ∧ t = u :=
  first.replay.unique pre second.replay

end FormalEVM.Liquidity
