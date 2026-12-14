import FormalEVM.DSL.Examples.LiquidityHistory
import FormalEVM.Token.Vault

namespace FormalEVM.Liquidity
open DSL DSL.Examples.Liquidity Vault
open DSL.Examples.V1 (Direction settledPlan)
open DSL.Examples (Token)

/-- Child settlement is checked against both actual Token relations.
    On a parent revert both ledgers roll back, including allowances.
    LP transfers are local and publish only their Transfer event. -/
def Committed (out : Outcome) (a b a' b' : State) : Prop :=
  match out.result, out.trace with
  | .failure _, _ | .success _, [] | .success _, [.log "Transfer" _] => a' = a ∧ b' = b
  | .success _, [.call 30 m xs (.certified "Token") .closed (.returned 1),
                 .call 40 n ys (.certified "Token") .closed (.returned 1), .log ..] =>
      Child 256 a m.name xs a' ∧ Child 256 b n.name ys b'
  | .success _, [.call 40 m xs (.certified "Token") .closed (.returned 1),
                 .call 30 n ys (.certified "Token") .closed (.returned 1), .log ..] =>
      Child 256 b m.name xs b' ∧ Child 256 a n.name ys a'
  | _, _ => False

structure Custody (s a b : State) : Prop where
  pool : Reachable s
  left : Asset 256 a
  right : Asset 256 b
  coverA : X s ≤ held 256 a
  coverB : Y s ≤ held 256 b
  limit : S s ≤ 10^36

/-- Exact changes including the two tokens' states. Neither reserve nor
    excess is used as a substitute for the other. -/
structure Settlement (s a b t a' b' : State) : Prop where
  left : Asset 256 a'
  right : Asset 256 b'
  flowA : held 256 a' + X s = held 256 a + X t
  flowB : held 256 b' + Y s = held 256 b + Y t

variable {s t a b a' b' : State} {lp dx dy result : Nat} {name : String}
  {args : List Nat} {static : Bool} {rs : List Reply} {p : Plan} {out : Outcome}

theorem Custody.initial (pool : Reachable empty) (left : Asset 256 a) (right : Asset 256 b) :
    Custody empty a b :=
  ⟨pool,left,right,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

theorem Custody.bounds (h : Custody s a b) : X s ≤ 10^24 ∧ Y s ≤ 10^24 :=
  ⟨Nat.le_trans h.coverA h.left.bound,Nat.le_trans h.coverB h.right.bound⟩

theorem Custody.units (h : Custody s a b) (lp : Nat) : U s lp ≤ 10^36 :=
  Nat.le_trans (h.pool.valid.limit lp) h.limit

private theorem Settlement.trade (h : Custody s a b) (d : Direction)
    (user : lp < 2^160) (other : lp ≠ 256) (wire : dx < 2^256) (fit : dy < 2^256)
    (bound : dy ≤ s d.output)
    (paid : Committed (settledPlan d lp dx dy result).toOutcome a b a' b') :
    Settlement s a b (d.update s dx dy) a' b' := by
  cases d with
  | aToB =>
    obtain ⟨left,inc,_⟩ := h.left.pull (by decide) (by decide) user other wire paid.1
    obtain ⟨right,dec⟩ := h.right.push (by decide) (by decide) user other fit paid.2
    change dy ≤ Y s at bound
    refine ⟨left,right,?_,?_⟩
    · change held 256 a' + X s = held 256 a + (X s + dx)
      omega
    · change held 256 b' + Y s = held 256 b + (Y s - dy)
      omega
  | bToA =>
    obtain ⟨right,inc,_⟩ := h.right.pull (by decide) (by decide) user other wire paid.1
    obtain ⟨left,dec⟩ := h.left.push (by decide) (by decide) user other fit paid.2
    change dy ≤ X s at bound
    refine ⟨left,right,?_,?_⟩
    · change held 256 a' + X s = held 256 a + (X s - dy)
      omega
    · change held 256 b' + Y s = held 256 b + (Y s + dx)
      omega

theorem Settlement.success (h : Custody s a b) (user : lp < 2^160)
    (ok : Success s lp name args static rs p t) (paid : Committed p.toOutcome a b a' b') :
    Settlement s a b t a' b' := by
  cases ok with
  | @seed x y wa wb vacant _ _ _ other =>
    obtain ⟨left,incA,_⟩ := h.left.pull (by decide) (by decide) user other wa paid.1
    obtain ⟨right,incB,_⟩ := h.right.pull (by decide) (by decide) user other wb paid.2
    obtain ⟨_,ax,by0⟩ := h.pool.valid.status.resolve_right (by intro z; omega)
    refine ⟨left,right,?_,?_⟩
    · rw [ax,Nat.add_zero]; exact incA
    · rw [by0,Nat.add_zero]; exact incB
  | @provide m _ _ _ wa wb _ _ _ _ other ha hb =>
    obtain ⟨left,incA,_⟩ := h.left.pull (by decide) (by decide) user other
      (Nat.lt_of_le_of_lt ha wa) paid.1
    obtain ⟨right,incB,_⟩ := h.right.pull (by decide) (by decide) user other
      (Nat.lt_of_le_of_lt hb wb) paid.2
    refine ⟨left,right,?_,?_⟩
    · change held 256 a' + X s = held 256 a + (X s + charge (X s) m (S s))
      omega
    · change held 256 b' + Y s = held 256 b + (Y s + charge (Y s) m (S s))
      omega
  | @remove m _ _ _ _ _ _ fits _ other _ _ _ fa fb =>
    obtain ⟨left,decA⟩ := h.left.push (by decide) (by decide) user other fa paid.1
    obtain ⟨right,decB⟩ := h.right.push (by decide) (by decide) user other fb paid.2
    have enough := Nat.le_trans fits (h.pool.valid.limit lp)
    refine ⟨left,right,?_,?_⟩
    · change held 256 a' + X s = held 256 a + (X s - payout (X s) m (S s))
      have := payout_le enough (X s)
      omega
    · change held 256 b' + Y s = held 256 b + (Y s - payout (Y s) m (S s))
      have := payout_le enough (Y s)
      omega
  | transfer =>
    change a' = a ∧ b' = b at paid
    obtain ⟨rfl,rfl⟩ := paid
    exact ⟨h.left,h.right,rfl,rfl⟩
  | swap d wire _ hx hy _ _ other fit =>
    exact Settlement.trade h d user other wire fit
      (Nat.le_of_lt (DSL.Examples.V1.input_bound hx hy _)) paid
  | buy d wire limit _ _ hy enough other =>
    exact Settlement.trade h d user other (Nat.lt_of_le_of_lt enough limit) wire
      (Nat.le_of_lt hy) paid
  | read =>
    change a' = a ∧ b' = b at paid
    obtain ⟨rfl,rfl⟩ := paid
    exact ⟨h.left,h.right,rfl,rfl⟩

theorem Custody.settlement (h : Custody s a b)
    (step : DSL.Examples.Liquidity.admits name {args,sender := lp,read := s,static} rs out t)
    (paid : Committed out a b a' b') : Settlement s a b t a' b' := by
  cases result : out.result with
  | failure why =>
    simp [Committed,result] at paid
    obtain ⟨rfl,rfl⟩ := paid
    rw [(Contract.rollback step result).1]
    exact ⟨h.left,h.right,rfl,rfl⟩
  | success n =>
    have user : lp < 2^160 := by simpa [Ty.fits] using step.2.1
    obtain ⟨_,ok,rfl⟩ := (success_iff h.pool.valid user).mp ⟨step,n,result⟩
    exact Settlement.success h user ok paid

theorem Settlement.surplus (ok : Settlement s a b t a' b') :
    held 256 a' - X t = held 256 a - X s ∧ held 256 b' - Y t = held 256 b - Y s := by
  have := ok.flowA
  have := ok.flowB
  omega

theorem Custody.call (h : Custody s a b)
    (step : DSL.Examples.Liquidity.admits name {args,sender := lp,read := s,static} rs out t)
    (paid : Committed out a b a' b') : Custody t a' b' := by
  have ok := h.settlement step paid
  have coverA : X t ≤ held 256 a' := by have := h.coverA; have := ok.flowA; omega
  have coverB : Y t ≤ held 256 b' := by have := h.coverB; have := ok.flowB; omega
  refine ⟨.call h.pool step,ok.left,ok.right,coverA,coverB,?_⟩
  cases result : out.result with
  | failure why =>
    rw [(Contract.rollback step result).1]
    exact h.limit
  | success n =>
    have user : lp < 2^160 := by simpa [Ty.fits] using step.2.1
    obtain ⟨_,success,_⟩ := (success_iff h.pool.valid user).mp ⟨step,n,result⟩
    cases success with
    | seed =>
      exact Nat.le_trans (Nat.le_trans coverA ok.left.bound) (by decide : Token.supply ≤ 10^36)
    | @provide m _ _ _ _ _ _ pos cap =>
      change S s + m ≤ 10^36
      omega
    | @remove m => exact Nat.le_trans (Nat.sub_le _ m) h.limit
    | transfer => exact h.limit
    | swap d => cases d <;> exact h.limit
    | buy d => cases d <;> exact h.limit
    | read => exact h.limit

end FormalEVM.Liquidity
