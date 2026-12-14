import FormalEVM.Liquidity.Custody

namespace FormalEVM.Vault
open DSL
open DSL.Examples (Token)

variable {pool owner n : Nat} {s t u : State} {name : String} {args : List Nat}

/-- The caller of transferFrom is the pool. The owner pays in the
    selected asset, with a finite or unlimited approval for the pool. -/
def CanPull (pool : Nat) (s : State) (owner n : Nat) : Prop :=
  owner ≠ 0 ∧ n ≤ s (Token.bal owner) ∧ n ≤ s (Token.limit owner pool)

theorem Asset.canPull_iff (h : Asset pool s) (addr : pool < 2^160) (nz : pool ≠ 0)
    (user : owner < 2^160) (wire : n < 2^256) :
    (∃ t, Child pool s "transferFrom" [owner,pool,n] t) ↔ CanPull pool s owner n := by
  constructor
  · rintro ⟨t,ev,step⟩
    have ok := ((Token.transferFrom_iff (out := {result := .success 1,trace := ev})
      (isStatic := false) h.reachable.valid.1 addr user addr wire).mp step).1
    by_cases enough : n ≤ s (Token.limit owner pool)
    · by_cases valid : owner ≠ 0
      · refine ⟨valid,Nat.le_of_not_gt fun short => ?_,enough⟩
        simp [Token.fromPlan,Token.sendPlan,enough,valid,nz,Nat.not_le_of_gt short] at ok
        split at ok <;> cases ok
      · have zero : owner = 0 := by omega
        subst owner
        simp [Token.fromPlan,enough] at ok
    · simp [Token.fromPlan,enough] at ok
  · rintro ⟨valid,funds,enough⟩
    refine ⟨Token.fromNext s owner pool pool n false,[.log "Transfer" [owner,pool,n]],
      (Token.transferFrom_iff (isStatic := false) h.reachable.valid.1 addr user addr wire).mpr
        ⟨?_,rfl⟩⟩
    simp [Token.fromPlan,Token.sendPlan,enough,valid,nz,funds]
    split <;> rfl

theorem Asset.canPush (h : Asset pool s) (addr : pool < 2^160) (nz : pool ≠ 0)
    (user : owner < 2^160) (valid : owner ≠ 0) (covered : n ≤ held pool s) :
    ∃ t, Child pool s "transfer" [owner,n] t := by
  have wire : n < 2^256 := Nat.lt_of_le_of_lt (Nat.le_trans covered h.bound) (by decide)
  unfold held at covered
  refine ⟨Token.sendNext s pool owner n false,[.log "Transfer" [pool,owner,n]],
    (Token.transfer_iff (isStatic := false) h.reachable.valid.1 addr user wire).mpr ⟨?_,rfl⟩⟩
  simp [Token.sendPlan,nz,valid,covered]

theorem Child.unique (h : Asset pool s) (addr : pool < 2^160)
    (x : Child pool s name args t) (y : Child pool s name args u) : t = u := by
  obtain ⟨a,ex⟩ := x
  obtain ⟨b,ey⟩ := y
  obtain ⟨_,_,_,eq⟩ := Token.total h.reachable addr name args false
  exact ((eq _ _).mp ex).2.trans ((eq _ _).mp ey).2.symm

end FormalEVM.Vault

namespace FormalEVM.Liquidity
open DSL DSL.Examples.Liquidity Vault
open DSL.Examples.V1 (Direction settledPlan)

/-- On the success graph the only three-argument asset calls are
    transferFrom. Each asset is called at most once, so both debits
    can be checked against the initial ledgers. -/
def Funded (a b : State) : List Effect → Prop
  | .call 30 _ [lp,_,n] .. :: more => CanPull 256 a lp n ∧ Funded a b more
  | .call 40 _ [lp,_,n] .. :: more => CanPull 256 b lp n ∧ Funded a b more
  | _ :: more => Funded a b more
  | [] => True

variable {s t a b a' b' : State} {lp dx dy result : Nat} {name : String}
  {args : List Nat} {static : Bool} {rs : List Reply} {p : Plan}

private theorem pair (h : Custody s a b) (user : lp < 2^160)
    (wa : dx < 2^256) (wb : dy < 2^256) :
    (∃ x y, Child 256 a "transferFrom" [lp,256,dx] x ∧
      Child 256 b "transferFrom" [lp,256,dy] y) ↔
        CanPull 256 a lp dx ∧ CanPull 256 b lp dy ∧ True := by
  rw [←h.left.canPull_iff (by decide) (by decide) user wa,
      ←h.right.canPull_iff (by decide) (by decide) user wb]
  constructor
  · rintro ⟨x,y,hx,hy⟩
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,trivial⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩,_⟩
    exact ⟨x,y,hx,hy⟩

private theorem trade (h : Custody s a b) (user : lp < 2^160)
    (d : Direction) (wire : dx < 2^256) (bound : dy ≤ s d.output) :
    (∃ x y, Committed (settledPlan d lp dx dy result).toOutcome a b x y) ↔
      Funded a b (settledPlan d lp dx dy result).trace := by
  cases d with
  | aToB =>
    have pull := h.left.canPull_iff (by decide) (by decide) user wire
    constructor
    · rintro ⟨x,y,hx,hy⟩
      exact ⟨pull.mp ⟨x,hx⟩,trivial⟩
    · rintro ⟨ok,_⟩
      obtain ⟨x,hx⟩ := pull.mpr ok
      obtain ⟨y,hy⟩ := h.right.canPush (by decide) (by decide) user ok.1
        (Nat.le_trans bound h.coverB)
      exact ⟨x,y,hx,hy⟩
  | bToA =>
    have pull := h.right.canPull_iff (by decide) (by decide) user wire
    constructor
    · rintro ⟨x,y,hy,hx⟩
      exact ⟨pull.mp ⟨y,hy⟩,trivial⟩
    · rintro ⟨ok,_⟩
      obtain ⟨y,hy⟩ := pull.mpr ok
      obtain ⟨x,hx⟩ := h.left.canPush (by decide) (by decide) user ok.1
        (Nat.le_trans bound h.coverA)
      exact ⟨x,y,hy,hx⟩

/-- Necessary and sufficient conditions to realize all successful child
    calls against the linked token specifications. The pool's ability to
    pay is derived from custody and the arithmetic, including zero-value
    legs of redemptions. No outgoing allowance or donation is needed. -/
theorem Custody.available_iff (h : Custody s a b) (user : lp < 2^160)
    (ok : Success s lp name args static rs p t) :
    (∃ x y, Committed p.toOutcome a b x y) ↔ Funded a b p.trace := by
  cases ok with
  | seed wa wb => exact pair h user wa wb
  | provide _ wa wb _ _ _ _ _ ha hb =>
    exact pair h user (Nat.lt_of_le_of_lt ha wa) (Nat.lt_of_le_of_lt hb wb)
  | @remove m _ _ _ _ _ _ fits valid =>
    have enough := Nat.le_trans fits (h.pool.valid.limit lp)
    obtain ⟨x,hx⟩ := h.left.canPush (by decide) (by decide) user valid
      (Nat.le_trans (payout_le enough (X s)) h.coverA)
    obtain ⟨y,hy⟩ := h.right.canPush (by decide) (by decide) user valid
      (Nat.le_trans (payout_le enough (Y s)) h.coverB)
    exact ⟨fun _ => trivial,fun _ => ⟨x,y,hx,hy⟩⟩
  | transfer | read => exact ⟨fun _ => trivial,fun _ => ⟨_,_,rfl,rfl⟩⟩
  | swap d wire _ hx hy =>
    exact trade h user d wire (Nat.le_of_lt (DSL.Examples.V1.input_bound hx hy _))
  | buy d _ limit _ _ hy enough =>
    exact trade h user d (Nat.lt_of_le_of_lt enough limit) (Nat.le_of_lt hy)

theorem Custody.unique (h : Custody s a b)
    (ok : Success s lp name args static rs p t)
    (paid : Committed p.toOutcome a b a' b') {x y : State}
    (also : Committed p.toOutcome a b x y) : x = a' ∧ y = b' := by
  cases ok with
  | seed | provide | remove =>
    exact ⟨Child.unique h.left (by decide) also.1 paid.1,
      Child.unique h.right (by decide) also.2 paid.2⟩
  | swap d | buy d =>
    cases d with
    | aToB =>
      exact ⟨Child.unique h.left (by decide) also.1 paid.1,
        Child.unique h.right (by decide) also.2 paid.2⟩
    | bToA =>
      exact ⟨Child.unique h.left (by decide) also.2 paid.2,
        Child.unique h.right (by decide) also.1 paid.1⟩
  | transfer | read => exact ⟨also.1.trans paid.1.symm,also.2.trans paid.2.symm⟩

theorem Custody.available (h : Custody s a b) (user : lp < 2^160)
    (ok : Success s lp name args static rs p t) (funds : Funded a b p.trace) :
    DSL.Examples.Liquidity.admits name {args,sender := lp,read := s,static} rs p.toOutcome t ∧
      ∃ x y, Custody t x y ∧ ∀ u v, Committed p.toOutcome a b u v ↔ u = x ∧ v = y := by
  obtain ⟨x,y,paid⟩ := (h.available_iff user ok).mpr funds
  have step := ((success_iff h.pool.valid user).mpr ⟨p,ok,rfl⟩).1
  refine ⟨step,x,y,h.call step paid,fun _ _ => ⟨h.unique ok paid,?_⟩⟩
  rintro ⟨rfl,rfl⟩
  exact paid

/-- Shares can only be held by a valid nonzero address other than the
    pool. This includes histories of self-transfers and failed transfers. -/
theorem holder (history : Reachable s) (pos : 0 < U s lp) :
    lp < 2^160 ∧ lp ≠ 0 ∧ lp ≠ 256 := by
  by_cases addr : lp < 2^160 ∧ lp ≠ 0 ∧ lp ≠ 256
  · exact addr
  exfalso
  apply Nat.ne_of_gt pos
  clear pos
  induction history with
  | create init => rw [Contract.default_zero (by rfl) init]; rfl
  | @call s name args user static rs out next past step ih =>
    cases result : out.result with
    | failure why => rw [(Contract.rollback step result).1]; exact ih
    | success n =>
      have wire : user < 2^160 := by simpa [Ty.fits] using step.2.1
      obtain ⟨_,ok,_⟩ := (success_iff past.valid wire).mp ⟨step,n,result⟩
      cases ok with
      | seed _ _ _ _ _ nz other | provide _ _ _ _ _ _ nz other | remove _ _ _ _ _ nz other =>
        have diff : user ≠ lp := by rintro rfl; exact addr ⟨wire,nz,other⟩
        simpa [seed,provide,remove,U,resize,replace,diff] using ih
      | @transfer dst m target _ _ nz other =>
        have diff : dst ≠ lp := by rintro rfl; exact addr ⟨target,nz,other⟩
        by_cases same : user = lp
        · subst user
          simp [U] at ih
          simp [transfer,U,move,credit,replace,diff,ih]
        · simpa [transfer,U,move,credit,replace,diff,same] using ih
      | swap d | buy d => cases d <;> exact ih
      | read => exact ih

/-- Every actual holder can redeem any positive tranche that pays at
    least one unit and meets their two minima. No assumption on the
    holder's token balances, approvals or child replies is needed. -/
theorem Custody.redeem (h : Custody s a b) {m minA minB : Nat}
    (pos : 0 < m) (fits : m ≤ U s lp)
    (left : minA ≤ payout (X s) m (S s)) (right : minB ≤ payout (Y s) m (S s))
    (nonempty : 0 < payout (X s) m (S s) + payout (Y s) m (S s)) :
    DSL.Examples.Liquidity.admits "remove" (liquidityRequest s lp m minA minB)
      DSL.Examples.V1.replies (exiting s lp m).toOutcome (remove s lp m) ∧
      ∃ x y, Committed (exiting s lp m).toOutcome a b x y ∧ Custody (remove s lp m) x y ∧
        held 256 x + payout (X s) m (S s) = held 256 a ∧
        held 256 y + payout (Y s) m (S s) = held 256 b := by
  obtain ⟨user,nz,other⟩ := holder h.pool (Nat.lt_of_lt_of_le pos fits)
  have enough := Nat.le_trans fits (h.pool.valid.limit lp)
  have wa : payout (X s) m (S s) < 2^256 := Nat.lt_of_le_of_lt
    (Nat.le_trans (payout_le enough _) h.bounds.1) (by decide)
  have wb : payout (Y s) m (S s) < 2^256 := Nat.lt_of_le_of_lt
    (Nat.le_trans (payout_le enough _) h.bounds.2) (by decide)
  obtain ⟨step,x,y,next,exactly⟩ := h.available user (.remove
    (Nat.lt_of_le_of_lt enough h.pool.shares_fit) (Nat.lt_of_le_of_lt left wa)
    (Nat.lt_of_le_of_lt right wb) pos fits nz other left right nonempty wa wb) trivial
  have paid := (exactly x y).mpr ⟨rfl,rfl⟩
  exact ⟨step,x,y,paid,next,
    (h.left.push (by decide) (by decide) user other wa paid.1).2,
    (h.right.push (by decide) (by decide) user other wb paid.2).2⟩

/-- A single remaining holder can always redeem both reserves exactly.
    The linked token ledgers then contain only their former excess. -/
theorem Custody.fullExit (h : Custody s a b) (active : 0 < S s) (only : U s lp = S s) :
    let t := remove s lp (S s)
    DSL.Examples.Liquidity.admits "remove" (liquidityRequest s lp (S s) (X s) (Y s))
      DSL.Examples.V1.replies (exiting s lp (S s)).toOutcome t ∧
      X t = 0 ∧ Y t = 0 ∧ S t = 0 ∧
      ∃ x y, Committed (exiting s lp (S s)).toOutcome a b x y ∧ Custody t x y ∧
        held 256 x = held 256 a - X s ∧ held 256 y = held 256 b - Y s := by
  have live := h.pool.valid.positive active
  obtain ⟨step,x,y,paid,next,left,right⟩ := h.redeem active (Nat.le_of_eq only.symm)
    (Nat.le_of_eq (payout_all active _).symm) (Nat.le_of_eq (payout_all active _).symm)
    (by rw [payout_all active]; exact Nat.lt_of_lt_of_le live.1 (Nat.le_add_right ..))
  rw [payout_all active] at left right
  refine ⟨step,?_,?_,?_,x,y,paid,next,by omega,by omega⟩
  · change X s - payout (X s) (S s) (S s) = 0
    rw [payout_all active,Nat.sub_self]
  · change Y s - payout (Y s) (S s) (S s) = 0
    rw [payout_all active,Nat.sub_self]
  · exact Nat.sub_self _

end FormalEVM.Liquidity
