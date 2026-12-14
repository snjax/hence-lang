import FormalEVM.DSL.Examples.V1Total

namespace FormalEVM.V1
open DSL DSL.Examples.V1

/-- Canonical decoding of the five independent parameters of the pool.
    There are no unconstrained keys, including invalid addresses or fields
    of other contracts. The LP address can be zero in the decoded model. -/
def model (lp shares initialB reserveA reserveB : Nat) : State :=
  replace (replace (replace (replace (replace empty (.field "units" lp) shares)
    (.scalar "shares") shares) (.scalar "initialB") initialB)
    (.scalar "reserveA") reserveA) (.scalar "reserveB") reserveB

theorem model_zero (lp : Nat) : model lp 0 0 0 0 = empty := by
  funext k
  simp [model,replace,empty]

theorem model_units (lp shares initialB a b who : Nat) :
    model lp shares initialB a b (.field "units" who) = if who = lp then shares else 0 := by
  simp [model,replace,empty,eq_comm]

/-- Exact state equality with a single issuer. Reserve bounds depend on
    custody and cannot follow from the pool's ABI reply witnesses alone. -/
structure Issued (s : State) (lp : Nat) : Prop where
  owner : lp < 2^160
  distinct : lp ≠ 256
  shares_pos : 0 < s (.scalar "shares")
  shares_fit : s (.scalar "shares") < 2^256
  base_pos : 0 < s (.scalar "initialB")
  base_fit : s (.scalar "initialB") < 2^256
  a_pos : 0 < s (.scalar "reserveA")
  b_pos : 0 < s (.scalar "reserveB")
  complete : s = model lp (s (.scalar "shares")) (s (.scalar "initialB"))
      (s (.scalar "reserveA")) (s (.scalar "reserveB"))

def Shape (s : State) : Prop := s = empty ∨ ∃ lp, Issued s lp

variable {s next : State} {lp who : Nat}

theorem Issued.units (h : Issued s lp) (who : Nat) :
    s (.field "units" who) = if who = lp then s (.scalar "shares") else 0 :=
  (congrFun h.complete _).trans (model_units _ _ _ _ _ _)

theorem Issued.unique {other : Nat} (h : Issued s lp) (otherOwner : Issued s other) :
    lp = other := by
  have own := h.units lp
  have alt := otherOwner.units lp
  have positive := h.shares_pos
  by_cases ne : lp = other
  · exact ne
  simp [ne] at own alt
  omega

theorem Issued.trade {dx dy : Nat} (h : Issued s lp) (d : Direction)
    (bound : dy < s d.output) : Issued (d.update s dx dy) lp := by
  have a := h.a_pos
  have b := h.b_pos
  refine ⟨h.owner,h.distinct,?_,?_,?_,?_,?_,?_,?_⟩
  · cases d <;> simpa [Direction.update,Direction.input,Direction.output,credit,replace]
      using h.shares_pos
  · cases d <;> simpa [Direction.update,Direction.input,Direction.output,credit,replace]
      using h.shares_fit
  · cases d <;> simpa [Direction.update,Direction.input,Direction.output,credit,replace]
      using h.base_pos
  · cases d <;> simpa [Direction.update,Direction.input,Direction.output,credit,replace]
      using h.base_fit
  · cases d <;> simp [Direction.update,Direction.input,Direction.output,credit,replace] at bound ⊢ <;>
      omega
  · cases d <;> simp [Direction.update,Direction.input,Direction.output,credit,replace] at bound ⊢ <;>
      omega
  · funext k
    have prior := congrFun h.complete k
    by_cases ka : Key.scalar "reserveA" = k
    · subst k
      simp [model,replace]
    by_cases kb : Key.scalar "reserveB" = k
    · subst k
      simp [model,replace]
    cases d <;>
      simp [Direction.update,Direction.input,Direction.output,credit,replace,model,ka,kb] at prior ⊢ <;>
      exact prior

theorem Shape.after {plan : Plan} (pre : Shape s) (move : Movement s plan next) : Shape next := by
  cases move with
  | unchanged => exact pre
  | @seed lp a b owner other ha hb pa pb =>
    right
    refine ⟨lp,owner,other,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [seeded,model,replace,pa,pb,ha,hb]
  | trade d _ _ _ _ hx bound _ =>
    rcases pre with rfl | ⟨lp,owner⟩
    · simp [empty] at hx
    exact .inr ⟨lp,owner.trade d bound⟩

/-- Induction covers creation, malformed requests, failures, views and
    successful swaps with arbitrary complete child replies. -/
theorem shape (h : Reachable s) : Shape s := by
  induction h with
  | create init => exact .inl (Contract.default_zero (by rfl) init)
  | call past step ih =>
    obtain ⟨_,_,move⟩ := movement past.valid step
    exact ih.after move

theorem enter_reachable {locked static : Bool} {name : String} {args : List Nat}
    {sender : Nat} {rs : List Reply} {out : Outcome} (pre : Reachable s)
    (step : DSL.Examples.V1.enter locked name {args,sender,read := s,static} rs out next) :
    Reachable next := by
  cases locked with
  | false => exact .call pre ((Contract.enter_free ..).mp step)
  | true =>
    have eq := ((Contract.enter_locked (contract := DSL.Examples.V1) (by rfl) ..).mp step).2.2
    rw [eq]
    exact pre

/-- Empty storage uses LP word zero. Even if a zero sender seeds the
    contract, positive shares unambiguously identify that case. -/
theorem representation (h : Reachable s) :
    ∃ lp, lp < 2^160 ∧ lp ≠ 256 ∧ (s (.scalar "shares") = 0 → lp = 0) ∧
      s = model lp (s (.scalar "shares")) (s (.scalar "initialB"))
        (s (.scalar "reserveA")) (s (.scalar "reserveB")) ∧
      ∀ who, s (.field "units" who) = if who = lp then s (.scalar "shares") else 0 := by
  rcases shape h with rfl | ⟨lp,active⟩
  · exact ⟨0,by decide,by decide,fun _ => rfl,(model_zero _).symm,fun _ => by simp [empty]⟩
  exact ⟨lp,active.owner,active.distinct,fun eq => absurd eq (Nat.ne_of_gt active.shares_pos),
    active.complete,active.units⟩

theorem shares_fit (h : Reachable s) : s (.scalar "shares") < 2^256 := by
  rcases shape h with rfl | ⟨_,active⟩
  · decide
  exact active.shares_fit

theorem units_fit (h : Reachable s) (who : Nat) : s (.field "units" who) < 2^256 := by
  obtain ⟨lp,_,_,_,_,units⟩ := representation h
  rw [units]
  split
  · exact shares_fit h
  · decide

/-- The only place a view narrows a mathematical value to uint256. -/
def projection (n : Nat) : Outcome :=
  if n < 2^256 then {result := .success n} else {result := .failure .empty}

theorem projected {n : Nat} (fits : n < 2^256) :
    projection n = {result := .success n} := ite_eq_left fits

private def reader (name : String) (inputs : List Ty) (result : Expr) : Method :=
  {name,inputs,output := .uint,mutability := .view,result}

variable {sender : Nat} {static : Bool} {out : Outcome}

private theorem view_iff {name : String} {args : List Nat} (inputs : List Ty)
    (expr : Expr) {n : Nat}
    (lookup : DSL.Examples.V1.method name = some (reader name inputs expr))
    (accept : (reader name inputs expr).toSignature.accepts args = true)
    (value : expr.eval {args,sender,read := s,static} = some n)
    (h : Reachable s) (user : sender < 2^160) :
    DSL.Examples.V1.admits name {args,sender,read := s,static} [] out next ↔
      out = projection n ∧ next = s := by
  have addr : Ty.address.fits sender = true := by simp [Ty.fits,user]
  rw [Contract.admits_pure_iff DSL.Examples.V1.checked lookup rfl accept addr h.valid.1]
  by_cases fits : n < 2^256 <;>
    simp [reader,Method.outputValue,Expr.output,Ty.fits,value,projection,Outcome.ofValue,fits]

theorem reservesA_iff (h : Reachable s) (user : sender < 2^160) :
    DSL.Examples.V1.admits "reservesA" {sender,read := s,static} [] out next ↔
      out = projection (s (.scalar "reserveA")) ∧ next = s :=
  view_iff [] (.scalar "reserveA") rfl rfl rfl h user

theorem reservesB_iff (h : Reachable s) (user : sender < 2^160) :
    DSL.Examples.V1.admits "reservesB" {sender,read := s,static} [] out next ↔
      out = projection (s (.scalar "reserveB")) ∧ next = s :=
  view_iff [] (.scalar "reserveB") rfl rfl rfl h user

theorem reservesA_success (h : Reachable s) (user : sender < 2^160)
    (fits : s (.scalar "reserveA") < 2^256) :
    DSL.Examples.V1.admits "reservesA" {sender,read := s,static} [] out next ↔
      out = {result := .success (s (.scalar "reserveA"))} ∧ next = s := by
  rw [reservesA_iff h user, projected fits]

theorem reservesB_success (h : Reachable s) (user : sender < 2^160)
    (fits : s (.scalar "reserveB") < 2^256) :
    DSL.Examples.V1.admits "reservesB" {sender,read := s,static} [] out next ↔
      out = {result := .success (s (.scalar "reserveB"))} ∧ next = s := by
  rw [reservesB_iff h user, projected fits]

theorem totalShares_iff (h : Reachable s) (user : sender < 2^160) :
    DSL.Examples.V1.admits "totalShares" {sender,read := s,static} [] out next ↔
      out = {result := .success (s (.scalar "shares"))} ∧ next = s := by
  rw [← projected (shares_fit h)]
  exact view_iff [] (.scalar "shares") rfl rfl rfl h user

theorem balanceOf_iff (h : Reachable s) (user : sender < 2^160) (addr : who < 2^160) :
    DSL.Examples.V1.admits "balanceOf" {args := [who],sender,read := s,static} [] out next ↔
      out = {result := .success (s (.field "units" who))} ∧ next = s := by
  rw [← projected (units_fit h who)]
  exact view_iff [.address] (.field "units" (.arg 0)) rfl
    (by simp [reader,Signature.accepts,Ty.fits,addr]) rfl h user

end FormalEVM.V1
