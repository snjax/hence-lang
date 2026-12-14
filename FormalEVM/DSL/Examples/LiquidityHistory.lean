import FormalEVM.DSL.Examples.LiquidityTotal

namespace FormalEVM.DSL.Examples.Liquidity

inductive Reachable : State → Prop
  | create {creator : Nat} {out : Outcome} {s : State} :
      Liquidity.initializes creator [] out s → Reachable s
  | call {s : State} {name : String} {args : List Nat} {sender : Nat} {static : Bool}
      {rs : List Reply} {out : Outcome} {next : State} :
      Reachable s →
      Liquidity.admits name {args,sender,read := s,static} rs out next → Reachable next

variable {s next : State} {sender who : Nat} {static : Bool} {out : Outcome}

theorem Reachable.valid (h : Reachable s) : Valid s := by
  induction h with
  | create init => rw [Contract.default_zero (by rfl) init]; exact Valid.initial
  | call _ step ih => exact (step_properties ih step).1

theorem enter_reachable {locked : Bool} {name : String} {args : List Nat}
    {rs : List Reply} (pre : Reachable s)
    (step : Liquidity.enter locked name {args,sender,read := s,static} rs out next) :
    Reachable next := by
  cases locked with
  | false => exact .call pre ((Contract.enter_free ..).mp step)
  | true =>
    have eq := ((Contract.enter_locked (contract := Liquidity) (by rfl) ..).mp step).2.2
    rw [eq]
    exact pre

theorem Reachable.shares_fit (h : Reachable s) : S s < 2^256 := by
  induction h with
  | create init =>
    rw [Contract.default_zero (by rfl) init]
    exact Nat.zero_lt_succ _
  | @call s name args lp static rs out next past step ih =>
    cases result : out.result with
    | failure why =>
      rw [(Contract.rollback step result).1]
      exact ih
    | success n =>
      have user : lp < 2^160 := by simpa [Ty.fits] using step.2.1
      obtain ⟨_,success,_⟩ := (success_iff past.valid user).mp ⟨step,n,result⟩
      cases success with
      | seed wa => exact wa
      | @provide m _ _ _ _ _ _ pos cap =>
        change S s + m < 2^256
        omega
      | @remove m => exact Nat.lt_of_le_of_lt (Nat.sub_le _ m) ih
      | transfer => exact ih
      | swap d => cases d <;> exact ih
      | buy d => cases d <;> exact ih
      | read => exact ih

theorem Reachable.units_fit (h : Reachable s) (who : Nat) : U s who < 2^256 :=
  Nat.lt_of_le_of_lt (h.valid.limit _) h.shares_fit

/-- A user who held shares across an unbroken interval of positive supply
    benefits from the accumulated joint bound. A final exit and a fresh
    seed start a new epoch with a new initial price. -/
inductive Epoch (start : State) : State → Prop
  | begin : Valid start → 0 < S start → Epoch start start
  | call {s next : State} {name : String} {args : List Nat} {sender : Nat} {static : Bool}
      {rs : List Reply} {out : Outcome} :
      Epoch start s →
      Liquidity.admits name {args,sender,read := s,static} rs out next →
      0 < S next → Epoch start next

theorem Epoch.preserves (h : Epoch s next) : Valid next ∧ 0 < S next ∧ NoDilution s next := by
  induction h with
  | begin pre active => exact ⟨pre,active,.refl _⟩
  | call _ step active ih =>
    obtain ⟨post,gain⟩ := step_properties ih.1 step
    exact ⟨post,active,ih.2.2.trans gain ih.2.1⟩

def projection (n : Nat) : Outcome :=
  if n < 2^256 then {result := .success n} else {result := .failure .empty}

theorem projected {n : Nat} (fits : n < 2^256) :
    projection n = {result := .success n} := ite_eq_left fits

private def reader (name : String) (inputs : List Ty) (result : Expr) : Method :=
  {name,inputs,output := .uint,mutability := .view,result}

private theorem view_iff {name : String} {args : List Nat} (inputs : List Ty)
    (expr : Expr) {n : Nat}
    (lookup : Liquidity.method name = some (reader name inputs expr))
    (accept : (reader name inputs expr).toSignature.accepts args = true)
    (value : expr.eval {args,sender,read := s,static} = some n)
    (h : Reachable s) (user : sender < 2^160) :
    Liquidity.admits name {args,sender,read := s,static} [] out next ↔
      out = projection n ∧ next = s := by
  have addr : Ty.address.fits sender = true := by simp [Ty.fits,user]
  rw [Contract.admits_pure_iff Liquidity.checked lookup rfl accept addr h.valid.invariant]
  by_cases fits : n < 2^256 <;>
    simp [reader,Method.outputValue,Expr.output,Ty.fits,value,projection,Outcome.ofValue,fits]

theorem reservesA_iff (h : Reachable s) (user : sender < 2^160) :
    Liquidity.admits "reservesA" {sender,read := s,static} [] out next ↔
      out = projection (s (.scalar "reserveA")) ∧ next = s :=
  view_iff [] (.scalar "reserveA") rfl rfl rfl h user

theorem reservesB_iff (h : Reachable s) (user : sender < 2^160) :
    Liquidity.admits "reservesB" {sender,read := s,static} [] out next ↔
      out = projection (s (.scalar "reserveB")) ∧ next = s :=
  view_iff [] (.scalar "reserveB") rfl rfl rfl h user

theorem reservesA_success (h : Reachable s) (user : sender < 2^160)
    (fits : s (.scalar "reserveA") < 2^256) :
    Liquidity.admits "reservesA" {sender,read := s,static} [] out next ↔
      out = {result := .success (s (.scalar "reserveA"))} ∧ next = s := by
  rw [reservesA_iff h user, projected fits]

theorem reservesB_success (h : Reachable s) (user : sender < 2^160)
    (fits : s (.scalar "reserveB") < 2^256) :
    Liquidity.admits "reservesB" {sender,read := s,static} [] out next ↔
      out = {result := .success (s (.scalar "reserveB"))} ∧ next = s := by
  rw [reservesB_iff h user, projected fits]

theorem totalShares_iff (h : Reachable s) (user : sender < 2^160) :
    Liquidity.admits "totalShares" {sender,read := s,static} [] out next ↔
      out = {result := .success (s (.scalar "shares"))} ∧ next = s := by
  rw [← projected (n := s (.scalar "shares")) h.shares_fit]
  exact view_iff [] (.scalar "shares") rfl rfl rfl h user

theorem balanceOf_iff (h : Reachable s) (user : sender < 2^160) (addr : who < 2^160) :
    Liquidity.admits "balanceOf" {args := [who],sender,read := s,static} [] out next ↔
      out = {result := .success (s (.field "units" who))} ∧ next = s := by
  rw [← projected (n := s (.field "units" who)) (h.units_fit who)]
  exact view_iff [.address] (.field "units" (.arg 0)) rfl
    (by simp [reader,Signature.accepts,Ty.fits,addr]) rfl h user

end FormalEVM.DSL.Examples.Liquidity
