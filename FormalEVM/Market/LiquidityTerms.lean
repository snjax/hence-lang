import FormalEVM.IR.Auto.ServiceLimitRun
import FormalEVM.Market.Liquidity.Replay
import FormalEVM.DSL.Exchange.Liquidity.Add
import FormalEVM.DSL.Exchange.Liquidity.Remove

/-! Execute the LP source entries with the actual read and payment replies.
The method names and ABI price policies may vary independently. -/
namespace FormalEVM.Market.LiquidityTerms
open DSL DSL.Exchange DSL.Exchange.Full.Liquidity IR.Auto.ServiceLimits
open DSL.Service (Answer Action)
open Liquidity.Replay (addEntry removeEntry)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {a : Ambient} {s : State} {caller minimum maximum deadline q x y : Nat}
  {static : Bool} {rs : List Answer} {gs : List Bound} {name : String} {floor : Term.Floor} {i : EVM.Input}

def seedTrace (a : Ambient) (s : State) : Trace :=
  [.call (.abi (factory s) 0 registry [token s] .abi .closed) (.abi (.returned a.self))]

def reserveTrace (a : Ambient) (s : State) (q : Nat) : Trace :=
  [.call (.abi (token s) 0 Full.Liquidity.balanceOf [a.self] .abi .closed) (.abi (.returned q))]

abbrev Tail := List Answer → Trace → Verdict

def settled (s : State) (quote : Option (Nat × Nat)) (accept : Nat → Nat → Bool)
    (pay : Nat → Nat → Tail) : Tail := fun rest tr =>
  match quote with
  | none => stop s rest tr
  | some (x,y) => if accept x y then pay x y rest tr else stop s rest tr

def registryModel (a : Ambient) (s : State) (caller maximum : Nat) (static : Bool)
    (rs : List Answer) :=
  ask s rs [] (factory s) registry [token s] fun exchange rest tr =>
    if exchange = a.self then collect a s caller maximum a.balance static rest tr
    else stop s rest tr

def reserveModel (a : Ambient) (s : State) (quote : Nat → Option (Nat × Nat))
    (accept : Nat → Nat → Bool) (pay : Nat → Nat → Tail) (rs : List Answer) :=
  ask s rs [] (token s) Full.Liquidity.balanceOf [a.self] fun q => settled s (quote q) accept pay

def addition (a : Ambient) (s : State) (caller : Nat) (static : Bool)
    (gs : List Bound) (i : EVM.Input) :=
  reserveModel a s (fun q => proportion q (LP.supply s) a.value (a.balance-a.value) 1)
    (fun x y => gs.all (·.holds i x y) && decide (LP.supply s + y < 2^256))
    (fun x y => collect a s caller x y static)

def removal (a : Ambient) (s : State) (caller amount : Nat) (static : Bool)
    (gs : List Bound) (i : EVM.Input) :=
  reserveModel a s (fun q => proportion a.balance q amount (LP.supply s) 0)
    (fun x y => gs.all (·.holds i x y) && decide (amount ≤ LP.balance s caller))
    (fun x y => refund s caller amount x y static)

/-- A value can be a valid Nat in the DSL and still be too wide for a wire
    argument. Such a refusal happens before any observable child request. -/
theorem invalidRequest {c : Context} {vs : List Nat} {tr : Trace} {us : List Update}
    {target : Expr} {sig : Signature} {args : List Expr} {xs : List Action} {ts : List Ty}
    {ys : List Expr} (pre : Ambient.Clean s)
    (bad : wireArgs {c with responses := vs} sig.inputs args = none) :
    Matches a s (run c (live rs tr vs us) (Term.request target sig args :: xs) ts ys)
      (stop s rs tr) := by
  rw [run_cons]
  let f := live rs tr vs us
  let ctx := {c with responses := vs}
  have step : Service.Execution.step c f (Term.request target sig args) = some (f.fail .empty) := by
    change (do
      let some t := target.output .address ctx | return f.fail
      let some words := wireArgs ctx sig.inputs args | return f.fail
      f.invoke c.static (.abi t 0 sig words .abi .closed)) = _
    unfold ctx
    rw [bad]
    cases target.output .address {c with responses := vs} <;> rfl
  rw [step]
  change Matches _ _ (run c ((live rs tr vs us).fail .empty) xs ts ys) _
  rw [run_stopped]
  exact Matches.done pre _ _ _ _

private theorem oversized (ok : a.Valid) (pre : Ambient.Clean s) (sender : caller < 2^160)
    {tr : Trace} (nz : a.balance - a.value ≠ 0) (bad : ¬ deposit a q < 2^256) :
    Matches a s (run (frame a s caller [minimum,maximum,deadline] false)
      (live rs tr [q]) Term.mint [.uint] [Term.minted]) (stop s rs tr) := by
  have qty : Term.minted.eval (frame a s caller [minimum,maximum,deadline] false [q]) =
      some (minted a s) := by
    simp [Term.minted,Term.shares,Term.value,Term.cash,frame,Expr.eval,Ambient.inject,
      ok.payment,nz,minted,LP.supply]
  unfold Term.mint Term.mintPair
  rw [run_write (u := .credit (.field "units" caller) (minted a s))]
  rotate_left; exact congrArg (Option.map (Update.credit (.field "units" caller))) qty
  simp only [ite_false,Bool.false_eq_true,frame]
  rw [run_write (u := .credit (.scalar "shares") (minted a s))]
  rotate_left; exact congrArg (Option.map (Update.credit (.scalar "shares"))) qty
  simp [Term.contribute,run_check,Term.deposit,Term.minted,Term.cash,Term.value,Term.shares,
    Ambient.inject,Expr.eval,ok.payment,nz]
  apply invalidRequest pre
  unfold deposit at bad
  simp [transferFrom,wireArgs,Expr.output,Term.who,
    Expr.eval,Ambient.inject,Ty.fits,sender,ok.address,ok.payment,nz,bad]

/-- The shared pricing continuation checks both intermediate products and
    both quotients, then the complete, ordered list of user-supplied tests. -/
private def prices (u v l r : Expr) (gs : List Bound) (xs : List Action) :=
  Term.fits u :: Term.fits v :: Term.check l :: Term.check r ::
  (gs.map (fun g => Term.demand (g.test l r)) ++ xs)


/-- Evaluate both quotes once, preserving every possible refusal of user limits. -/
private theorem priced {c : Context} {tr : Trace} {xs : List Action} {ts : List Ty}
    {ys : List Expr} {u v l r : Expr}
    (first : (u.lt (.lit (2^256))).eval {c with responses := [q]} = some 1)
    (second : (v.lt (.lit (2^256))).eval {c with responses := [q]} = some 1)
    (left : l.eval {c with responses := [q]} = some x)
    (right : r.eval {c with responses := [q]} = some y)
    (decoded : ∀ g ∈ gs, c.args[g.idx]? = some (Token.arg i (4+32*g.idx))) :
    run c (live rs tr [q]) (prices u v l r gs xs) ts ys =
      if gs.all (·.holds i x y) then run c (live rs tr [q]) xs ts ys else done rs tr [] := by
  simp only [prices,Term.fits,run_demand,run_check,first,second,left,right,
    Option.isSome_some,ite_true]
  exact run_tests_eq gs left right decoded

private def pricing (gs : List Bound) : Service.Body := .finish (
  Term.demand ((Expr.lit 0).lt (.arg 0)) :: Term.check (Term.cash.sub Term.value) ::
  Term.readReserve :: prices (Term.value.mul (.response 0)) (Term.value.mul Term.shares)
    Term.deposit Term.minted gs (Term.fits (Term.shares.add Term.minted) :: Term.mint)
  ) [Term.minted]

private theorem issue (lo : minimum < 2^256) (hi : maximum < 2^256) (time : deadline < 2^256)
    (t : a.timestamp < deadline) (m : 0 < maximum) (v : 0 < a.value) :
    (addEntry gs name floor).execute a.value (frame a s caller [minimum,maximum,deadline] static) rs =
      (if 0 < LP.supply s then pricing gs else Term.freshWith floor).run [.uint]
        (frame a s caller [minimum,maximum,deadline] static) {pending := rs} := by
  have eq : addEntry gs name floor = issueWith name (pricing gs) floor := rfl
  rw [eq,enterIssue lo hi time,ite_eq_left ⟨t,m,v⟩]
  split <;> rfl

theorem seedAll (ok : a.Valid) (pre : Ambient.Clean s) (h : Valid s) (sender : caller < 2^160)
    (lo : minimum < 2^256) (hi : maximum < 2^256) (time : deadline < 2^256)
    (guards : LP.supply s = 0 ∧ a.timestamp < deadline ∧ 0 < maximum ∧ 0 < a.value ∧
      factory s ≠ 0 ∧ token s ≠ 0 ∧ floor.minimum ≤ a.value) :
    Matches a s ((addEntry gs name floor).execute a.value
      (frame a s caller [minimum,maximum,deadline] static) rs)
      (registryModel a s caller maximum static rs) := by
  obtain ⟨empty,t,m,v,ready⟩ := guards
  rw [issue lo hi time t m v,ite_eq_right (by simp [empty])]
  have api := fresh (floor := floor) (rs := rs) (minimum := minimum)
    (deadline := deadline) (static := static) ok pre h sender empty hi v
  rw [ite_eq_left ready] at api
  exact api

theorem seed (ok : a.Valid) (pre : Ambient.Clean s) (h : Valid s) (sender : caller < 2^160)
    (lo : minimum < 2^256) (hi : maximum < 2^256) (time : deadline < 2^256)
    (guards : LP.supply s = 0 ∧ a.timestamp < deadline ∧ 0 < maximum ∧ 0 < a.value ∧
      factory s ≠ 0 ∧ token s ≠ 0 ∧ floor.minimum ≤ a.value) :
    Matches a s ((addEntry gs name floor).execute a.value
      (frame a s caller [minimum,maximum,deadline] static) (.abi (.returned a.self) :: rs))
      (collect a s caller maximum a.balance static rs (seedTrace a s)) := by
  have api := seedAll (gs := gs) (name := name) (rs := .abi (.returned a.self) :: rs)
    ok pre h sender lo hi time guards (static := static)
  simpa only [registryModel,ask,registry,Ty.fits,ok.address,decide_true,ite_true,List.nil_append,seedTrace] using api

theorem addAll (ok : a.Valid) (pre : Ambient.Clean s) (h : Valid s) (sender : caller < 2^160)
    (lo : minimum < 2^256) (hi : maximum < 2^256) (time : deadline < 2^256)
    (guards : 0 < LP.supply s ∧ a.timestamp < deadline ∧ 0 < maximum ∧
      0 < a.value ∧ 0 < minimum)
    (decoded : ∀ g ∈ gs, [minimum,maximum,deadline][g.idx]? = some (Token.arg i (4+32*g.idx))) :
    Matches a s ((addEntry gs name floor).execute a.value
      (frame a s caller [minimum,maximum,deadline] false) rs)
      (addition a s caller false gs i rs) := by
  obtain ⟨pos,t,m,v,positive⟩ := guards
  rw [issue lo hi time t m v,ite_eq_left pos,pricing,run_start,run_demand,run_check]
  simp [Term.cash,Term.value,frame,Ambient.inject,Expr.eval,ok.payment,positive]
  unfold addition reserveModel
  apply Matches.ask pre
  · have target := h.metadata.token
    unfold token at *
    simp [Term.asset,Expr.output,Expr.eval,Ambient.inject,Ty.fits,target]
  · simp [Full.Liquidity.balanceOf,Term.who,wireArgs,Expr.output,Expr.eval,Ambient.inject,Ty.fits,ok.address]
  intro q rest _
  simp only [List.nil_append]
  by_cases fits : a.value*q < 2^256 ∧ a.value*LP.supply s < 2^256 ∧ a.balance-a.value ≠ 0
  · obtain ⟨first,second,nz⟩ := fits
    erw [priced (x := deposit a q) (y := minted a s)
      (c := frame a s caller [minimum,maximum,deadline] false) _ _ _ _ decoded]
    · unfold LP.supply at second
      by_cases tok : a.value*q/(a.balance-a.value)+1 < 2^256 <;> simp [Term.fits,Term.shares,Term.minted,Term.value,Term.cash,frame,Ambient.inject,
        run_demand,Expr.eval,ok.payment,nz,settled,proportion,first,second,v,Nat.pos_iff_ne_zero,tok,LP.supply,deposit,minted,ite_and]
      all_goals try simp only [decide_eq_true_eq]
      all_goals repeat' first
        | exact Matches.done pre _ _ _ _
        | exact issueTail ok pre h sender nz (by assumption) (by assumption)
        | exact oversized ok pre sender nz (by assumption)
        | split
      all_goals grind
    all_goals
      unfold LP.supply at second
      simp [Term.deposit,Term.minted,Term.cash,Term.value,Term.shares,frame,Ambient.inject,
        Expr.eval,ok.payment,first,second,nz,LP.supply,deposit,minted]
  · have no : proportion q (LP.supply s) a.value (a.balance-a.value) 1 = none := by
      unfold proportion; split <;> grind
    simp only [settled,no]
    unfold LP.supply at fits
    simp [prices,Term.fits,Term.deposit,Term.minted,Term.cash,Term.value,Term.shares,
      Ambient.inject,Expr.eval,run_demand,run_check,ok.payment]
    split <;> try exact Matches.done pre _ _ _ _
    split <;> try exact Matches.done pre _ _ _ _
    have zero : a.balance-a.value = 0 := by grind
    simp [zero]
    exact Matches.done pre _ _ _ _

theorem add (ok : a.Valid) (pre : Ambient.Clean s) (h : Valid s) (sender : caller < 2^160)
    (lo : minimum < 2^256) (hi : maximum < 2^256) (time : deadline < 2^256)
    (guards : 0 < LP.supply s ∧ a.timestamp < deadline ∧ 0 < maximum ∧
      0 < a.value ∧ 0 < minimum)
    (reserve : q < 2^256)
    (quote : proportion q (LP.supply s) a.value (a.balance-a.value) 1 = some (x,y))
    (decoded : ∀ g ∈ gs, [minimum,maximum,deadline][g.idx]? = some (Token.arg i (4+32*g.idx)))
    (holds : gs.all (·.holds i x y) = true) (fits : LP.supply s + y < 2^256) :
    Matches a s ((addEntry gs name floor).execute a.value
      (frame a s caller [minimum,maximum,deadline] false) (.abi (.returned q) :: rs))
      (collect a s caller x y false rs (reserveTrace a s q)) := by
  have api := addAll (name := name) (floor := floor) (rs := .abi (.returned q) :: rs)
    ok pre h sender lo hi time guards decoded
  have bound : Full.Liquidity.balanceOf.output.fits q = true := decide_eq_true reserve
  simpa only [addition,reserveModel,ask,bound,ite_true,List.nil_append,reserveTrace,settled,
    quote,holds,fits,decide_true,Bool.and_self] using api

private def redeemWith (name : String) (suffix : List Action) : Service.Entry :=
  { Term.redemption with name, body := .finish (
      Term.demand ((Expr.lit 0).lt (.arg 0)) ::
      Term.demand ((Expr.scalar "$timestamp").lt (.arg 3)) ::
      Term.demand ((Expr.lit 0).lt (.arg 1)) :: Term.demand ((Expr.lit 0).lt (.arg 2)) ::
      Term.demand ((Expr.lit 0).lt Term.shares) :: Term.readReserve :: suffix) [Term.eth,Term.tokens] }

private def withdrawal (gs : List Bound) :=
  prices ((Expr.arg 0).mul Term.cash) ((Expr.arg 0).mul (.response 0)) Term.eth Term.tokens gs
    (Term.check .sender :: Term.demand ((Expr.arg 0).le Term.units) :: Term.burn)

theorem removeAll {amount minETH minTokens : Nat}
    (ok : a.Valid) (pre : Ambient.Clean s) (h : Valid s) (sender : caller < 2^160)
    (fit : amount < 2^256) (eth : minETH < 2^256) (tokens : minTokens < 2^256)
    (time : deadline < 2^256)
    (guards : a.value = 0 ∧ 0 < amount ∧ a.timestamp < deadline ∧ 0 < minETH ∧
      0 < minTokens ∧ 0 < LP.supply s)
    (decoded : ∀ g ∈ gs, [amount,minETH,minTokens,deadline][g.idx]? =
      some (Token.arg i (4+32*g.idx))) :
    Matches a s ((removeEntry gs name).execute a.value
      (frame a s caller [amount,minETH,minTokens,deadline] static) rs)
      (removal a s caller amount static gs i rs) := by
  obtain ⟨zero,positive,t,me,mt,pos⟩ := guards
  have eq : removeEntry gs name = redeemWith name (withdrawal gs) := rfl
  rw [eq]
  simp only [Service.Entry.execute,redeemWith,Term.redemption]
  simp [Ty.fits,fit,eth,tokens,time,zero,run_start,frame,Term.shares,run_demand,
    Expr.eval,Ambient.inject,positive,t,me,mt,show 0 < s (.scalar "shares") from pos]
  unfold removal reserveModel
  apply Matches.ask pre
  · have target := h.metadata.token
    unfold token at *
    simp [Term.asset,Expr.output,Expr.eval,Ambient.inject,Ty.fits,target]
  · simp [Full.Liquidity.balanceOf,Term.who,wireArgs,Expr.output,Expr.eval,Ambient.inject,Ty.fits,ok.address]
  intro q rest _
  dsimp only
  have nz := Nat.ne_of_gt pos
  unfold withdrawal
  by_cases fits : amount*a.balance < 2^256 ∧ amount*q < 2^256
  · obtain ⟨first,second⟩ := fits
    have word := Nat.lt_of_le_of_lt (Nat.div_le_self _ (LP.supply s)) first
    erw [priced (x := amount*a.balance/LP.supply s) (y := amount*q/LP.supply s)
      (c := frame a s caller [amount,minETH,minTokens,deadline] static) _ _ _ _ decoded]
    · unfold LP.balance
      simp [settled,proportion,positive,pos,first,second,word,Term.units,frame,Ambient.inject,
        run_check,run_demand,Expr.eval,ite_and]
      split <;> try exact Matches.done pre _ _ _ _
      split
      · exact burnTail ok pre h sender (by assumption) pos first second
      · exact Matches.done pre _ _ _ _
    all_goals
      unfold LP.supply at nz
      simp [Term.eth,Term.tokens,Term.cash,Term.shares,frame,Ambient.inject,
        Expr.eval,first,second,nz,LP.supply]
  · have no : proportion a.balance q amount (LP.supply s) 0 = none := by
      unfold proportion; split <;> grind
    simp [settled,no,prices,Term.fits,Term.cash,Ambient.inject,Expr.eval,run_demand]
    split <;> try exact Matches.done pre _ _ _ _
    split <;> first | exact Matches.done pre _ _ _ _ | contradiction | grind

theorem remove {amount minETH minTokens : Nat}
    (ok : a.Valid) (pre : Ambient.Clean s) (h : Valid s) (sender : caller < 2^160)
    (fit : amount < 2^256) (eth : minETH < 2^256) (tokens : minTokens < 2^256)
    (time : deadline < 2^256)
    (guards : a.value = 0 ∧ 0 < amount ∧ a.timestamp < deadline ∧ 0 < minETH ∧
      0 < minTokens ∧ 0 < LP.supply s)
    (reserve : q < 2^256)
    (quote : proportion a.balance q amount (LP.supply s) 0 = some (x,y))
    (decoded : ∀ g ∈ gs, [amount,minETH,minTokens,deadline][g.idx]? =
      some (Token.arg i (4+32*g.idx)))
    (holds : gs.all (·.holds i x y) = true) (funded : amount ≤ LP.balance s caller) :
    Matches a s ((removeEntry gs name).execute a.value
      (frame a s caller [amount,minETH,minTokens,deadline] static) (.abi (.returned q) :: rs))
      (refund s caller amount x y static rs (reserveTrace a s q)) := by
  have api := removeAll (name := name) (rs := .abi (.returned q) :: rs)
    ok pre h sender fit eth tokens time guards decoded (static := static)
  have bound : Full.Liquidity.balanceOf.output.fits q = true := decide_eq_true reserve
  simpa only [removal,reserveModel,ask,bound,ite_true,List.nil_append,reserveTrace,settled,
    quote,holds,funded,decide_true,Bool.and_self] using api

end FormalEVM.Market.LiquidityTerms
