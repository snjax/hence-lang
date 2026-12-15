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

private theorem read {args : List Nat} {xs : List Action} {ts : List Ty} {ys : List Expr}
    (ok : a.Valid) (h : Valid s) (reserve : q < 2^256) :
    run (frame a s caller args static) (live (.abi (.returned q) :: rs))
      (Term.readReserve :: xs) ts ys =
    run (frame a s caller args static) (live rs (reserveTrace a s q) [q]) xs ts ys := by
  apply run_ask_returned (address := token s) (ns := [a.self])
  · have target := h.metadata.token
    unfold token at *
    simp [Term.asset,Expr.output,Expr.eval,frame,Ambient.inject,Ty.fits,target]
  · simp [Full.Liquidity.balanceOf,Term.who,wireArgs,Expr.output,Expr.eval,frame,Ambient.inject,Ty.fits,ok.address]
  · exact decide_eq_true reserve

/-- The shared pricing continuation checks both intermediate products and
    both quotients, then the complete, ordered list of user-supplied tests. -/
private def prices (u v l r : Expr) (gs : List Bound) (xs : List Action) :=
  Term.fits u :: Term.fits v :: Term.check l :: Term.check r ::
  (gs.map (fun g => Term.demand (g.test l r)) ++ xs)

private theorem priced {c : Context} {tr : Trace} {xs : List Action} {ts : List Ty}
    {ys : List Expr} {u v l r : Expr}
    (first : (u.lt (.lit (2^256))).eval {c with responses := [q]} = some 1)
    (second : (v.lt (.lit (2^256))).eval {c with responses := [q]} = some 1)
    (left : l.eval {c with responses := [q]} = some x)
    (right : r.eval {c with responses := [q]} = some y)
    (decoded : ∀ g ∈ gs, c.args[g.idx]? = some (Token.arg i (4+32*g.idx)))
    (holds : gs.all (·.holds i x y) = true) :
    run c (live rs tr [q]) (prices u v l r gs xs) ts ys = run c (live rs tr [q]) xs ts ys := by
  simp only [prices,Term.fits,run_demand,run_check,first,second,left,right,
    Option.isSome_some,ite_true]
  exact run_tests gs left right decoded holds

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

theorem seed (ok : a.Valid) (pre : Ambient.Clean s) (h : Valid s) (sender : caller < 2^160)
    (lo : minimum < 2^256) (hi : maximum < 2^256) (time : deadline < 2^256)
    (guards : LP.supply s = 0 ∧ a.timestamp < deadline ∧ 0 < maximum ∧ 0 < a.value ∧
      factory s ≠ 0 ∧ token s ≠ 0 ∧ floor.minimum ≤ a.value) :
    Matches a s ((addEntry gs name floor).execute a.value
      (frame a s caller [minimum,maximum,deadline] static) (.abi (.returned a.self) :: rs))
      (collect a s caller maximum a.balance static rs (seedTrace a s)) := by
  obtain ⟨empty,t,m,v,ready⟩ := guards
  rw [issue lo hi time t m v,ite_eq_right (by simp [empty])]
  have api := fresh (floor := floor) (rs := .abi (.returned a.self) :: rs) (minimum := minimum)
    (deadline := deadline) (static := static) ok pre h sender empty hi v
  rw [ite_eq_left ready] at api
  simpa only [ask,registry,Ty.fits,ok.address,decide_true,ite_true,List.nil_append,seedTrace] using api

private theorem factors {u v n d bonus : Nat}
    (eq : proportion u v n d bonus = some (x,y)) :
    d ≠ 0 ∧ n*u < 2^256 ∧ n*v < 2^256 ∧ x < 2^256 ∧ x = n*u/d+bonus ∧ y = n*v/d := by
  unfold proportion at eq
  split at eq
  · next valid =>
    obtain ⟨_,nz,first,second,bound⟩ := valid
    cases eq
    exact ⟨Nat.ne_of_gt nz,first,second,bound,rfl,rfl⟩
  · contradiction

theorem add (ok : a.Valid) (pre : Ambient.Clean s) (h : Valid s) (sender : caller < 2^160)
    (lo : minimum < 2^256) (hi : maximum < 2^256) (time : deadline < 2^256)
    (guards : 0 < LP.supply s ∧ a.timestamp < deadline ∧ 0 < maximum ∧
      0 < a.value ∧ 0 < minimum)
    (reserve : q < 2^256)
    (quote : proportion q (LP.supply s) a.value (a.balance-a.value) 1 = some (x,y))
    (decoded : ∀ g ∈ gs, [minimum,maximum,deadline][g.idx]? = some (Token.arg i (4+32*g.idx)))
    (holds : gs.all (·.holds i x y) = true) (fits : LP.supply s + y < 2^256) :
    Matches a s ((addEntry gs name floor).execute a.value
      (frame a s caller [minimum,maximum,deadline] static) (.abi (.returned q) :: rs))
      (collect a s caller x y static rs (reserveTrace a s q)) := by
  obtain ⟨pos,t,m,v,positive⟩ := guards
  obtain ⟨nz,first,second,word,rfl,rfl⟩ := factors quote
  rw [issue lo hi time t m v,ite_eq_left pos,pricing,run_start,
    run_demand,run_check,read ok h reserve,
    priced (c := frame a s caller [minimum,maximum,deadline] static) _ _ _ _ decoded holds]
  · have fit := fits
    unfold LP.supply at fit
    simp [Term.fits,Term.shares,Term.minted,Term.value,Term.cash,frame,Ambient.inject,
      run_demand,Expr.eval,positive,ok.payment,nz,fit]
    exact issueTail ok pre h sender nz word fits
  all_goals
    unfold LP.supply at second
    simp [Term.deposit,Term.minted,Term.cash,Term.value,Term.shares,frame,Ambient.inject,
      Expr.eval,ok.payment,first,second,nz,LP.supply]

private def redeemWith (name : String) (suffix : List Action) : Service.Entry :=
  { Term.redemption with name, body := .finish (
      Term.demand ((Expr.lit 0).lt (.arg 0)) ::
      Term.demand ((Expr.scalar "$timestamp").lt (.arg 3)) ::
      Term.demand ((Expr.lit 0).lt (.arg 1)) :: Term.demand ((Expr.lit 0).lt (.arg 2)) ::
      Term.demand ((Expr.lit 0).lt Term.shares) :: Term.readReserve :: suffix) [Term.eth,Term.tokens] }

private def withdrawal (gs : List Bound) :=
  prices ((Expr.arg 0).mul Term.cash) ((Expr.arg 0).mul (.response 0)) Term.eth Term.tokens gs
    (Term.check .sender :: Term.demand ((Expr.arg 0).le Term.units) :: Term.burn)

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
  obtain ⟨zero,positive,t,me,mt,pos⟩ := guards
  obtain ⟨nz,first,second,_,rfl,rfl⟩ := factors quote
  have eq : removeEntry gs name = redeemWith name (withdrawal gs) := rfl
  rw [eq]
  simp only [Service.Entry.execute,redeemWith,Term.redemption]
  simp [Ty.fits,fit,eth,tokens,time,zero,run_start,frame,Term.shares,run_demand,
    Expr.eval,Ambient.inject,positive,t,me,mt,show 0 < s (.scalar "shares") from pos]
  change Matches a s (run (frame a s caller [amount,minETH,minTokens,deadline] static)
    (live (.abi (.returned q) :: rs)) (Term.readReserve :: withdrawal gs) _ _) _
  rw [read (args := [amount,minETH,minTokens,deadline]) ok h reserve,
    withdrawal,priced (c := frame a s caller [amount,minETH,minTokens,deadline] static)
      _ _ _ _ decoded holds]
  · simp [Term.units,frame,Ambient.inject,run_check,run_demand,Expr.eval,
      show amount ≤ s (.field "units" caller) from funded]
    exact burnTail ok pre h sender funded pos first second
  all_goals
    unfold LP.supply at nz
    simp [Term.eth,Term.tokens,Term.cash,Term.shares,frame,Ambient.inject,
      Expr.eval,first,second,nz,LP.supply]

end FormalEVM.Market.LiquidityTerms
