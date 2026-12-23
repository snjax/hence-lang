import Hence.Market.Direct.Transfer

namespace Hence.Market.Direct
open World World.Execution
open Liquidity (Origin Live Model)
open DSL.Exchange.Full.Liquidity (Trace stop)
open DSL.Exchange.Full.Trade
open DSL.Exchange (Exact)
set_option maxRecDepth 30000
set_option maxHeartbeats 750000
attribute [local irreducible] arg

variable {o : Origin} {p : Process} {tr : Trace} {m : Bytes} {d : Snapshot}
  {k : Arm} {n : Nat}

/-- If the quotation misses a user's limit the continuation is unreachable.
    Gas exhaustion is accounted for even in that branch. -/
theorem Checks.limit {f g : EVM.Frame} {fee fail : Nat} {ok : Prop} [Decidable ok]
    {model : Model} (h : Live o p o.source) (snap : snapshot p = d) (cpu : p.cpu = f)
    (path : Reaches d f g (decide ok) fee fail)
    (next : ok → Checks o (World.Execution.next p fee g p.journal) tr model) :
    Checks o p tr (fun rs => if ok then model rs else stop o.source rs tr) := by
  by_cases valid : ok
  · simp only [valid,decide_true,↓reduceIte] at path ⊢
    exact Checks.advance ((show ReadPath code d f fee g from path) p h.img snap cpu)
      rfl (next valid)
  simp only [valid,↓reduceIte]
  obtain ⟨g',_,rejected⟩ := path.rejected (by simp [valid]) h.img snap cpu o.entry
  unfold Checks
  rw [rejected]
  exact .rejected rfl

private theorem payout_ite (strict : Bool) (limit result : Nat) (ok bad : DSL.Exchange.Full.Liquidity.Verdict) :
    (if strict && result == limit then bad else if limit ≤ result then ok else bad) =
      if withinPrice strict limit result then ok else bad := by
  unfold withinPrice
  by_cases eq : result = limit
  · cases strict <;> simp [eq]
  · simp [eq, show limit < result ↔ limit ≤ result by omega]

private theorem Checks.payoutLimit {strict : Bool} {f g : EVM.Frame} {fee fail limit result : Nat}
    {model : Model} (h : Live o p o.source) (snap : snapshot p = d) (cpu : p.cpu = f)
    (path : Reaches d f g (decide (withinPrice strict limit result)) fee fail)
    (next : withinPrice strict limit result → Checks o (World.Execution.next p fee g p.journal) tr model) :
    Checks o p tr (fun rs =>
      if strict && result == limit then stop o.source rs tr
      else if limit ≤ result then model rs else stop o.source rs tr) := by
  simp only [payout_ite]
  exact Checks.limit h snap cpu path next

theorem Checks.settle (h : Live o p o.source) (snap : snapshot p = d)
    (cpu : p.cpu = ⟨k.price,n::k.stack d,m⟩)
    (mem : m.length = 64) (fit : n < 2^256) (ok : (env d).Valid)
    (valid : (k.order d).Valid) (silent : k = .receive ↔ d.input.data.length = 0) :
    Checks o p tr (fun rs =>
      settleAt (env d) o.source d.caller (k.trade d) false rs tr (k.order d).strict n) := by
  subst d
  have sender : (snapshot p).caller < 2^160 := p.env.sender.isLt
  have bounds := Order.bounds ok sender valid
  have fits := Nat.lt_of_le_of_lt ok.payment ok.balance
  let to : Address := ⟨(k.trade (snapshot p)).recipient,bounds.2.2.1⟩
  cases k <;> (try cases ‹Exact›)
  all_goals simp only [Arm.order,Order.strict,settleAt,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  case receive =>
    have yes : p.env.data.length = 0 := silent.mp rfl
    refine Checks.payoutLimit (strict:=payoutStrict) (model:=fun rs => sellETH o.source false p.env.sender.val
      p.env.sender.val p.env.value n [] rs tr) h rfl cpu
      (etherInput (snapshot p) m n p.env.sender.val 1) ?_
    intro _
    have finish := Checks.deliverTokens (tr:=tr) (to:=p.env.sender) (m:=m)
      (n:=n) (sold:=p.env.value) (h.step 42 ⟨2358,[n,p.env.value,n,p.env.sender.val],m⟩)
      rfl mem fit
    simp only [World.Execution.next,yes,↓reduceIte] at finish
    exact finish
  case ether.input tx =>
    have no : p.env.data.length ≠ 0 := fun e => by cases silent.mpr e
    refine Checks.payoutLimit (strict:=payoutStrict) (model:=fun rs => sellETH o.source false p.env.sender.val
      to.val p.env.value n [n] rs tr) h rfl cpu
      (etherInput (snapshot p) m n to.val (arg (snapshot p) 4)) ?_
    intro _
    have finish := Checks.deliverTokens (tr:=tr) (to:=to) (m:=m)
      (n:=n) (sold:=p.env.value) (h.step 42 ⟨2358,[n,p.env.value,n,to.val],m⟩)
      rfl mem fit
    simp only [World.Execution.next,no,↓reduceIte] at finish
    exact finish
  case ether.output tx =>
    have no : p.env.data.length ≠ 0 := fun e => by cases silent.mpr e
    let amount := arg (snapshot p) 4
    refine Checks.limit (model:=fun rs =>
      if 0 < p.env.value-n then
        DSL.Exchange.Full.Trade.pay o.source false rs tr p.env.sender.val (p.env.value-n)
          (sellETH o.source false p.env.sender.val to.val n amount [n])
      else sellETH o.source false p.env.sender.val to.val n amount [n] rs tr) h rfl cpu
      (etherOutput (snapshot p) m n to.val) ?_
    intro paid
    exact Checks.refunding (to:=to) (m:=m) (h.step _ _) rfl mem bounds.1 rfl no paid fits
  case token.input tx =>
    refine Checks.payoutLimit (strict:=saleStrict .input) (model:=fun rs => sellToken (env (snapshot p)) o.source false
      p.env.sender.val to.val (arg (snapshot p) 4) n n rs tr) h rfl cpu
      (tokensIn (snapshot p) m n to.val) ?_
    intro _
    exact Checks.payTokens (to:=to) (m:=m) (h.step _ _) rfl mem bounds.1 rfl
  case token.output tx =>
    simp only [Bool.beq_comm (a:=n)]
    refine Checks.payoutLimit (strict:=saleStrict .output) (model:=fun rs => sellToken (env (snapshot p)) o.source false
      p.env.sender.val to.val n (arg (snapshot p) 4) n rs tr) h rfl cpu
      (tokensOut (snapshot p) m n to.val) ?_
    intro _
    exact Checks.payTokens (to:=to) (m:=m) (h.step _ _) rfl mem fit rfl

end Hence.Market.Direct
