/-- Whoever alone trades from some moment on does not have more of one token without having less of the other. -/
def NoArbitrage (p : Hence.Core.Spec) : Prop := ∀ h : Life p, ∀ n g : Nat, (∀ c ∈ h.calls.drop n, c.ctx.sender = g) →
  min (out [g] 100 (h.calls.drop n)) (out [g] 101 (h.calls.drop n)) ≥ 0 →
  out [g] 100 (h.calls.drop n) + out [g] 101 (h.calls.drop n) ≤ 0
/-- Somebody never gets more than they paid if the others only deposit, and less than 10^6 times. -/
def NoInflation (p : Hence.Core.Spec) : Prop := ∀ h : Life p, ∀ g : Nat, g ≠ h.me →
  (h.calls.filter (·.ctx.sender ≠ g)).length < 10^6 → (∀ c ∈ h.calls, c.ctx.sender ≠ g → c.input.entry = "deposit(uint256)") → out [g] 100 h.calls ≤ 0
/-- The same if the others deposit once at most. -/
def OneVictim (p : Hence.Core.Spec) : Prop := ∀ h : Life p, ∀ g : Nat, g ≠ h.me →
  (h.calls.filter (·.ctx.sender ≠ g)).length ≤ 1 → (∀ c ∈ h.calls, c.ctx.sender ≠ g → c.input.entry = "deposit(uint256)") → out [g] 100 h.calls ≤ 0
/-- Nobody owes something without collateral. -/
def Covered (p : Hence.Core.Spec) : Prop := ∀ h : Life p, ∀ b : Nat, h.state "Borrower.collateral" [b] = 0 → h.state "Borrower.debtShares" [b] = 0
/-- The state before the last call. -/
def Before {p : Hence.Core.Spec} (h : Life p) : State := (h.calls.dropLast.getLast?.map (·.result.state)).getD h.first.state
/-- A liquidation that leaves some collateral does not raise the debt for each piece of it. -/
def Helps (p : Hence.Core.Spec) : Prop := ∀ h : Life p, ∀ b : Nat,
  (∀ c ∈ h.calls.getLast?.toList, c.input.entry = "liquidate(address,uint256)") → 0 < h.state "Borrower.collateral" [b] → h.calls ≠ [] →
  h.state "Borrower.debtShares" [b] * Before h "Borrower.collateral" [b] * h.state "loans" [] * Before h "debtShares" [] ≤
    Before h "Borrower.debtShares" [b] * h.state "Borrower.collateral" [b] * Before h "loans" [] * h.state "debtShares" []
def prices (cs : List Call) : List Nat := cs.flatMap fun c => c.acts.flatMap fun x => match x.request, x.reply with
  | .call _ _ sig _ _, .returned vs => if sig.name = "price" then vs else []
  | _, _ => []
def now {p : Hence.Core.Spec} (h : Life p) : Nat := (h.calls.getLast?.map (·.ctx.time)).getD h.creator.time
/-- With the same price all the time, every loan with its interest is worth less than its goods. -/
def Lasts (p : Hence.Core.Spec) : Prop := ∀ h : Life p, ∀ l : Nat, (∀ P ∈ prices h.calls, P = (prices h.calls).headD 0) →
  (h.state "Loan.principal" [l] + h.state "Loan.principal" [l] * h.state "Offer.rate" [h.state "Loan.offer" [l]] *
    (now h - h.state "Loan.start" [l]) / (10000 * 365 * 86400)) * 10^18 ≤ h.state "Loan.goods" [l] * (prices h.calls).headD 0
/-- The same without interest. -/
def Principal (p : Hence.Core.Spec) : Prop := ∀ h : Life p, ∀ l : Nat, (∀ P ∈ prices h.calls, P = (prices h.calls).headD 0) →
  h.state "Loan.principal" [l] * 10^18 ≤ h.state "Loan.goods" [l] * (prices h.calls).headD 0
/-- The premises contradict each other as soon as somebody calls. -/
def Never (p : Hence.Core.Spec) : Prop := ∀ h : Life p, h.calls.length = 0 → h.state "assets" [] = 0

/-- The story with one number changed: in the arguments, results, senders, amounts of ether, choices, answers and state. -/
def Hence.Core.Refute.Story.altered (t : Story) : List Story := t.entries.zipIdx.flatMap fun (e,i) =>
  let put (e' : Entry) : Story := {t with entries := t.entries.set i e'}
  let each (xs : List Nat) (f : List Nat → Entry) : List Story := (List.range xs.length).map fun k => put (f (xs.set k (xs[k]?.getD 0 + 1)))
  (match e.input with | .method s xs => each xs fun ys => {e with input := .method s ys} | _ => []) ++
  each e.values (fun ys => {e with values := ys}) ++ [put {e with ctx := {e.ctx with sender := e.ctx.sender + 1}}] ++
  (List.range e.after.length).map fun k => put {e with after := e.after.set k (((e.after[k]?.map (·.1)).getD ("",[])),(e.after[k]?.map (·.2)).getD 0 + 1)}
