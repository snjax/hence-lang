import FormalEVM.V1.Funding

namespace FormalEVM.V1
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 700000

def refill (p : Process) (gas : Nat) : Process := {p with env := {p.env with gas}}

namespace Order
variable {o : Order} {p : Process}
variable {ka kb : Token.Scope} {sa sb ta tb : DSL.State}

theorem firstRefill (o : Order) (p : Process) (g : Nat) : o.first (refill p g) = o.first p := by
  cases o <;> rfl

theorem secondRefill (o : Order) (p : Process) (g : Nat) : o.second (refill p g) = o.second p := by
  cases o <;> rfl

/-- Preparation, two possibly cold calls, EIP-150 retained gas and both
    return checks. The subsequent commit is billed separately. -/
def reserve : Nat := 75000

private theorem feeBound (c : Site) (q : Process) : c.fee q ≤ 2600 := by
  unfold Site.fee
  split <;> decide

private theorem enough (o : Order) (fa fb ca cb na nb : Nat)
    (priceA : fa ≤ 2600) (priceB : fb ≤ 2600)
    (leA : ca ≤ na) (leB : cb ≤ nb)
    (limA : na ≤ Token.MaxGas.reserve) (limB : nb ≤ Token.MaxGas.reserve) :
    (100+22+2+o.priceA+2) + max (Site.minimum fa ca na)
      (fa + ca + 41 + (o.priceB+2) + Site.minimum fb cb nb) ≤ reserve := by
  have first : o.priceA ≤ 40 := by cases o <;> simp [Order.priceA]
  have second : o.priceB ≤ 39 := by cases o <;> simp [Order.priceB]
  unfold reserve Site.minimum
  unfold Token.MaxGas.reserve at limA limB
  omega

/-- There is a single successful execution cost and a single journal for
    every sufficiently funded execution. Neither transferred amount,
    token state, allowance, logs nor refund depends on the extra gas. -/
theorem liveBound (good : o.valid) (installed : image p = code) (cpu : p.cpu = o.ready)
    (certA : (o.first p).Enabled ka sa p) (certB : (o.second p).Enabled kb sb p)
    (pool : p.env.owner.val = 256) (mutable : p.env.readOnly = false)
    (room : p.journal.depth + 1 ≤ 1024)
    (childA : Child sa (Token.method (o.first p).packet.method).name (o.first p).packet.args ta)
    (childB : Child sb (Token.method (o.second p).packet.method).name (o.second p).packet.args tb) :
    ∃ need cost fixed, need ≤ reserve ∧ cost ≤ need ∧ ∀ gas, need ≤ gas →
      let q := refill p gas
      ∃ a b, o.Paid ka kb sa sb q a b ∧ Path q (o.finish q a b) ∧
        (o.finish q a b).env.gas = gas - cost ∧ (o.finish q a b).journal = fixed := by
  let ca := o.first p
  let cb := o.second p
  let start := o.startA p
  have first : ca.Enabled ka sa start :=
    ⟨certA.native,certA.installed,certA.valid,certA.rep,certA.fits,certA.covers⟩
  obtain ⟨costA,needA,postA,budgetA⟩ := first.budget pool mutable childA
  let mid := {start with journal := ca.settled start.journal postA}
  have initial : cb.Enabled kb sb start :=
    ⟨certB.native,certB.installed,certB.valid,certB.rep,certB.fits,certB.covers⟩
  have second : cb.Enabled kb sb mid := initial.sibling (o.distinct p good) postA
  obtain ⟨costB,needB,postB,budgetB⟩ := second.budget pool mutable childB
  let prepA := 100+22+2+o.priceA+2
  let prepB := o.priceB+2
  let minA := Site.minimum (ca.fee start) costA needA
  let minB := Site.minimum (cb.fee mid) costB needB
  let paidA := ca.fee start + costA + 41
  let paidB := cb.fee mid + costB + 41
  have leA : paidA ≤ minA := by unfold paidA minA Site.minimum; omega
  have leB : paidB ≤ minB := by unfold paidB minB Site.minimum; omega
  refine ⟨prepA + max minA (paidA + prepB + minB),prepA+paidA+prepB+paidB,
    cb.settled mid.journal postB,
    enough o _ _ _ _ _ _ (feeBound ca start) (feeBound cb mid)
      budgetA.le budgetB.le budgetA.limit budgetB.limit,by omega,?_⟩
  intro gas enough
  let q := refill p gas
  have qa : o.first q = ca := firstRefill o p gas
  have qb : o.second q = cb := secondRefill o p gas
  have front := setup (p := q) good installed cpu mutable
  rw [qa] at front
  have gasA : (o.startA q).env.gas = gas-prepA := rfl
  have need : Site.minimum (ca.fee (o.startA q)) costA needA ≤ (o.startA q).env.gas := by
    change minA ≤ _
    omega
  have enableA : ca.Enabled ka sa (o.startA q) := first.move rfl rfl rfl
  obtain ⟨a,ha,yesA,pathA,leftA,jA⟩ := Site.funded enableA (o.siteA p) (o.smallA p) installed
    room (budgetA.move rfl rfl rfl) need
  have gasAfter : (ca.after (o.startA q) a).env.gas = gas - prepA - paidA := leftA
  have reachA : Path q (ca.after (o.startA q) a) :=
    (front.path (show prepA ≤ gas by omega)).trans pathA
  have journal : (ca.after (o.startA q) a).journal = mid.journal := jA
  have codeA : image ((o.first q).after (o.startA q) a) = code := by
    rw [qa,image,journal]
    exact installed
  have middle := again good codeA
  rw [qa,qb] at middle
  have ready : Path q (cb.atCall (o.startB q a)) :=
    reachA.trans (middle.path (show prepB ≤ (ca.after (o.startA q) a).env.gas by omega))
  have gasB : (o.startB q a).env.gas = gas - prepA - paidA - prepB := middle.gas.trans
    (congrArg (· - prepB) gasAfter)
  have jB : (o.startB q a).journal = mid.journal := by
    unfold startB
    rw [qa]
    exact journal
  have feeB : cb.fee (o.startB q a) = cb.fee mid := by rw [Site.fee,jB]; rfl
  have need' : Site.minimum (cb.fee (o.startB q a)) costB needB ≤ (o.startB q a).env.gas := by
    rw [feeB]
    change minB ≤ _
    omega
  have enableB : cb.Enabled kb sb (o.startB q a) := second.move jB rfl rfl
  have roomB : (o.startB q a).journal.depth + 1 ≤ 1024 := by rw [jB]; exact room
  obtain ⟨b,hb,yesB,pathB,leftB,final⟩ := Site.funded enableB (o.siteB p) (o.smallB p) codeA
    roomB (budgetB.move jB rfl rfl) need'
  have paid : o.Paid ka kb sa sb q a b := by
    refine ⟨good,mutable,?_,yesA,?_,yesB⟩
    · rw [qa]; exact ha
    · rw [qb]; exact hb
  refine ⟨a,b,paid,?_,?_,?_⟩
  · change Path q (o.finish q a b)
    rw [finish,qb]
    exact ready.trans pathB
  · change (o.finish q a b).env.gas = _
    rw [finish,qb,leftB,feeB,gasB]
    unfold paidB; omega
  · change (o.finish q a b).journal = _
    rw [finish,qb,final,jB]

theorem live (good : o.valid) (installed : image p = code) (cpu : p.cpu = o.ready)
    (certA : (o.first p).Enabled ka sa p) (certB : (o.second p).Enabled kb sb p)
    (pool : p.env.owner.val = 256) (mutable : p.env.readOnly = false)
    (room : p.journal.depth + 1 ≤ 1024)
    (childA : Child sa (Token.method (o.first p).packet.method).name (o.first p).packet.args ta)
    (childB : Child sb (Token.method (o.second p).packet.method).name (o.second p).packet.args tb) :
    ∃ need cost fixed, cost ≤ need ∧ ∀ gas, need ≤ gas →
      let q := refill p gas
      ∃ a b, o.Paid ka kb sa sb q a b ∧ Path q (o.finish q a b) ∧
        (o.finish q a b).env.gas = gas - cost ∧ (o.finish q a b).journal = fixed := by
  obtain ⟨need,cost,fixed,_,paid⟩ :=
    liveBound good installed cpu certA certB pool mutable room childA childB
  exact ⟨need,cost,fixed,paid⟩

end Order
end FormalEVM.V1
