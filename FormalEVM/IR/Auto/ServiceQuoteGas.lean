import FormalEVM.IR.Auto.ServiceQuery
import FormalEVM.IR.Auto.Remote.Reserve
import FormalEVM.IR.Auto.Batch.FrameCost

/-! Frame gas for the four checked reserve queries. No price, selector,
    destination or peer bytecode is built into the funding rule.
    The caller can supply a child cost contract or rely solely on the
    gas EIP-150 retains. Unsupported execution is never a revert. -/

namespace FormalEVM.IR.Auto.ServiceQuotes
open EVM World.Execution Market QuoteReplay
open World hiding Bytes
open FrameProof.Remote

/-- `some (need, spend)` separates the minimum child grant from an upper
    bound on the child's **consumption**. `none` permits arbitrary consumption. -/
abbrev ChildBudget := Option (Nat × Nat)

/-- Worst ABI/price tail uses nonzero jump destinations and a full reply. -/
def priceBudget (r : Route) :=
  22 + Exchange.Price.fee 1 1 r.exact (.success 0) + 23

/-- Cold access with empty memory bounds the same query after any earlier call. -/
def queryBudget := Query.firstFee [] + 2 + 3 + (3 + (memCost 36 - memCost 32)) +
  12 + Storage.sloadCost false

def callBudget (child : ChildBudget) (tail : Nat) :=
  match child with
  | some (need, spend) => Reserve.call 2602 need spend 38 tail
  | none => 2602 + 64 * (38 + tail)

/-- Gas at frame entry. Dispatch cost uses the checked selector, not the
    length of a worst-case collision chain. -/
def budget (plan : Bucket.Plan) (r : Route) (child : ChildBudget) :=
  115 + (Batch.Timed.Calls.routing plan r.entry.tag + Bucket.gateCost 36) + 43 +
    queryBudget + callBudget child (priceBudget r)

def budgetAll (plan : Bucket.Plan) (routes : List Route) (child : ChildBudget) :=
  (routes.map (fun r => budget plan r child)).foldr max 0

/-- This is a condition only at the actual child entry. Even a revert, an
    exception or a malformed ABI result is permitted when it meets the
    specified charge. In unbounded mode only termination is required. -/
def Reply (p : Process) (token : Address) (child : ChildBudget) : Prop :=
  let g := (Query.child p token).gas
  (child.getD (0,0)).1 ≤ g →
    ∃ a, run (Query.entry p token) (Query.child p token) = some a ∧
      (child.isSome → g - a.gasLeft ≤ (child.getD (0,0)).2)

def Peer (j : State) (f : World.Frame) (plan : Bucket.Plan) (token : Address)
    (r : Route) (pc reply : Nat) (child : ChildBudget) : Prop :=
  j.ledger.state.transient f.owner 0 = 0 → Region.allowed 36 (Pure.input f) →
  EVM.read 32 (f.data.drop 4) ≠ 0 → j.depth + 1 ≤ 1024 →
  Reply (asking j f plan r pc reply) token child

/-- A sufficient threshold is also a bound on consumption only if the
    child's consumption is bounded. Otherwise additional gas sent to the
    frame can be consumed by the child. -/
def Funded (child : ChildBudget) (cap gas : Nat) (result : Option Outcome) : Prop :=
  ∃ o, result = some o ∧ (o.exit = .reverted [] ∨ ∃ n, o.exit = .returned (write 32 n)) ∧
    (child.isSome → gas ≤ o.gasLeft + cap)

variable {j : State} {p : Process} {r : Route} {child : ChildBudget}
  {fee cap gas : Nat} {token : Address} {out : Option Outcome}

private theorem Funded.prepend {tail available : Nat}
    (h : Funded child tail available out)
    (le : child.isSome → gas + tail ≤ available + cap) : Funded child cap gas out := by
  obtain ⟨o,eq,ret,bound⟩ := h
  refine ⟨o,eq,ret,fun some => ?_⟩
  have := le some
  have := bound some
  omega

private theorem rejected (paid : fee ≤ p.env.gas) :
    Funded child fee p.env.gas (Gate.rejected j p fee) := by
  rw [Gate.rejected,ite_eq_right (Nat.not_lt.mpr paid)]
  exact ⟨_,rfl,.inl rfl,fun _ => Nat.le_of_eq (Nat.sub_add_cancel paid).symm⟩

private theorem returned {n : Nat} (paid : fee ≤ p.env.gas) :
    Funded child fee p.env.gas (Gate.finalResult j p fee p.journal (.returned (write 32 n))) := by
  rw [Gate.finalResult,ite_eq_right (Nat.not_lt.mpr paid)]
  exact ⟨_,rfl,.inr ⟨n,rfl⟩,fun _ => Nat.le_of_eq (Nat.sub_add_cancel paid).symm⟩

private theorem pricedFunded {reject exit eth tokens amount : Nat}
    (paid : priceBudget r ≤ p.env.gas) :
    Funded child (priceBudget r) p.env.gas (priced j p r reject exit eth tokens amount) := by
  have a : Exchange.Price.pushFee reject ≤ 3 := by unfold Exchange.Price.pushFee; split <;> decide
  have b : Exchange.Price.pushFee exit ≤ 3 := by unfold Exchange.Price.pushFee; split <;> decide
  simp only [priceBudget, Exchange.Price.fee, show Exchange.Price.pushFee 1 = 3 from rfl] at paid ⊢
  unfold priced
  dsimp only
  cases DSL.Exchange.ordered r.direction r.exact eth tokens amount with
  | failure err =>
    simp only [Exchange.Price.fee]
    exact (rejected (by omega)).prepend (by intro; omega)
  | success n =>
    simp only [Exchange.Price.fee]
    exact (returned (by omega)).prepend (by intro; omega)

theorem queryCold (p : Process) : Query.fee p ≤ queryBudget := by
  have head : 32 ≤ (Query.header p.cpu.memory).length := by
    simp only [Query.header,List.length_append,write_length]
    omega
  have word : 3 ≤ memCost (Query.header p.cpu.memory).length := by
    unfold memCost words
    omega
  have c32 : memCost 32 = 3 := rfl
  have c36 : memCost 36 = 6 := rfl
  have budget : queryBudget = 2141 := by decide
  rw [budget]
  simp only [Query.fee,Query.firstFee,Query.lastFee,c32,c36,Storage.sloadCost]
  split <;> omega

private theorem callCold (child : ChildBudget) (tail : Nat) :
    2602 + 38 + tail ≤ callBudget child tail := by
  cases child <;> simp only [callBudget, Reserve.call] <;> omega

/-- EIP-150, with a second option when no cost certificate for the peer is
    available. In that case 1/64 alone pays for the entire continuation. -/
private theorem launch {tail : Nat}
    (paid : callBudget child tail ≤ p.env.gas) (token : Address) :
    (child.getD (0,0)).1 ≤ StaticRead.grant p token ∧
    ∀ left, (child.isSome → StaticRead.grant p token - left ≤ (child.getD (0,0)).2) →
      let cost := StaticRead.fee p token + (StaticRead.grant p token - left) + 38 + tail
      cost ≤ p.env.gas ∧ (child.isSome → cost ≤ callBudget child tail) := by
  have cold := Reserve.cold p token
  cases child with
  | none =>
    refine ⟨Nat.zero_le _,fun left _ => ⟨?_,by simp⟩⟩
    simp only [callBudget] at paid
    have fwd : StaticRead.grant p token ≤ p.env.gas - StaticRead.fee p token -
        (p.env.gas - StaticRead.fee p token) / 64 := Nat.min_le_right _ _
    omega
  | some pair =>
    obtain ⟨need,spend⟩ := pair
    have h := Reserve.sufficient (threshold:=need) (spend:=spend) (guardFee:=38)
      (tail:=tail) cold paid
    refine ⟨h.1,fun left cost => ?_⟩
    have used : StaticRead.grant p token - left ≤ spend := cost rfl
    simp only [callBudget,Reserve.call]
    exact ⟨by omega,fun _ => by omega⟩

private theorem assessmentFunded {x reply exit reject : Nat}
    (paid : queryBudget + callBudget child (priceBudget r) ≤ p.env.gas)
    (peer : (Query.ready p).journal.depth + 1 ≤ 1024 → Reply p token child) :
    Funded child (queryBudget + callBudget child (priceBudget r)) p.env.gas
      (assessment j p token r x reply exit reject) := by
  have fee := queryCold p
  have save : (Query.ready p).env.gas = p.env.gas - Query.fee p := rfl
  have call : callBudget child (priceBudget r) ≤ (Query.ready p).env.gas := by omega
  have cold := Reserve.cold (Query.ready p) token
  have localCost := callCold child (priceBudget r)
  simp only [assessment,ite_eq_right (show ¬ p.env.gas < Query.fee p by omega),
    ite_eq_right (show ¬ (Query.ready p).env.gas < StaticRead.fee (Query.ready p) token by omega)]
  split
  · have state : (StaticRead.declined (Query.ready p) token [x,r.resumeAt,reply]).env.gas =
        (Query.ready p).env.gas - StaticRead.fee (Query.ready p) token := rfl
    exact (rejected (by omega)).prepend (by intro; omega)
  next depth =>
    obtain ⟨sufficient,remaining⟩ := launch call token
    obtain ⟨a,ran,bounded⟩ := peer (Nat.le_of_not_gt depth) sufficient
    obtain ⟨after,limit⟩ := remaining a.gasLeft bounded
    have actual : (Query.finish p token x r.resumeAt [reply] a).env.gas =
        (Query.ready p).env.gas - (StaticRead.fee (Query.ready p) token +
          (StaticRead.grant (Query.ready p) token - a.gasLeft)) :=
      StaticRead.exactGas ran [x,r.resumeAt,reply]
    simp only [ran,Option.bind]
    cases PeerCall.result a.exit with
    | none =>
      refine (rejected (by omega)).prepend ?_
      intro capped
      have := limit capped
      omega
    | some n =>
      simp only [ite_eq_right
        (show ¬ (Query.finish p token x r.resumeAt [reply] a).env.gas < 38 by omega)]
      have gas : (Query.back p token x r.resumeAt [reply] a).env.gas =
          (Query.finish p token x r.resumeAt [reply] a).env.gas - 38 := rfl
      refine (pricedFunded (by omega)).prepend ?_
      intro capped
      have := limit capped
      omega

variable {plan : Bucket.Plan} {pc reply exit : Nat} {f : World.Frame}

theorem receiptFunded (hit : Region.sig (Pure.input f) = r.entry.tag)
    (paid : budget plan r child ≤ f.gas) (peer : Peer j f plan token r pc reply child) :
    Funded child (budget plan r child) f.gas (receipt j f plan token r pc reply exit) := by
  have total : budget plan r child = prefixFee plan f + 43 + queryBudget +
      callBudget child (priceBudget r) := by
    simp only [budget,prefixFee,GatedBucket.cost,Bucket.groupCost,GatedLinear.cost,hit,
      Batch.Timed.Calls.routing]
  have first : 115 ≤ prefixFee plan f := Nat.le_add_right _ _
  have beginGas : (start j f).env.gas = f.gas := rfl
  unfold receipt
  split
  case isFalse =>
    rw [Gate.refusal,ite_eq_right (by omega)]
    exact ⟨_,rfl,.inl rfl,fun _ => by dsimp only; omega⟩
  next unlocked =>
    split
    case isFalse =>
      exact (rejected (by omega)).prepend (by intro; omega)
    next allowed =>
      have enough : 5 ≤ callBudget child (priceBudget r) :=
        Nat.le_trans (by omega) (callCold _ _)
      split
      · exact (rejected (by omega)).prepend (by intro; omega)
      next nonzero =>
        rw [ite_eq_right (by omega)]
        have gas : (asking j f plan r pc reply).env.gas = f.gas - (prefixFee plan f + 43) := rfl
        refine (assessmentFunded (by omega) ?_).prepend (by intro; omega)
        exact peer unlocked allowed nonzero

theorem budget_le_all {routes : List Route} (mem : r ∈ routes) :
    budget plan r child ≤ budgetAll plan routes child := by
  induction routes with
  | nil => contradiction
  | cons x xs ih =>
    change budget plan r child ≤ max (budget plan x child) (budgetAll plan xs child)
    rcases List.mem_cons.mp mem with same | rest
    · exact same ▸ Nat.le_max_left _ _
    · exact Nat.le_trans (ih rest) (Nat.le_max_right _ _)

variable {raw deps code ts receiver hs rs routes}

/-- Frame-level guarantee including the locked, early ABI, amount, depth,
    malformed/failed response and arithmetic rejection paths. -/
theorem Execution.funded
    (h : Execution raw deps code plan ts receiver hs rs routes pc reply exit)
    (r : Route) (route : r ∈ routes) (j : State) (f : World.Frame) (token : Address)
    (img : j.ledger.code f.codeAt = code) (native : Calls.precompile f.codeAt = false)
    (hit : Region.sig (Pure.input f) = EVM.methodID r.method.toSignature.canonical)
    (asset : (project j f.owner).current 0 = token.val) (eth : j.ledger.balance f.owner < modulus)
    (child : ChildBudget) (paid : budget plan r child ≤ f.gas)
    (peer : Peer j f plan token r pc reply child) :
    Funded child (budget plan r child) f.gas (run j f) := by
  rw [h.quotes r route j f token img native hit asset eth]
  exact receiptFunded (hit.trans (h.paths r route).selector) paid peer

/-- For an unpriced call only termination of the actual reserve read
    matters. A completed supported execution supplies that fact whenever
    the child is reached, independently of what it returned. -/
private theorem actualReply {x reject : Nat} {o : Outcome}
    (paid : queryBudget + callBudget none (priceBudget r) ≤ p.env.gas)
    (ran : assessment j p token r x reply exit reject = some o)
    (depth : (Query.ready p).journal.depth + 1 ≤ 1024) : Reply p token none := by
  have fee := queryCold p
  have save : (Query.ready p).env.gas = p.env.gas - Query.fee p := rfl
  have cold := Reserve.cold (Query.ready p) token
  have localCost := callCold none (priceBudget r)
  simp only [assessment,ite_eq_right (show ¬ p.env.gas < Query.fee p by omega),
    ite_eq_right (show ¬ (Query.ready p).env.gas < StaticRead.fee (Query.ready p) token by omega),
    ite_eq_right (Nat.not_lt.mpr depth)] at ran
  intro _
  cases e : run (Query.entry p token) (Query.child p token) with
  | none => simp only [e,Option.bind] at ran; contradiction
  | some a => exact ⟨a,rfl,by simp⟩

theorem Execution.unpriced {o : Outcome}
    (h : Execution raw deps code plan ts receiver hs rs routes pc reply exit)
    (r : Route) (route : r ∈ routes) (j : State) (f : World.Frame) (token : Address)
    (img : j.ledger.code f.codeAt = code) (native : Calls.precompile f.codeAt = false)
    (hit : Region.sig (Pure.input f) = EVM.methodID r.method.toSignature.canonical)
    (asset : (project j f.owner).current 0 = token.val) (eth : j.ledger.balance f.owner < modulus)
    (paid : budget plan r none ≤ f.gas) (ran : run j f = some o) :
    o.exit = .reverted [] ∨ ∃ data, o.exit = .returned data := by
  have peer : Peer j f plan token r pc reply none := by
    intro unlocked allowed nonzero depth
    have tag := hit.trans (h.paths r route).selector
    have total : budget plan r none = prefixFee plan f + 43 + queryBudget +
        callBudget none (priceBudget r) := by
      simp only [budget,prefixFee,GatedBucket.cost,Bucket.groupCost,GatedLinear.cost,tag,
        Batch.Timed.Calls.routing]
    have gas : (asking j f plan r pc reply).env.gas = f.gas - (prefixFee plan f + 43) := rfl
    rw [h.quotes r route j f token img native hit asset eth] at ran
    simp only [receipt,unlocked,allowed,ite_true,ite_eq_right nonzero,
      ite_eq_right (show ¬ f.gas < prefixFee plan f + 43 by omega)] at ran
    exact actualReply (by omega) ran depth
  obtain ⟨a,eq,ret,_⟩ := h.funded r route j f token img native hit asset eth none paid peer
  obtain rfl := Option.some.inj (eq.symm.trans ran)
  rcases ret with rev | ⟨n,ok⟩
  · exact .inl rev
  · exact .inr ⟨_,ok⟩

/-- One threshold for every certified route. -/
theorem Execution.fundedAll
    (h : Execution raw deps code plan ts receiver hs rs routes pc reply exit)
    (r : Route) (route : r ∈ routes) (j : State) (f : World.Frame) (token : Address)
    (img : j.ledger.code f.codeAt = code) (native : Calls.precompile f.codeAt = false)
    (hit : Region.sig (Pure.input f) = EVM.methodID r.method.toSignature.canonical)
    (asset : (project j f.owner).current 0 = token.val) (eth : j.ledger.balance f.owner < modulus)
    (child : ChildBudget) (paid : budgetAll plan routes child ≤ f.gas)
    (peer : Peer j f plan token r pc reply child) :
    Funded child (budgetAll plan routes child) f.gas (run j f) := by
  have le : budget plan r child ≤ budgetAll plan routes child := budget_le_all route
  exact (h.funded r route j f token img native hit asset eth child (Nat.le_trans le paid) peer).prepend
    (by intro; omega)

end FormalEVM.IR.Auto.ServiceQuotes
