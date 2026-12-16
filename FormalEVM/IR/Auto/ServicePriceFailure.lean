import FormalEVM.IR.Auto.ServiceFirstRead
import FormalEVM.IR.Auto.ServiceTradeRefusal
import FormalEVM.IR.Auto.ServiceRouteSettlement

/-! Replay the end of a reserve call up to a failed price expression. The
    result of decoding the actual word selects both the failure and its gas
    cost. Nothing is assumed about the success continuation. -/
namespace FormalEVM.IR.Auto.ServiceFirstRead
open World World.Execution Market
open DSL.Exchange (Exact price)
open ServiceRouteSource (Reads)
open ServiceReserveHistory (subtree)
set_option maxRecDepth 16000

/-- Bind the actual method's checks to the calldata of this frame. -/
structure Limits where
  tests : List ServiceLimits.Bound
  input : EVM.Input

def Limits.accepts (g : Limits) (x n : Nat) := g.tests.all (·.holds g.input x n)

abbrev Fee := Nat → Nat → EVM.Bytes → Nat

def Limits.resume (g : Limits) (fee : Fee) (j : State) : ServiceRoutePrice.Continue :=
  fun b x n => if g.accepts x n then eval j b
    else Gate.rejected j b (fee x n b.cpu.memory + 5)

def refused (g : Limits) (n : Nat) : DSL.Result → Prop
  | .failure _ => True
  | .success x => g.accepts x n = false

def denied (g : Limits) (e : Exact) (balance n : Nat) (ex : Exit) : Prop :=
  match PeerCall.result ex with
  | none => True
  | some r => refused g n (price e r balance n)

def charge (fee : Fee) (e : Exact) (reject exit balance n : Nat) (ex : Exit) (m : EVM.Bytes) : Nat :=
  match PeerCall.result ex with
  | none => 32
  | some r => 38 +
    if e = .output ∧ r = 0 then 41
    else
      let result := price e r balance n
      let cost := ServicePriceInputs.withPrice (if e = .input then 31 else 47) reject exit e result
      match result with
      | .failure _ => cost + 5
      | .success x => cost + (fee x n m + 5)

def rejection (j : State) (fee : Fee) (e : Exact) (reject exit : Nat) (p : Process)
    (n : Nat) (ex : Exit) (fin : Process) :=
  Gate.rejected j fin (charge fee e reject exit (snapshot p).balance n ex fin.cpu.memory)

structure ReserveStop (g : Limits) (q : Process) (token : Address) (a : Outcome)
    (e : Exact) (balance n : Nat) : Prop where
  access : StaticRead.fee (Query.ready q) token ≤ (Query.ready q).env.gas
  depth : q.journal.depth + 1 ≤ 1024
  ran : run (Query.entry q token) (Query.child q token) = some a
  reason : denied g e balance n a.exit

variable {g : Limits} {q : Process} {token : Address} {a : Outcome} {e : Exact}
  {balance n reject : Nat}

theorem ReserveStop.reads (h : ReserveStop g q token a e balance n)
    (gate : Gate.Installed (q.journal.ledger.code q.env.owner) reject)
    (busy : Gate.locked q.journal q.env.owner) :
    Reads q.env.owner [ServiceReserveHistory.answer a.exit] [ServiceReserveHistory.event q.env.owner token a.exit] (subtree q token a) := by
  rw [← List.append_nil (subtree q token a)]
  exact Reads.cons h.ran (Query.blocked gate busy h.ran).1
    (ServiceReserveHistory.match_decoded_query q token a) .nil

/-- The decoder and the checked price block have a single rejection budget,
    including exhaustion before the jump back to the arithmetic. -/
theorem ReserveStop.query (h : ReserveStop g q token a e balance n)
    (cash : (snapshot q).balance = balance)
    (j : State) (head ret exit pc : Nat) (xs : List Nat) (fee : Fee) :
    Market.Exact.query j q token head ret xs (fun p =>
      let r := EVM.read 32 p.cpu.memory
      if e = .output ∧ r = 0 then Gate.rejected j p 41
      else ServiceRoutePrice.priced j (if e = .input then 31 else 47) reject exit pc
        (head::xs) e n (fun b x => g.resume fee j b x n) p r) =
      let fin := Query.finish q token head ret xs a
      Gate.rejected j fin (charge fee e reject exit balance n a.exit fin.cpu.memory) := by
  dsimp only
  cases word : PeerCall.result a.exit with
  | none =>
    have bad : ServiceReserveHistory.Failure q token a := ⟨h.access,h.depth,h.ran,word⟩
    rw [charge,word]
    exact bad.query j _ _ _ _
  | some r =>
    have reason := h.reason
    simp only [denied,word] at reason
    have depth : ¬(Query.ready q).journal.depth + 1 > 1024 := Nat.not_lt.mpr h.depth
    have kept := Query.preserved h.ran word head ret xs
    have bal : (snapshot (Query.back q token head ret xs a)).balance = balance := by
      rw [← cash,snapshot,snapshot,kept.ledger,kept.frame]
    simp only [Market.Exact.query,ite_eq_right (Nat.not_lt.mpr h.access),ite_eq_right depth,h.ran,
      Option.bind_some,word,Option.isSome_some,↓reduceIte,kept.mload,charge,
      ServiceRoutePrice.priced,bal]
    split
    · exact ServiceTradeRefusal.combine j _ _ _ _
    cases priced : price e r balance n with
    | failure => exact ServiceTradeRefusal.combine j _ _ _ _
    | success x =>
      simp only [priced,refused] at reason
      simp only [Limits.resume,reason,Bool.false_eq_true,↓reduceIte]
      refine Eq.trans (congrArg (Market.Exact.low j _ 38)
        (ServiceTradeRefusal.combine j (Query.back q token head ret xs a) pc (x::head::xs)
          (fee x n (Query.finish q token head ret xs a).cpu.memory + 5)
          (ServicePriceInputs.withPrice (if e = .input then 31 else 47) reject exit e (.success x)))) ?_
      exact ServiceTradeRefusal.combine j _ _ _ _

variable {l : Layout} {p : Process} {peer to : Address}

abbrev initial (g : Limits) (l : Layout) (p : Process) (token peer to : Address) (a : Outcome) :=
  ReserveStop g (reserve l p peer to) token a .input (snapshot p).balance (ServiceReplay.arg (snapshot p) 0)

theorem initial.replay (h : initial g l p token peer to a)
    (j : State) (fee : Fee) :
    ServiceRoutePrice.input j p l.query reject l.exit l.ends token peer to (g.resume fee j) =
      rejection j fee .input reject l.exit p (ServiceReplay.arg (snapshot p) 0)
        a.exit (Query.finish (reserve l p peer to) token peer.val (l.ends .input).reserve [to.val] a) := by
  let q := reserve l p peer to
  have fuel : 2 ≤ p.env.gas - 17 - Query.fee q :=
    Nat.le_trans (Nat.le_add_right 2 _) h.access
  have start : 17 ≤ p.env.gas := by omega
  have paid : Query.fee q ≤ q.env.gas := by change _ ≤ p.env.gas - 17; omega
  unfold ServiceRoutePrice.input
  refine (ite_eq_right (Nat.not_lt.mpr start)).trans <|
    (ite_eq_right (Nat.not_lt.mpr paid)).trans ?_
  simpa only [rejection,reserve,reduceCtorEq,false_and,↓reduceIte] using h.query (reject:=reject) rfl j peer.val
    (l.ends .input).reserve l.exit (l.ends .input).price [to.val]
    fee

end FormalEVM.IR.Auto.ServiceFirstRead
