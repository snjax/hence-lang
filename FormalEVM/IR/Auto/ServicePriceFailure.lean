import FormalEVM.IR.Auto.ServiceFirstRead
import FormalEVM.IR.Auto.ServiceTradeRefusal

/-! Replay the end of a reserve call up to a failed price expression. The
    result of decoding the actual word selects both the failure and its gas
    cost. Nothing is assumed about the success continuation. -/
namespace FormalEVM.IR.Auto.ServiceFirstRead
open World World.Execution Market
open DSL.Exchange (Exact price)
open ServiceRouteSource (Reads)
open ServiceReserveHistory (subtree)
set_option maxRecDepth 16000

def denied (e : Exact) (balance n : Nat) (ex : Exit) : Prop :=
  match PeerCall.result ex with
  | none => True
  | some r => price e r balance n = .failure .empty

def charge (e : Exact) (reject exit : Nat) (ex : Exit) : Nat :=
  match PeerCall.result ex with
  | none => 32
  | some r => 38 +
    if e = .output ∧ r = 0 then 41
    else ServicePriceInputs.withPrice (if e = .input then 31 else 47) reject exit e (.failure .empty) + 5

structure ReserveStop (q : Process) (token : Address) (a : Outcome)
    (e : Exact) (balance n : Nat) : Prop where
  access : StaticRead.fee (Query.ready q) token ≤ (Query.ready q).env.gas
  depth : q.journal.depth + 1 ≤ 1024
  ran : run (Query.entry q token) (Query.child q token) = some a
  reason : denied e balance n a.exit

variable {q : Process} {token : Address} {a : Outcome} {e : Exact}
  {balance n reject : Nat}

theorem ReserveStop.reads (h : ReserveStop q token a e balance n)
    (gate : Gate.Installed (q.journal.ledger.code q.env.owner) reject)
    (busy : Gate.locked q.journal q.env.owner) :
    Reads q.env.owner [ServiceReserveHistory.answer a.exit] [ServiceReserveHistory.event q.env.owner token a.exit] (subtree q token a) := by
  rw [← List.append_nil (subtree q token a)]
  exact Reads.cons h.ran (Query.blocked gate busy h.ran).1
    (ServiceReserveHistory.match_decoded_query q token a) .nil

/-- The decoder and the checked price block have a single rejection budget,
    including exhaustion before the jump back to the arithmetic. -/
theorem ReserveStop.query (h : ReserveStop q token a e balance n)
    (cash : (snapshot q).balance = balance)
    (j : State) (head ret exit pc : Nat) (xs : List Nat) (k : StaticWord.Continuation) :
    Market.Exact.query j q token head ret xs (fun p =>
      let r := EVM.read 32 p.cpu.memory
      if e = .output ∧ r = 0 then Gate.rejected j p 41
      else ServiceRoutePrice.priced j (if e = .input then 31 else 47) reject exit pc
        (head::xs) e n k p r) =
      Gate.rejected j (Query.finish q token head ret xs a) (charge e reject exit a.exit) := by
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
      ServiceRoutePrice.priced,bal,reason]
    split <;> exact ServiceTradeRefusal.combine j _ _ _ _

variable {l : Layout} {p : Process} {peer to : Address}

abbrev initial (l : Layout) (p : Process) (token peer to : Address) (a : Outcome) :=
  ReserveStop (reserve l p peer to) token a .input (snapshot p).balance (ServiceReplay.arg (snapshot p) 0)

theorem initial.replay (h : initial l p token peer to a)
    (j : State) (k : ServiceRoutePrice.Continue) :
    ServiceRoutePrice.input j p l.query reject l.exit l.ends token peer to k =
      Gate.rejected j (Query.finish (reserve l p peer to) token peer.val
        (l.ends .input).reserve [to.val] a) (charge .input reject l.exit a.exit) := by
  let q := reserve l p peer to
  have fuel : 2 ≤ p.env.gas - 17 - Query.fee q :=
    Nat.le_trans (Nat.le_add_right 2 _) h.access
  have start : 17 ≤ p.env.gas := by omega
  have fee : Query.fee q ≤ q.env.gas := by change _ ≤ p.env.gas - 17; omega
  unfold ServiceRoutePrice.input
  refine (ite_eq_right (Nat.not_lt.mpr start)).trans <|
    (ite_eq_right (Nat.not_lt.mpr fee)).trans ?_
  simpa only [reserve,reduceCtorEq,false_and,↓reduceIte] using h.query (reject:=reject) rfl j peer.val
    (l.ends .input).reserve l.exit (l.ends .input).price [to.val]
    (fun b x => k b x (ServiceReplay.arg (snapshot p) 0))

end FormalEVM.IR.Auto.ServiceFirstRead
