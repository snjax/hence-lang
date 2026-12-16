import FormalEVM.IR.Auto.ServiceRouteReserve
import FormalEVM.IR.Auto.ServiceReserveFailure

/-! Compiler-parametric replay for a failed word read at the head of the
    pricing phase. A depth refusal is an attempted DSL action only. A child
    that ran contributes its entire call tree, including nested observations. -/
namespace FormalEVM.IR.Auto.ServiceFirstRead
open World World.Execution Market
open DSL.Exchange (Exact)
open ServiceReserveHistory (answer match_decoded_query)
open ServiceRouteSource (Reads matchRead)
open ServiceRoutes (Settlements)
set_option maxRecDepth 16000
set_option maxHeartbeats 450000

structure Layout where
  query : Nat
  exit : Nat
  gas : Nat
  ends : Settlements

structure Site where
  q : Process
  target : Address
  args : Bytes
  stack : List Nat

def reserve (l : Layout) (p : Process) (peer to : Address) :=
  next p 17 ⟨l.query,[peer.val,(l.ends .input).reserve,to.val],p.cpu.memory⟩ p.journal

def site (l : Layout) (p : Process) (token peer to : Address) : Exact → Site
  | .input =>
    let b := reserve l p peer to
    ⟨Query.ready b,token,Balance.query p.env.owner,b.cpu.stack⟩
  | .output => ⟨ServicePeerQuote.ready p l.gas peer to,peer,
      Peer.quoteData (Pure.input p.env),[peer.val,to.val]⟩

def request (p : Process) (token peer : Address) : Exact → DSL.Service.Invocation
  | .input => Request.read token p.env.owner
  | .output => Peer.quoteRequest p peer

def Site.afford (s : Site) := StaticRead.fee s.q s.target ≤ s.q.env.gas

inductive Failed (s : Site) : Exit → Process → Bool → Prop where
  | depth (deep : s.q.journal.depth+1 > 1024) :
      Failed s .refused (StaticRead.declined s.q s.target s.stack) false
  | child (limit : ¬s.q.journal.depth+1 > 1024) {a : Outcome}
      (ran : run (StaticRead.entry s.q s.target) (StaticRead.child s.q s.target s.args) = some a)
      (bad : PeerCall.result a.exit = none) :
      Failed s a.exit (StaticRead.finish s.q s.target s.args s.stack a) true

variable {l : Layout} {p fin : Process} {token peer to : Address}
  {e : Exact} {ex : Exit} {launched : Bool} {reject : Nat}

theorem Failed.replay (paid : (site l p token peer to e).afford)
    (h : Failed (site l p token peer to e) ex fin launched)
    (j : State) (k : ServiceRoutePrice.Continue) :
    ServiceRoutePrice.replay j p l.query reject l.exit l.gas l.ends token peer to e k =
      Gate.rejected j fin 32 := by
  have positive : 2 ≤ (site l p token peer to e).q.env.gas :=
    Nat.le_trans (Nat.le_add_right 2 _) paid
  cases e
  · let b := reserve l p peer to
    change 2 ≤ p.env.gas - 17 - Query.fee b at positive
    have init : 17 ≤ p.env.gas := by omega
    have cost : Query.fee b ≤ b.env.gas := by change _ ≤ p.env.gas - 17; omega
    change StaticRead.fee (Query.ready b) token ≤ (Query.ready b).env.gas at paid
    simp only [ServiceRoutePrice.replay,ServiceRoutePrice.input,ServiceRoutePrice.reserve,
      Market.Exact.low,ite_eq_right (Nat.not_lt.mpr init),Market.Exact.query]
    cases h with
    | depth deep =>
      change (Query.ready b).journal.depth+1 > 1024 at deep
      exact (ite_eq_right (Nat.not_lt.mpr cost)).trans <|
        (ite_eq_right (Nat.not_lt.mpr paid)).trans (ite_eq_left deep)
    | child limit ran bad =>
      change ¬(Query.ready b).journal.depth+1 > 1024 at limit
      change run (Query.entry b token) (Query.child b token) = _ at ran
      refine (ite_eq_right (Nat.not_lt.mpr cost)).trans <|
        (ite_eq_right (Nat.not_lt.mpr paid)).trans <| (ite_eq_right limit).trans ?_
      dsimp only [b,reserve] at ran
      rw [ran]
      simp only [Option.bind,bad,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
      rfl
  · let q := ServicePeerQuote.ready p l.gas peer to
    change 2 ≤ p.env.gas - Peer.Quote.cost p.cpu.memory at positive
    have cost : Peer.Quote.cost p.cpu.memory ≤ p.env.gas := by omega
    change StaticRead.fee q peer ≤ q.env.gas at paid
    dsimp only [q] at paid
    simp only [ServiceRoutePrice.replay,ServiceRoutePrice.output,Market.Exact.low,StaticWord.invoke,
      ite_eq_right (Nat.not_lt.mpr cost),ite_eq_right (Nat.not_lt.mpr paid)]
    cases h with
    | depth deep =>
      change q.journal.depth+1 > 1024 at deep
      exact (ite_eq_left deep).trans rfl
    | child limit ran bad =>
      change ¬q.journal.depth+1 > 1024 at limit
      change run (StaticRead.entry q peer) (StaticRead.child q peer (Peer.quoteData (Pure.input p.env))) = _ at ran
      rw [ite_eq_right limit,ran]
      simp only [Option.bind,StaticWord.settle,bad]
      rfl

private theorem matched (a : Outcome) :
    let s := site l p token peer to e
    matchRead p.env.owner (request p token peer e) (answer a.exit)
      ⟨.staticCall,StaticRead.child s.q s.target s.args,a.exit,a.gasLeft⟩ = true := by
  cases e
  · exact match_decoded_query (reserve l p peer to) token a
  · unfold matchRead
    dsimp only [site,request,Peer.quoteRequest]
    apply decide_eq_true
    exact ⟨rfl,rfl,congrArg (Option.map (fun i : EVM.Input => (i.data,i.value)))
      (Peer.quoteMessage p peer),rfl,rfl,rfl,rfl,rfl⟩

theorem Failed.reads (h : Failed (site l p token peer to e) ex fin launched)
    (gate : Gate.Installed (p.journal.ledger.code p.env.owner) reject)
    (busy : Gate.locked p.journal p.env.owner) :
    PeerCall.result ex = none ∧
      if launched then ∃ logs, fin.observations = p.observations ++ logs ∧
        Reads p.env.owner [answer ex] [.call (request p token peer e) (answer ex)] logs
      else fin.observations = p.observations := by
  let s := site l p token peer to e
  have led : s.q.journal.ledger = p.journal.ledger := by
    cases e
    · exact Query.readyLedger _
    · rfl
  have own : s.q.env.owner = p.env.owner := by cases e <;> rfl
  have seen : s.q.observations = p.observations := by cases e <;> rfl
  cases h with
  | depth deep => exact ⟨rfl,seen⟩
  | @child limit a ran bad =>
    have cov := (StaticWord.blocked (q:=s.q) (reject:=reject) (by rw [led,own]; exact gate)
      (by rw [Gate.locked,led,own]; exact busy) ran).1
    rw [own] at cov
    refine ⟨bad,_,?_,Reads.cons ran cov (matched a) .nil⟩
    rw [List.append_nil,←seen]
    rfl

end FormalEVM.IR.Auto.ServiceFirstRead

namespace FormalEVM.IR.Auto.ServiceSourceSteps
open DSL.Service DSL.Exchange.Full.Liquidity
open ServiceReserveHistory (answer answer_cases)

/-- Any failed word-valued view stops the current service before the
    continuation. No reply for later actions can be consumed. -/
theorem readFailed {c : DSL.Context} {vs : List Nat} {rs : List Answer} {tr : Trace}
    {xs : List Action} {ys : List DSL.Expr} {ts : List DSL.Ty}
    {f : DSL.Expr} {sig : DSL.Signature} {args : List DSL.Expr}
    {a : Nat} {ns : List Nat} {ex : FormalEVM.World.Exit}
    (addr : f.output .address {c with responses := vs} = some a)
    (ready : DSL.wireArgs {c with responses := vs} sig.inputs args = some ns)
    (bad : FormalEVM.World.Execution.PeerCall.result ex = none) :
    run c (live (answer ex :: rs) tr vs) (Term.request f sig args :: xs) ts ys =
      done rs (tr ++ [.call (.abi a 0 sig ns .abi .closed) (answer ex)]) [] := by
  let init := live (answer ex :: rs) tr vs
  let req := Invocation.abi a 0 sig ns .abi .closed
  have step : Execution.step c init (Term.request f sig args) = init.invoke c.static req := by
    change (do
      let some to := f.output .address {c with responses := vs} | return init.fail
      let some input := DSL.wireArgs {c with responses := vs} sig.inputs args | return init.fail
      init.invoke c.static (.abi to 0 sig input .abi .closed)) = _
    rw [addr,ready]
  have stopped : init.invoke c.static req =
      some (live rs (tr ++ [.call req (answer ex)]) vs).fail := by
    unfold init
    rcases answer_cases bad with h | h <;> rw [h] <;>
      simp [Execution.invoke,Invocation.amount,req,live]
  rw [run_cons,step,stopped]
  exact run_stopped c _ _ _ _ _ _ _ _

end FormalEVM.IR.Auto.ServiceSourceSteps
