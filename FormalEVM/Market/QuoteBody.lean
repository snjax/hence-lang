import FormalEVM.Market.Layout
import FormalEVM.Market.QuoteFinish
import FormalEVM.Market.Request

namespace FormalEVM.Market.Quote
open World World.Execution
open DSL.Exchange (Direction Exact ordered)
open Exchange.Answer (answer discharge)
set_option maxRecDepth 32000
set_option maxHeartbeats 650000
variable {p q : Process} {a : Outcome} {token : Address} {n : Nat} {d : Direction} {e : Exact}

variable {j : State}

/-- The rejected depth check has no child observation. The ABI request
    still has a concrete address, value and static flag. -/
def Answered (j : State) (p q : Process) (d : Direction) (e : Exact) (n : Nat)
    (agrees : Exit → Prop) (ex : Exit) (actual : Option Outcome) : Prop :=
  let out := answer d e (p.journal.ledger.balance p.env.owner) n ex
  agrees ex ∧ q.journal.ledger = p.journal.ledger ∧
    actual = Gate.finalResult j q (returnFee e out) q.journal (discharge out)

def Resolution (j : State) (p : Process) (token : Address) (d : Direction) (e : Exact) (n : Nat)
    (agrees : Exit → Prop) (actual : Option Outcome) : Prop :=
  let r := Query.ready p
  if p.env.gas < Query.fee p then actual = some ⟨j,.exception,0,p.observations⟩
  else if r.env.gas < StaticRead.fee r token then actual = some ⟨j,.exception,0,p.observations⟩
  else Request.Binds p (Request.read token p.env.owner) (Query.child p token) ∧
    if r.journal.depth+1 > 1024 then
      Answered j p (StaticRead.declined r token [n,landing d e,Layout.reply]) d e n agrees .refused actual
    else
      let sub := Query.entry p token
      let child := Query.child p token
      match run sub child with
      | none => actual = none
      | some a =>
          let q := Query.finish p token n (landing d e) [Layout.reply] a
          Answered j p q d e n agrees a.exit actual ∧
          q.observations = p.observations ++ (⟨.staticCall,child,a.exit,a.gasLeft⟩ :: a.observed) ∧
          Gate.Snapshot p.journal.ledger sub child a ∧
          Watched (Gate.Snapshot p.journal.ledger) sub (start sub child) a

attribute [local irreducible] Query.ready Query.entry Query.child Query.fee Query.finish
  EVM.read landing
variable {agrees : Exit → Prop}

private theorem refused (d : Direction) (e : Exact) (n : Nat) (p : Process)
    (ok : agrees .refused) :
    let q := StaticRead.declined (Query.ready p) token [n,landing d e,Layout.reply]
    Answered j p q d e n agrees .refused (Gate.rejected j q 32) := by
  refine ⟨ok,Query.readyLedger p,?_⟩
  rfl

private theorem returned (img : image p = code) (empty : p.cpu.memory = [])
    (eth : p.journal.ledger.balance p.env.owner < EVM.modulus)
    (word : n < EVM.modulus) (pos : 0 < n)
    (ran : run (Query.entry p token) (Query.child p token) = some a)
    (d : Direction) (e : Exact) (ok : agrees a.exit) :
    let q := Query.finish p token n (landing d e) [Layout.reply] a
    Answered j p q d e n agrees a.exit
      (Gate.settle j q (landing d e) [n,Layout.reply] (PeerCall.result a.exit).isSome 27 11) := by
  have sub : run (StaticRead.entry (Query.ready p) token)
      (StaticRead.child (Query.ready p) token (Balance.query p.env.owner)) = some a := by
    unfold Query.entry Query.child at ran
    exact ran
  refine ⟨ok,?_,finishCall img empty eth word pos ran d e j⟩
  unfold Query.finish
  exact (StaticRead.ledger sub [n,landing d e,Layout.reply]).trans (Query.readyLedger p)

theorem body (img : image p = code) (cpu : p.cpu = ⟨Layout.query,[n,landing d e,Layout.reply],[]⟩)
    (asset : (project p.journal p.env.owner).current 0 = token.val)
    (eth : p.journal.ledger.balance p.env.owner < EVM.modulus)
    (word : n < EVM.modulus) (pos : 0 < n) (ok : ∀ ex, agrees ex) (j : State) :
    Resolution j p token d e n agrees (eval j p) := by
  rw [Query.checked (x:=n) (xs:=[Layout.reply]) img (by rw [cpu]) (by rw [cpu]) asset
    (by decide) (valid d e) j]
  unfold Resolution Query.invoke
  dsimp only
  split
  · rfl
  split
  · unfold Query.ready
    rfl
  refine ⟨Request.balance _ _,?_⟩
  split
  · exact refused d e n p (ok _)
  cases ran : run (Query.entry p token) (Query.child p token) with
  | none => rfl
  | some a =>
    refine ⟨returned img (by rw [cpu]) eth word pos ran d e (ok _),?_,Query.snapshot ran⟩
    unfold Query.finish Query.child Query.ready
    rfl

end FormalEVM.Market.Quote
