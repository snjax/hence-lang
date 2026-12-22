import Hence.Market.SaleProgress
import Hence.Market.LiquidityProgress
import Hence.Registry.Code

/-! Price changes of liquidity from the request and ledger. Confirm the
    predicted calls and effects with the existing metered block evaluator.
    The evaluator charges the parent symbolically and runs child bytecode.
    Neither a parent execution nor an expected receipt is an input. -/
namespace Hence.Market.Replay.Next
open World World.Execution IR.Auto IR.Auto.ServiceReplay Market.Direct
set_option maxRecDepth 35000
attribute [local irreducible] run project position

/-- A projected call retains the actual target, value (in the call kind),
    calldata and reply. A child REVERT may carry additional error data.
    Refusal, exception and a missing child are all distinct from REVERT. -/
structure Reply where
  kind : Kind
  target : Address
  data : Bytes
  exit : Exit
  deriving DecidableEq

def Reply.read (a : Observation) : Reply :=
  ⟨a.kind,a.frame.codeAt,a.frame.data,match a.exit with
    | .reverted _ => .reverted []
    | e => e⟩

structure Expectation (α : Type) where
  fill : Option α
  calls : List Reply

namespace Expectation
variable {α : Type} (p : Expectation α) (post : α → Outcome → Prop)

/-- A failed check means no conclusion. A checked absent fill promises
    empty REVERT and rollback, even after an entered child failed. -/
def accepts [∀ a o, Decidable (post a o)] (metered : Option (Option Outcome)) : Bool :=
  metered.join.any fun o =>
    decide (o.observed.map Reply.read = p.calls) &&
    match p.fill with
    | none => decide (o.exit = .reverted [])
    | some a => decide (post a o)

def holds (k : State) (i : Request) (o : Outcome) : Prop :=
  o.observed.map Reply.read = p.calls ∧
    match p.fill with
    | none => RolledBack k i o
    | some a => post a o

theorem confirmed [∀ a o, Decidable (post a o)] {k : State} {i : Request}
    {metered : Option (Option Outcome)} (keep : i.keep = true)
    (closed : ∃ o, metered = some (some o) ∧
      driveJournal k [i] = some ([i.record k o],i.settle k o) ∧ Exact.Terminal (i.credit k) o)
    (pass : p.accepts post metered = true) :
    ∃ o, driveJournal k [i] = some ([i.record k o],i.settle k o) ∧ p.holds post k i o := by
  obtain ⟨o,rfl,ran,terminal⟩ := closed
  simp only [accepts,Option.join,Option.bind_some,id_eq,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at pass
  refine ⟨o,ran,pass.1,?_⟩
  have test := pass.2
  cases fill : p.fill <;> rw [fill] at test
  · have failed : o.exit = .reverted [] := of_decide_eq_true test
    rcases terminal with ⟨bs,ok⟩ | ⟨back,_⟩
    · rw [ok] at failed
      contradiction
    exact rolledBack keep ⟨failed,back⟩
  · exact of_decide_eq_true test

end Expectation

/-- Confirm one lookup for this input. An immutable registry fixes the
    answer in code. A storage getter must use the actual token as its key
    and the entire stored word must agree with the proposed address. This
    says nothing about other keys, registration or deployment history. -/
def registryMatches (c : Registry.Config) (j : State) (target asset : Address) : Bool :=
  let code := j.ledger.code target
  c.Valid && !Calls.precompile target && (code == c.runtime ||
    (ReadWord.analyze code ⟨Exchange.Factory.query asset,0⟩).any fun b =>
      b.key == asset.val && j.ledger.state.current target b.key == (c.lookup asset.val).val)

namespace Shares
open DSL.Exchange.Full.Liquidity (proportion)
open Route.Costed (address)

structure Change where
  shares : Nat
  eth : Nat
  tokens : Nat
  deriving Repr, DecidableEq

def Change.result (a : Change) (add : Bool) :=
  if add then EVM.write 32 a.shares else EVM.write 32 a.eth ++ EVM.write 32 a.tokens

private def deposit (j : State) (f : Frame) (x : Address) (read : Reply)
    (tokens minted : Nat) : Expectation Change :=
  let ok := Sell.funded j f x tokens
  let pull := Transfer.Request.transferFrom f.sender f.owner tokens
  let answer := if ok then Exit.returned (EVM.write 32 1) else .reverted []
  ⟨if ok then some ⟨minted,f.value,tokens⟩ else none,[read,⟨.call 0,x,pull.bytes,answer⟩]⟩

/-- No metering or bytecode execution. For the first deposit, confirm the
    token-to-pool mapping, take the requested maximum and issue shares on
    the entire credited balance. Only later deposits apply the LP minimum. -/
def predict (c : Registry.Config) (j : State) (f : Frame) (add : Bool) : Expectation Change := Id.run do
  let s := projected j f
  let x := address (DSL.Exchange.token s)
  let total := DSL.LP.supply s
  let eth := j.ledger.balance f.owner
  let reserve := TokenPeers.reserve j f.owner x
  let read : Reply := ⟨.staticCall,x,Balance.query f.owner,.returned (EVM.write 32 reserve)⟩
  let arg := Hence.Token.arg (Pure.input f)
  if add then
    if !Liquidity.addReady (start j f) s then return ⟨none,[]⟩
    if total == 0 then
      let target := address (DSL.Exchange.factory s)
      let found := c.lookup x.val
      let lookup : Reply := ⟨.staticCall,target,Exchange.Factory.query x,.returned (EVM.write 32 found.val)⟩
      if found != f.owner then return ⟨none,[lookup]⟩
      return deposit j f x lookup (arg 36) eth
    let some (tokens,minted) := proportion reserve total f.value (eth-f.value) 1 | return ⟨none,[read]⟩
    if tokens > arg 36 || minted < arg 4 || total + minted >= EVM.modulus then return ⟨none,[read]⟩
    return deposit j f x read tokens minted
  if !Liquidity.removeReady (start j f) s then return ⟨none,[]⟩
  let units := arg 4
  let some (paid,tokens) := proportion eth reserve units total 0 | return ⟨none,[read]⟩
  if paid < arg 36 || tokens < arg 68 || units > DSL.LP.balance s f.sender.val then return ⟨none,[read]⟩
  let push := Transfer.Request.transfer f.sender tokens
  return ⟨some ⟨units,paid,tokens⟩,
    [read,⟨.call paid,f.sender,[],.returned []⟩,⟨.call 0,x,push.bytes,.returned (EVM.write 32 1)⟩]⟩

def units (k b : State) (f : Frame) (n : Nat) :=
  let s := projected k f
  let t := projected b f
  DSL.LP.supply t = DSL.LP.supply s + n ∧
    DSL.LP.balance t f.sender.val = DSL.LP.balance s f.sender.val + n

instance (k b : State) (f : Frame) (n : Nat) : Decidable (units k b f n) := by
  unfold units
  infer_instance

/-- Before-to-after deltas on committed state, with gas charged separately.
    Use additive equalities in both directions to rule out saturation. -/
def effect (k : State) (i : Request) (add : Bool) (a : Change) (o : Outcome) :=
  let b := i.settle k o
  let f := i.frame
  let x := address (DSL.Exchange.token (projected k f))
  let fee := i.used o o.pending * i.fee.getD 0
  o.exit = .returned (a.result add) ∧
    if add then
      units k b f a.shares ∧ Sell.pulled k b f x a.tokens ∧
      b.ledger.balance f.owner = k.ledger.balance f.owner + a.eth ∧
      b.ledger.balance f.sender + a.eth + fee = k.ledger.balance f.sender
    else
      units b k f a.shares ∧ Order.moved k b f.owner x f.sender a.tokens ∧
      Sell.allowance b f x = Sell.allowance k f x ∧
      b.ledger.balance f.owner + a.eth = k.ledger.balance f.owner ∧
      b.ledger.balance f.sender + fee = k.ledger.balance f.sender + a.eth

instance (k : State) (i : Request) (add : Bool) (a : Change) (o : Outcome) :
    Decidable (effect k i add a o) := by
  unfold effect
  infer_instance

def inputs (c : Registry.Config) (tokens : List Address) (j : State) (f : Frame) (add : Bool) :=
  let s := projected j f
  let x := address (DSL.Exchange.token s)
  let factory := address (DSL.Exchange.factory s)
  tokens.contains x && x != f.owner && f.sender != f.owner &&
    j.ledger.code x == Hence.Token.code && j.ledger.state.transient f.owner 0 == 0 &&
    if add then DSL.LP.supply s != 0 ||
      (factory != f.owner && registryMatches c j factory x)
    else j.ledger.code f.sender == []

end Shares

def changePlan (c : Registry.Config) (k : State) (i : Request) (add : Bool) :=
  Shares.predict c (i.credit k) i.frame add

def checkChange (c : Registry.Config) (who : List Nat) (tokens : List Address)
    (owner : Address) (k : State) (i : Request) : Bool :=
  i.keep && checkLiquidity who owner k i && (liquidityRow i.frame).any fun
    | .liquidity add =>
      Shares.inputs c tokens (i.credit k) i.frame add &&
        (changePlan c k i add).accepts (Shares.effect k i add) (liquidity who owner k i)
    | _ => false

def Changes (who : List Nat) (tokens : List Address) (owner : Address) (k : State) :=
  ∀ c i, checkChange c who tokens owner k i = true →
    ∃ add o, liquidityRow i.frame = some (.liquidity add) ∧
      driveJournal k [i] = some ([i.record k o],i.settle k o) ∧
      (changePlan c k i add).holds (Shares.effect k i add) k i o

theorem changes {who : List Nat} {tokens : List Address} {owner : Address} {k : State}
    (h : Positions who owner k) : Changes who tokens owner k := by
  intro c i pass
  simp only [checkChange,Bool.and_eq_true,Option.any_eq_true] at pass
  obtain ⟨⟨keep,ok⟩,op,sel,test⟩ := pass
  cases op with
  | liquidity add =>
    obtain ⟨o,ran,post⟩ := Expectation.confirmed _ _ keep (h i ok) (Bool.and_eq_true_iff.mp test).2
    exact ⟨add,o,sel,ran,post⟩
  | _ => contradiction

end Hence.Market.Replay.Next
