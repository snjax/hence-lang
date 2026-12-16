import FormalEVM.IR.Auto.Batch.PairInterleave
import FormalEVM.DSL.Fixed.Contract

/-! Run with lake env lean --trust=0 scripts/TestPairInterleave.lean. -/
namespace TestPairInterleave
open FormalEVM DSL.Fixed IR.Auto IR.Auto.Batch World.Execution

set_option linter.unusedVariables false in
open DSL.Fixed.Concise in
contract Credits (s, msg) {
  state total : Nat
  state units : Nat[address]
  state permits : Nat[address, address]
  view allowance(owner : address, spender : address) : uint256 => s.permits owner spender
  external transferFrom(owner : address, dst : address, amount : uint256) : bool =>
    update s { units[owner] -= amount, units[dst] += amount, permits[owner, msg.sender] -= amount unless max }
  external approve(other : address, amount : uint256) : bool =>
    update s { permits[msg.sender, other] = amount }
}

private def request (token sender : World.Address) (m : Token.Method) (args : List Nat) : Invocation :=
  {frame := ⟨token,token,sender,0,EVM.write 4 (Token.header m).selector ++
    args.flatMap (EVM.write 32),100000,false⟩}

-- The pool (100) and tokens (200,300) share selectors. A direct
-- approval, followed by a collection by the pool, uses the same key.
private def calls := [request 100 51 .approve [42,10],request 200 71 .approve [100,18],
  request 300 72 .approve [100,15],request 200 73 .transferFrom [59,74,4],
  request 100 52 .transferFrom [73,99,22],request 200 87 .allowance [59,99],
  request 200 87 .approve [2^160,17]]

private def ledger : State :=
  {ledger := {state := {},code := fun _ => []},warm := fun _ => true,warmSlot := fun _ _ => true}

private def collection : Timed.Calls.Visit :=
  ⟨⟨200,TokenPeer.interface .transferFrom,[71,100,12]⟩,ledger,
    (request 200 100 .transferFrom [71,100,12]).frame,⟨ledger,.returned [],0,[]⟩⟩

private def keys (token : World.Address) :=
  PairHistory.visitedKeys Credits.methods [0] [1,2] [[],[],[],[],[collection],[],[]]
    (Asset.directKeys Credits.methods [0] [1,2] calls) token

#guard keys 200 == [(71,100),(59,73),(59,99),(71,100)]
#guard keys 300 == [(72,100)]
#guard keys 400 == []
#guard !(keys 200).contains (51,42)
#guard !(keys 200).contains (73,52)
#guard !(keys 200).contains (87,2^160)

-- The repeated method names cannot substitute one provider's physical
-- base slot for another. The generated fold works for an arbitrary arity.
example {caller images j receipts chunks} {a b c : Asset.Source}
    (x : Asset.Archive caller images a.code a.base j receipts chunks)
    (y : Asset.Archive caller images b.code b.base j receipts chunks)
    (z : Asset.Archive caller images c.code c.base j receipts chunks) :
    Asset.Books [a,b,c] caller images j receipts chunks :=
  Asset.Books.cons x (Asset.Books.cons y (Asset.Books.cons z Asset.Books.nil))

#guard_msgs (drop info) in
#check_failure (fun {caller images j receipts chunks} {a : Asset.Source}
    (x : Asset.Archive caller images a.code a.base j receipts chunks) =>
  (show Asset.Books [{a with base := a.base + 1}] caller images j receipts chunks from
    Asset.Books.cons x Asset.Books.nil))

end TestPairInterleave
