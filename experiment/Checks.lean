import generated.Cases
import generated.ABI

/- Concrete evaluations use Lean's compiled evaluator. These lemmas do not occur
   in the dependency graph of any of the universal proofs. -/
namespace Replay
open Jaune ABI

def original (c : Case) (code : String) : Case :=
  { c with target := { c.target with code } }

def word (n : Nat) := n.toU256.toBytes
def key (a : Nat) := (word a ++ word 0).keccak.toNat
def hashSig (e : ABI.Entry) := Bytes.keccak e.signature.toUTF8.data.toList
def callData (e : ABI.Entry) (args : List Nat) :=
  (hashSig e).toBytes.take 4 ++ args.flatMap word

-- Exact fixture construction only. Runtime ABI admissibility is Dispatch.valid.
def exactFixture (c : Case) (e : ABI.Entry) (args : List Nat) : Bool :=
  e.indexed.length == args.length && some (callData e args) == bytes c.input &&
  (e.kind == "view") == c.isStatic && (e.kind == "payable" || c.value == 0)

def transferred (c : Case) (idx token src dst n : Nat) : Bool :=
  match c.events[idx]? with
  | none => false
  | some (addr, topics, data) =>
    addr == token && Token.Transfer.indexed == [true,true,false] &&
    topics == [(hashSig Token.Transfer).toNat,src,dst] && bytes data == some (word n)

def bal (s : Slots) (a : ERC20.Account) : Nat := (s.lookup (key a.owner)).getD 0

def asToken (c : Case) (typed : Bool) : Bool := Id.run do
  let some bs := bytes c.input | return false
  let src : ERC20.Account := ⟨c.sender⟩
  let dst : ERC20.Account := ⟨Bytes.toNat ((bs.drop 4).take 32)⟩
  let n := Bytes.toNat (bs.drop 36)
  unless exactFixture c Token.transfer [dst.owner,n] && dst.owner < 2^160 do return false
  let b := bal c.target.pre
  match ERC20.run typed b src dst n with
  | .ok t => return c.success && returnWord c 1 &&
      [src,dst].all (fun a => c.target.post.lookup (key a.owner) == some (t a)) &&
      transferred c 0 c.target.addr src.owner dst.owner n
  | .error err =>
    let expected := match err with
      | .empty => []
      | .insufficient a v m => callData Token.ERC20InsufficientBalance [a.owner,v,m]
    return !c.success && c.events.isEmpty && bytes c.output == some expected &&
      c.target.pre == c.target.post

def asUni (c : Case) (e : ABI.Entry) (sellEth exactIn : Bool) : Bool := Id.run do
  let some bs := bytes c.input | return false
  let [token] := c.peers | return false
  let some t := token.pre.lookup (key c.target.addr) | return false
  let eth := c.target.eth - c.value
  let (x,y) := if sellEth then (eth,t) else (t,eth)
  let n := if c.isStatic then Bytes.toNat (bs.drop 4) else c.value
  let q := if exactIn then Uni.exactIn n x y else Uni.exactOut n x y
  unless c.success && returnWord c q do return false
  if c.isStatic then return exactFixture c e [n]
  return exactFixture c e [1,2000000000] && transferred c 0 token.addr c.target.addr c.sender q &&
    token.post.lookup (key c.target.addr) == some (t-q)

open Curve.Sample in
def asCurve (c : Case) : Bool := Id.run do
  let b := c.target.pre
  let k := (word 1).keccak.toNat
  unless b.lookup 6 == some amp && b.lookup 7 == some amp && b.lookup 2 == some fee &&
      b.lookup k == some reserve && b.lookup (k+1) == some (reserve / Curve.scale) &&
      b.lookup (k+2) == some (reserve / Curve.scale) && c.success do return false
  if c.isStatic then return exactFixture c Pool.get_dy [0,1,dx] && returnWord c viewAmount
  let [dai,usdc] := c.peers | return false
  return exactFixture c Pool.exchange [0,1,dx,1] && bytes c.output == some [] &&
    transferred c 0 dai.addr c.sender c.target.addr dx &&
    transferred c 1 usdc.addr c.target.addr c.sender swapAmount &&
    c.target.post.lookup k == some x

def both (c : Case) (code : String) : Bool := passes c && passes (original c code)
def tokens := [typedNew,typedSelf,typedDenied].all (fun c => asToken c true && both c ozCode) &&
  [plainNew,plainSelf,plainDenied].all (fun c => asToken c false && passes c)
def exchange := asUni getTokenToEthInputPrice V1.getTokenToEthInputPrice false true &&
  asUni getTokenToEthOutputPrice V1.getTokenToEthOutputPrice false false &&
  asUni getEthToTokenInputPrice V1.getEthToTokenInputPrice true true &&
  asUni getEthToTokenOutputPrice V1.getEthToTokenOutputPrice true false &&
  asUni uniSwap V1.ethToTokenSwapInput true true &&
  [getTokenToEthInputPrice,getTokenToEthOutputPrice,getEthToTokenInputPrice,
   getEthToTokenOutputPrice,uniSwap].all (fun c => both c v1Code)

def stableSwap := [poolQuote,poolSwap].all (fun c => asCurve c && both c originalPool)

theorem token_calls : tokens = true := by native_decide
theorem exchange_calls : exchange = true := by native_decide
theorem curve_calls : stableSwap = true := by native_decide

-- A wrong return word, a missing event and a wrong post-state must be rejected.
theorem negative_controls :
    (result { poolQuote with output := typedNew.output } != "pass") &&
    (result { typedNew with events := [] } == "events") &&
    (result { poolSwap with target := { poolSwap.target with post := poolSwap.target.pre } }
        == "post-state") = true := by native_decide

#print axioms token_calls
#print axioms exchange_calls
#print axioms curve_calls
#print axioms negative_controls
end Replay
