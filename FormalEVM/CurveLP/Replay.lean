import FormalEVM.CurveLP.Layout
import FormalEVM.IR.Auto.Batch.LeafReplay

/-! Bounded source and storage layout of the specialized LP image. -/
namespace FormalEVM.CurveLP.Replay
open IR.Auto.Batch

private def slot : DSL.Key → Option Nat
  | .scalar "issuer" => some 0
  | .scalar "shares" => some 1
  | .scalar "tokenName$0" => some nameKey
  | .scalar "tokenName$1" => some extraKey
  | .scalar "tokenSymbol$0" => some symbolKey
  | .field "units" a => some (LP.units a)
  | .relation "limit" a b => some (LP.limit a b)
  | _ => none

/-- Sample both zero and nonzero balances and allowances before their first
use. Include failed requests; selector collisions are rejected by the model. -/
private def watched (q : PairScope.Request) : List DSL.Key :=
  let args := (decode ((q.data.length - 4) / 32) (q.data.drop 4)).filter (· < 2^160)
  let balances := (q.sender.val :: args).map (DSL.Key.field "units")
  let pair := DSL.Key.relation "limit"
  let sel := EVM.read 4 q.data
  balances ++ match args with
  | a :: rest =>
    if sel == EVM.methodID "approve(address,uint256)" then [pair q.sender.val a]
    else if sel == EVM.methodID "transferFrom(address,address,uint256)" then [pair a q.sender.val]
    else if sel == EVM.methodID "allowance(address,address)" then (rest.take 1).map (pair a)
    else []
  | _ => []

def model (image : Nat) (txs : List ProjectReplay.Transaction) (name symbol : World.Bytes)
    (digits qty : Nat) : LeafReplay.Model :=
  {image, program := .bounded DSL.CurveLP.program, slot,
   arguments := [.text name,.text symbol,.scalar digits,.scalar qty],
   packed := [(metaKey,[.scalar "precision",.scalar "tokenName",.scalar "tokenSymbol"],
      fun s => packed (s (.scalar "precision")) (s (.scalar "tokenName")) (s (.scalar "tokenSymbol")))],
   observed := ((ProjectReplay.requests txs image).flatMap watched).eraseDups}

/-- The external writer is checked only during actual frame replay. Keep
the local selector whitelist for arbitrary mixed histories unchanged. -/
def withQueries (m : LeafReplay.Model) : LeafReplay.Model :=
  {m with staticQueries := true, lazyTail := [DSL.CurveLP.title]}

end FormalEVM.CurveLP.Replay
