"""Run the example from CREATE through its final read in the Lean EVM."""
import subprocess

from bundle import read_code
from example_market_token import history
import lake_build
import market_history
import market_replay
import verify_market
from verify import ROOT


CHECK = r"""
def word (n : Nat) := Exit.returned (EVM.write 32 n)
def abi (name : String) (xs : List Nat) :=
  EVM.write 4 (EVM.methodID name) ++ xs.flatMap (EVM.write 32)

def inventory (j : State) (eth coins : Nat) :=
  let a := replayBatch.owner
  j.ledger.balance a == eth && j.ledger.balance 100 == 1020 - eth &&
  j.ledger.state.current 400 (Token.balanceSlot a.val) == coins &&
  j.ledger.state.current 400 (Token.balanceSlot 100) == 60 - coins &&
  j.ledger.state.current 400 (Token.balanceSlot 500) == 10^24 - 60

def linked (b : Market.Replay.Batch) (fuel : Nat) (tokens : List TokenSeed.Seed) :=
  Market.Replay.replayTokens shares base actions runtime intrinsic total b fuel tokens

def mutations : IO Unit := do
  let b := replayBatch
  let [t] := replayTokens | throw (.userError "missing seed")
  let some (qs, _) := ServiceReplay.collect b.owner replayFuel (Market.Replay.admitsFrame b.frames)
    (b.starting runtime) b.inputs | throw (.userError "unable to collect journal")
  let ok := Market.Replay.acceptsToken b.owner
  let j := b.starting runtime
  let change := fun target slot value =>
    {j with ledger := {j.ledger with state := {j.ledger.state with current := fun a k =>
      if a = target && k = slot then value else j.ledger.state.current a k}}}
  let badCode := {j with ledger := {j.ledger with code := (fun a =>
      if a = t.address then [0] else j.ledger.code a)}}
  unless linked b replayFuel [t] && ok j qs t do
    throw (.userError "valid token seed rejected")
  let unapproved := Token.allowanceSlot 100 b.owner.val
  let unrelated := Token.balanceSlot 999
  unless ok (change t.address unrelated 5) qs t do
    throw (.userError "scope includes an unobserved key")
  if ok badCode qs t || ok j [] t || ok j qs {t with creator := 0} ||
      ok j qs {t with transfers := [(b.owner,61)]} ||
      ok (change t.address (Token.balanceSlot b.owner.val) 61) qs t ||
      ok (change t.address unapproved 5) qs t || linked b 0 [t] || linked b replayFuel [] ||
      linked b replayFuel [t,{t with address := 401}] then
    throw (.userError "accepted inconsistent token history")

def test : IO Unit := do
  let b := replayBatch
  let a := b.owner
  let some j := Proof.Account.launch init b.before b.sender a b.gas b.access
    | throw (.userError "Exchange creation failed")
  unless j.ledger.code a == runtime && j.ledger.code 400 == Token.code && inventory j 20 60 do
    throw (.userError "wrong initial code or balances")
  unless Market.Replay.keysOk b.frames && ServiceReplay.preflight a replayFuel
      (Market.Replay.admitsFrame b.frames) (fun _ _ => false) j b.inputs do
    throw (.userError "history failed preflight")
  let some ([setup, getter, quote, dropBuy, reread, buy, limit, noApproval, final], last) :=
      ServiceReplay.driveJournal j b.inputs | throw (.userError "missing receipt")
  let request := fun (q : ServiceReplay.RecordedCall) =>
    (q.frame.data, q.frame.value, q.frame.readOnly, q.keep)
  let query := (abi "getEthToTokenInputPrice(uint256)" [5], 0, true, true)
  let swap := abi "ethToTokenSwapInput(uint256,uint256)" [11,30]
  unless [setup, getter, quote, dropBuy, reread, buy, limit, noApproval, final].map request ==
      [(abi "setup(address)" [400], 0, false, true), (abi "tokenAddress()" [], 0, true, true),
       query, (swap, 5, false, false), query, (swap, 5, false, true), (swap, 5, false, true),
       (abi "tokenToEthSwapInput(uint256,uint256,uint256)" [5,2,30], 0, false, true), query] do
    throw (.userError "incorrect input calls")
  unless setup.receipt.exit == .returned [] && getter.receipt.exit == word 400 &&
      setup.receipt.observed.isEmpty && getter.receipt.observed.isEmpty do
    throw (.userError "setup or tokenAddress")
  let child := fun (o : Observation) k to data exit =>
    o.kind == k && o.frame.owner == to && o.frame.codeAt == to &&
    o.frame.sender == a && o.frame.data == data && o.exit == exit
  let reserve := fun o n => child o .staticCall 400 (abi "balanceOf(address)" [a.val]) (word n)
  for (q, before, value) in [(quote,60,11), (reread,60,11), (final,49,8)] do
    let [read] := q.receipt.observed | throw (.userError "quote child count")
    unless reserve read before && q.receipt.exit == word value do
      throw (.userError "wrong reserve or quote")
  let logs : List EVM.Storage.Log := [
    ⟨400, [EVM.keccak "Transfer(address,address,uint256)".toUTF8.data.toList, a.val, 100],
      EVM.write 32 11⟩,
    ⟨a.val, [EVM.keccak "TokenPurchase(address,uint256,uint256)".toUTF8.data.toList, 100, 5, 11], []⟩]
  for q in [dropBuy, buy] do
    let [read, pay] := q.receipt.observed | throw (.userError "purchase child count")
    unless reserve read 60 && child pay (.call 0) 400 (abi "transfer(address,uint256)" [100,11]) (word 1) &&
        q.receipt.exit == word 11 && inventory q.receipt.pending 25 49 &&
        q.receipt.pending.ledger.state.logs == logs do
      throw (.userError "wrong purchase or events")
  unless inventory reread.entry 20 60 do
    throw (.userError "discard did not restore both reserves")
  let [denied] := limit.receipt.observed | throw (.userError "payment after limit failure")
  unless reserve denied 49 && limit.receipt.exit == .reverted [] && inventory noApproval.entry 25 49 do
    throw (.userError "minimum output or rollback")
  let [read, send, pull] := noApproval.receipt.observed | throw (.userError "sale child count")
  let lack := abi "ERC20InsufficientAllowance(address,uint256,uint256)" [a.val,0,5]
  unless reserve read 49 && child send (.call 2) 100 [] (.returned []) &&
      child pull (.call 0) 400 (abi "transferFrom(address,address,uint256)" [100,a.val,5])
        (.reverted lack) && noApproval.receipt.exit == .reverted [] &&
      inventory final.entry 25 49 && inventory last 25 49 do
    throw (.userError "failed collection did not roll back the ETH payment")
#eval test
#eval mutations
end FormalEVM.Request
"""


def main():
    lake_build.build("FormalEVM.Market.TokenHistory", stdout=subprocess.DEVNULL)
    init = read_code(ROOT / "backend", "market.creation.hex", 49152)
    runtime = read_code(ROOT / "backend", "market.runtime.hex", 24576)
    intrinsic, total = market_replay.pricing(init, runtime)
    sources = verify_market.read(ROOT / "examples/historical", verify_market.SOURCES)
    for raw in (history(certified_token=True), history(materialize=True)):
        market_replay.check(f"""import FormalEVM.Market.TokenHistory
namespace FormalEVM.Request
open World World.Execution IR.Auto
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
{verify_market.source_literals(sources)}
{market_history.render(raw)}
def intrinsic : Nat := {intrinsic}
def total : Nat := {total}
def init : EVM.Bytes := {list(init)}
def runtime : EVM.Bytes := {list(runtime)}
{CHECK}""")
    print("Exchange and ERC-20: 9 requests, 11 → 8, discard and both reverts OK")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as exc:
        print(exc.stdout, exc.stderr)
        raise
