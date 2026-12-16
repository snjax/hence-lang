"""Exercise two certified ERC-20 images in one Market history, including rollback.

The second token is reached only from an ETH recipient in a reverted sale.
The access list warms its account and the balance slot for the 2300 gas stipend.
"""
import json
import subprocess

from bundle import read_code
from example_market_token import SENDER, TOKEN, TREASURY, history
import lake_build
import market_history
import market_replay
import verify_market
from verify import ROOT
from generate import Image


def composition():
    batch = json.loads(history(certified_token=True))
    first, = batch["certifiedTokens"]
    pool = first["transfers"][0]["to"]
    token = next(a for a in batch["accounts"] if a["address"] == TOKEN)
    fields = market_replay.check(f"""import FormalEVM.Token.Reads
open FormalEVM
#eval [Token.balanceSlot {TREASURY}, Token.balanceSlot 700, Token.allowanceSlot {SENDER} {pool},
       EVM.methodID "balanceOf(address)",
       EVM.methodID "tokenToEthTransferInput(uint256,uint256,uint256,address)"]
""")
    initial, balance, allowance, read, transfer = json.loads(fields.stdout)

    # The recipient forwards the actual result of balanceOf(700) to its caller.
    payee = Image()
    payee.emit(f"{read} 0 STORE 700 32 STORE 32 0 36 28 401 GAS STATICCALL")
    payee.emit("ISZERO @fail JUMPI 32 0 RETURN fail: DEST 0 0 REVERT")
    batch["accounts"].extend([
        dict(address=600, nonce=1, code="0x" + payee.link().hex()),
        dict(address=401, nonce=1, code=token["code"], storage=[[initial, 10**24]]),
    ])
    batch["certifiedTokens"].append(dict(address=401, creator=TREASURY))
    token["storage"].append([allowance, 5])
    first["approvals"] = [dict(owner=SENDER, spender=pool, amount=5)]

    # Selling 6 pays the intermediary before transferFrom rejects. Selling 5
    # directly then spends the whole allowance. Neither sale changes token B.
    setup, _, _, _, _, buy, _, sale, quote = batch["requests"]
    data = transfer.to_bytes(4, "big") + b"".join(n.to_bytes(32, "big") for n in (6, 2, 30, 600))
    denied = dict(sale, data="0x" + data.hex(), timestamp=7, access=[[401, [balance]]])
    batch["requests"] = [setup, buy, denied, sale, quote]
    return json.dumps(batch).encode()


CHECK = r"""
def word (n : Nat) := Exit.returned (EVM.write 32 n)
def abi (name : String) (xs : List Nat) :=
  EVM.write 4 (EVM.methodID name) ++ xs.flatMap (EVM.write 32)

def linked (b : Market.Replay.Batch) (tokens : List TokenSeed.Seed) :=
  Market.Replay.replayTokens shares base actions runtime intrinsic total b replayFuel tokens

def inventory (j : State) (eth coins allowance : Nat) :=
  let a := replayBatch.owner
  let slots := j.ledger.state.current
  j.ledger.balance a == eth && j.ledger.balance 100 == 1020 - eth && j.ledger.balance 600 == 0 &&
    slots 400 (Token.balanceSlot a.val) == coins && slots 400 (Token.balanceSlot 100) == 60 - coins &&
    slots 400 (Token.allowanceSlot 100 a.val) == allowance && slots 401 (Token.balanceSlot 700) == 0

def test : IO Unit := do
  let b := replayBatch
  let a := b.owner
  let [x,y] := replayTokens | throw (.userError "expected two seeds")
  let j := b.starting runtime
  unless j.ledger.code 400 == Token.code && j.ledger.code 401 == Token.code &&
      linked b replayTokens do
    throw (.userError "two-token preflight failed")
  let some ([setup,buy,denied,sale,quote],last) := ServiceReplay.driveJournal j b.inputs
    | throw (.userError "missing receipts")
  unless setup.receipt.exit == .returned [] && buy.receipt.exit == word 11 &&
      inventory denied.entry 25 49 5 do
    throw (.userError "setup or purchase")
  let [_,send,read,pull] := denied.receipt.observed
    | throw (.userError "lost a nested call under rollback")
  unless send.frame.owner == 600 && send.frame.sender == a && send.kind == .call 2 &&
      send.frame.gas == 2300 && send.exit == word 0 &&
      read.frame.owner == 401 && read.frame.sender == 600 &&
      read.kind == .staticCall && read.frame.data == abi "balanceOf(address)" [700] &&
      read.exit == word 0 do
    throw (.userError "ETH recipient failed to read token B")
  let lack := abi "ERC20InsufficientAllowance(address,uint256,uint256)" [a.val,5,6]
  unless pull.frame.owner == 400 && pull.exit == .reverted lack &&
      denied.receipt.exit == .reverted [] && inventory sale.entry 25 49 5 do
    throw (.userError "failed collection did not roll back the ETH payment")
  let [_,_,paid] := sale.receipt.observed | throw (.userError "missing approved collection")
  unless sale.receipt.exit == word 2 && paid.frame.owner == 400 && paid.exit == word 1 &&
      paid.frame.data == abi "transferFrom(address,address,uint256)" [100,a.val,5] &&
      quote.receipt.exit == word 9 && inventory last 23 54 0 do
    throw (.userError "approved sale or final price")

  -- The nested read is the only source of B's slot in the computed footprint.
  let change := fun target slot =>
    let s := b.before.state
    let get := fun addr k => if addr = target ∧ k = slot then 1 else s.current addr k
    {b with before := {b.before with state := {s with original := get, current := get}}}
  let badA := change 400 (Token.balanceSlot 100)
  let badB := change 401 (Token.balanceSlot 700)
  unless linked badA [y] && !linked badA [y,x] &&
      linked badB [x] && !linked badB [x,y] && !linked badB [y,x] do
    throw (.userError "failed to check both tokens independently")
  let cold := {b with inputs := b.inputs.map fun r =>
    {r with opening := r.opening.map fun o => {timestamp := o.timestamp}}}
  unless linked cold [x] && !linked cold [x,y] do
    throw (.userError "cold recipient certified an unreachable token")
#eval test
end FormalEVM.Request
"""


def main():
    lake_build.build("FormalEVM.Market.TokenHistory", stdout=subprocess.DEVNULL)
    raw = composition()
    init = read_code(ROOT / "backend", "market.creation.hex", 49152)
    runtime = read_code(ROOT / "backend", "market.runtime.hex", 24576)
    intrinsic, total = market_replay.pricing(init, runtime)
    sources = verify_market.read(ROOT / "examples/historical", verify_market.SOURCES)
    market_replay.check(f"""import FormalEVM.Market.TokenHistory
namespace FormalEVM.Request
open World World.Execution IR.Auto
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
{verify_market.source_literals(sources)}
{market_history.render(raw)}
def intrinsic : Nat := {intrinsic}
def total : Nat := {total}
def runtime : EVM.Bytes := {list(runtime)}
{CHECK}""")
    print("Exchange, two ERC-20s, nested read, rollback, approval and slot checks OK")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as exc:
        print(exc.stdout, exc.stderr)
        raise
