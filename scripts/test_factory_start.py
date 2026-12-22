"""Check token origins before the two registrations of the live Anvil factory."""
import os
from pathlib import Path
from tempfile import TemporaryDirectory

import lake_build
import test_market_factory_history as history

MODULE = "Hence.IR.Auto.FactoryStart"

CHECKS = r"""
private def deployImages : ValueReplay.Images := [(tokenBoot,image0),(factoryBoot,image1)]

-- Pass the actual settled deployment ledger into both CREATE requests.
private def publish (j : State) : Bool :=
  let n : AtomicFactory.Network :=
    ⟨DSL.AtomicFactory.market,factorySite,image1,Market.code,0,Exchange.factorySlot⟩
  let advance := AtomicFactory.advance n Market.init (tokenSites.map (·.val))
  match registrations.foldlM advance {state := j} with
  | none => false
  | some s => s.pools.reverse == (tokenSites.map (·.val)).zip pools && s.pools.length == 2

private def verify := FactoryStart.check deployImages initial launches creator tokenSites factorySite image1

example : ∃ j, FactoryStart.replay deployImages initial launches = some j ∧
    (∀ t ∈ tokenSites, TokenPeers.Origin t creator j ∧ j.ledger.code t ≠ []) ∧
    j.ledger.code factorySite = image1 ∧ factorySite ∉ tokenSites ∧
    Funds.total j.ledger.balance < EVM.modulus ∧ publish j = true := by
  have ok : verify publish = true := by native_decide
  obtain ⟨j,_,ready,h⟩ := FactoryStart.certify ok
  exact ⟨j,ready.replayed,fun x hx => ⟨ready.origins x hx,ready.live x hx⟩,
    ready.image,ready.apart,ready.small,h⟩

private def controls : Except String Unit := do
  if (ValueReplay.openLedger [(creator,EVM.modulus-1)]).isNone ||
      (ValueReplay.openLedger [(creator,EVM.modulus-1),(factorySite,1)]).isSome then
    throw "initial supply bound"
  let [a,b,f] := launches | throw "expected two tokens and a factory"
  let accepts := fun imgs funds txs sites code =>
    FactoryStart.check imgs funds txs creator sites factorySite code (fun _ => true)
  let same := fun txs => accepts deployImages initial txs tokenSites image1
  for (label,bad) in [
      ("continuation",verify (fun _ => false)),
      ("gas",same [{a with used := a.used - 1},b,f]),
      ("token event",same [a,{b with logs := []},f]),
      ("factory balances",same [a,b,{f with balances := []}]),
      ("factory return",same [a,b,{f with result := .returned image0}]),
      ("ordinary transaction",same [a,b,{f with deploy := none}]),
      ("creator",same [{a with sender := b.target},b,f]),
      ("nonce order",accepts deployImages initial [b,a,f] tokenSites.reverse image1),
      ("missing deployment",same [a,b]),
      ("duplicate balances",accepts deployImages (initial ++ initial) launches tokenSites image1),
      ("role order",accepts deployImages initial launches tokenSites.reverse image1),
      ("factory runtime",accepts deployImages initial launches tokenSites image0),
      ("token boot",accepts [([],image0),(factoryBoot,image1)] initial launches tokenSites image1)] do
    if bad then throw s!"accepted altered {label}"

  -- A synthetic variant charges one wei per gas for the first deployment.
  -- All later receipts must carry its settlement, even though their price is zero.
  let adjust := fun (t : ValueReplay.Transaction) =>
    {t with balances := t.balances.map fun (x,v) => (x,if x == creator then v - a.used else v)}
  let paid := {a with price := 1}
  if same [paid,b,f] || !same ([paid,b,f].map adjust) then throw "gas settlement"

#eval show IO Unit from do
  match controls with
  | .error msg => throw (IO.userError msg)
  | .ok _ => IO.println "FactoryStart: two token origins, a live factory, two registrations, paid control"
end Hence.Request
"""


def main():
    tools = history.toolchain
    tools.verify(tools.BIN / "anvil", tools.TOOLS["anvil"][1])
    os.environ["PATH"] = str(tools.BIN) + os.pathsep + os.environ["PATH"]
    with history.chain.anvil() as node:
        data = history.inputs(node)
    lake_build.build(MODULE, *history.MODULES)
    with TemporaryDirectory() as folder:
        path = Path(folder) / "FactoryStartTest.lean"
        path.write_text(f"import {MODULE}\n" + data + CHECKS)
        lake_build.run(history.ROOT, "env", "lean", "--trust=0", path, check=True)


if __name__ == "__main__":
    main()
