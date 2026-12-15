"""Recompile an Exchange extension and check deployment, ABI entry, local methods, quote execution, direct reserve calls, price limits and LP slices."""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_trust
import lake_build
import market_replay as replay
import verify
import verify_market as package

ENTRY = "FormalEVM.IR.Auto.ServiceEntry"
ABI = "FormalEVM.DSL.Service.Json"


def request(files, base, total):
    # Only bounded lists of bytes and two checked prices enter Expected.
    expected = f"""import {ENTRY}
import {ABI}
import {replay.MODULE}
import {replay.market_trades.MODULE}
import {replay.market_price_limits.MODULE}
import {replay.market_updates.MODULE}
import {replay.market_pay_eth.MODULE}
import {replay.market_payout.MODULE}
import {replay.market_routes.MODULE}
import {replay.market_find.MODULE}
import {replay.market_peer_quote.MODULE}
namespace FormalEVM.Request
set_option maxRecDepth 160000
set_option maxHeartbeats 80000000
{package.literals(files)}
def Required : Prop :=
  shares = DSL.LP.raw ∧ base = DSL.Exchange.raw ∧
  DSL.Source.Translation shares DSL.LP.program ∧
  DSL.Source.Translation base DSL.Exchange.program DSL.Exchange.imports ∧
  IR.Auto.ServiceReplay.Entry actions DSL.Exchange.Full.imports boot body {base} {total} ∧
  (∃ plan ts receiver hs rs routes query reply exitPC trades locks priceSites limits
      perform gas tokenPaid sendEth collect ethPaid hops find peerSites settlements factoryGas peerQuoteGas
      adds removes addPc issued removePc refund issueName burnName,
    Market.GetterReplay.Certificate actions body plan ts receiver hs rs ∧
    Market.UpdateReplay.Certificate actions body plan ts receiver hs rs ∧
    IR.Auto.ServiceQuotes.Execution actions DSL.Exchange.Full.imports body plan ts receiver
      hs rs routes query reply exitPC ∧
    IR.Auto.ServiceTrades.Execution actions DSL.Exchange.Full.imports body plan ts receiver
      hs trades query locks ∧
    IR.Auto.ServicePriceLimits.Certificate body query (IR.GatedBucket.rejectPC plan) exitPC locks priceSites limits ∧
    IR.Auto.ServicePayout.Certificate body query (IR.GatedBucket.rejectPC plan) exitPC locks priceSites
      limits perform gas tokenPaid ∧
    IR.Auto.ServicePayEth.Certificate body query (IR.GatedBucket.rejectPC plan) exitPC locks priceSites
      limits perform gas sendEth collect ethPaid ∧
    IR.Auto.ServiceRoutes.Certificate actions DSL.Exchange.Full.imports body plan ts receiver hs rs
      hops find peerSites query collect settlements ∧
    IR.Auto.ServiceFind.Certificate body (IR.GatedBucket.rejectPC plan) find factoryGas
      (peerSites .input).1 (peerSites .output).1 ∧
    IR.Auto.ServicePeerQuote.Certificate body query (IR.GatedBucket.rejectPC plan) (peerSites .output).2
      peerQuoteGas (settlements .output).reserve ∧
    Market.Liquidity.Replay.Certificate actions body adds removes addPc collect issued
      removePc refund (IR.GatedBucket.rejectPC plan) issueName burnName)

#eval show IO Unit from do
  match DSL.Service.parse actions DSL.Exchange.Full.imports with
  | .ok p => IO.println ("ABI " ++ p.abiJson.compress)
  | .error _ => throw (IO.userError "Invalid service")
end FormalEVM.Request
"""
    binding = """import Expected
import Certificate
namespace FormalEVM.Request
set_option maxRecDepth 160000
set_option maxHeartbeats 80000000
theorem delivered : Required :=
  ⟨rfl, rfl, DSL.LP.translated, DSL.Exchange.translated,
    IR.Auto.ServiceReplay.entry Candidate.creation Candidate.decoding,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, Candidate.views, Candidate.updates,
      Candidate.prices.execution, Candidate.direct.execution, Candidate.priceLimits,
      Candidate.payout, Candidate.payEth, Candidate.routed, Candidate.factoryLookup, Candidate.peerQuote,
      Candidate.settlement⟩⟩
end FormalEVM.Request
"""
    return expected, binding


def regenerate(files, *, export):
    source = files["ExchangeActions.fem"].decode("utf-8")
    plan, = replay.market.trade_plans([source])
    code, labels, _ = replay.market.link_runtime(plan)
    init = replay.market.lp.creation({"slots": [], "initial": []}, {}, code)
    if export:
        for name, image in zip(package.IMAGES, (init, code)):
            files[name] = ("0x" + image.hex() + "\n").encode("ascii")
    # Prevent changes in byte ranges outside the partial proof.
    if tuple(package.images(files)) != (init, code):
        raise ValueError("Market images differ from recompilation")
    return replay.certificate(source, plan, code, labels, init=init, standalone=False)


def certify(files, *, export=False):
    proof = regenerate(files, export=export)
    inputs = {"Certificate.lean": proof}
    if not export:
        inputs["abi.json"] = files["abi.json"].decode("utf-8")
    init, code = package.images(files)
    base, total = replay.pricing(init, code)
    expected, binding = request(files, base, total)
    binding, audit = auto_trust.instrument(binding, "native", ("Candidate",))
    with TemporaryDirectory(dir=verify.WORK) as tmp:
        abi = verify.replay(inputs, Path(tmp), expected, binding, trust_audit=audit)
    if export:
        files["abi.json"] = abi.encode("utf-8")
    return dict(scope="entry-local-quote-direct-payout-factory-routed-limits-and-lp-slices", trust=audit.report, intrinsic=base, deployment=total,
                proofSHA256=hashlib.sha256(proof.encode()).hexdigest(),
                sha256={key: hashlib.sha256(data).hexdigest() for key, data in files.items()})


def run(source, folder, *, export=False):
    files = package.read(source, package.SOURCES) if export else package.load(source, folder)
    if export and (folder.exists() or folder.is_symlink()):
        raise FileExistsError(folder)
    verify.WORK.mkdir(exist_ok=True)
    lake_build.build(ENTRY, ABI, replay.MODULE, *replay.REPLAY_MODULES,
                     stdout=subprocess.DEVNULL)
    report = certify(files, export=export)
    if export:
        folder.mkdir(parents=True)
        for name, data in files.items():
            (folder / name).write_bytes(data)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="directory with the three independent .fem sources")
    parser.add_argument("package", type=Path, help="six data files, no executable proof code")
    parser.add_argument("--export", action="store_true", help="produce a fresh checked package")
    args = parser.parse_args()
    report = run(args.source, args.package, export=args.export)
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
