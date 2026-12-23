"""Replay the full Exchange certificate against external .hence sources and two literal images."""
import argparse
import hashlib
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import lake_build
import verify
import auto_trust

ROOT = verify.ROOT
SOURCES = ("LiquidityToken.hence", "Exchange.hence", "ExchangeActions.hence")
IMAGES = ("creation.hex", "runtime.hex")
FILES = {*SOURCES, *IMAGES, "abi.json"}
NETWORKS = "Hence.Market.NetworkDelivery"
STATIC = "Hence.Market.StaticTail"
KERNEL_TAIL = "Hence.Market.KernelTail"
TAIL = "IR.GatedService.TailIndependent body DSL.Exchange.Full.program"
LOCAL_FRAME_GAS = 76115
SWAP_METHODS = 8
PURCHASE_METHODS = 4
SALE_METHODS = 4
ROUTE_METHODS = 8
LIQUIDITY_METHODS = 2
QUOTE_METHODS = 4
QUOTE_FRAME_GAS = 7549
MODEL = "Hence.Market.Equivalent"
# Pin all three source arguments even when the supplied image is wrong.
# Otherwise Lean can lose their inferred values before evaluating the checks.
MODEL_PROOF = ("Market.modelDelivery (lp := shares) (base := base) (actions := actions) "
               "⟨by native_decide⟩ ⟨by native_decide⟩ (by native_decide)")


def bounded(path, limit):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"Expected a regular file for {path.name}")
    with path.open("rb") as stream:
        data = stream.read(limit + 1)
    if len(data) > limit:
        raise ValueError(f"Oversized {path.name}")
    return data


def read(folder, names):
    return {name: bounded(folder / name, 100000) for name in names}


def images(files):
    for name, limit in zip(IMAGES, (49152, 24576)):
        data = files[name]
        if len(data) > 2*limit+3 or not re.fullmatch(rb"0x(?:[0-9a-f]{2})+\n", data):
            raise ValueError(f"Malformed {name}")
        yield bytes.fromhex(data[2:].decode("ascii"))


def literal(name, kind, data):
    # Reify a closed list of numerals once. The string contains only decimal
    # digits and spaces, so arbitrary source bytes never become Lean syntax.
    if not data:
        return f"def {name} : {kind} := []\n"
    values = " ".join(map(str, data))
    convert = "String.toNat!" if kind == "List Nat" else "fun s => s.toNat!.toUInt8"
    return (f"def {name} : {kind} := by_elab\n"
            f'  return Lean.toExpr (("{values}".splitOn " ").map {convert})\n')


def source_literals(files):
    return "".join(literal(k, "List Nat", files[src])
                   for k, src in zip(("shares", "base", "actions"), SOURCES, strict=True))


def literals(files):
    return source_literals(files) + "".join(
        literal(k, "EVM.Bytes", bs) for k, bs in zip(("boot", "body"), images(files), strict=True))


def network_literals(files):
    # Keep the published frame budget and selector count tied to the Lean definitions.
    return literals(files) + (
        f"\nexample : Market.Replay.Next.gas = {LOCAL_FRAME_GAS} := rfl\n"
        f"example : Market.Replay.Next.swapRows.length = {SWAP_METHODS} := rfl\n"
        "example : (Market.Replay.Next.swapRows.countP fun\n"
        "    | .direct d e send => Market.Direct.Buy.supported (Market.Direct.Named.arm d e send)\n"
        f"    | _ => false) = {PURCHASE_METHODS} := rfl\n"
        "example : Market.Direct.Buy.supported .receive = true := rfl\n"
        "example : (Market.Replay.Next.swapRows.countP fun\n"
        "    | .direct d e send => Market.Direct.Sell.supported (Market.Direct.Named.arm d e send)\n"
        f"    | _ => false) = {SALE_METHODS} := rfl\n"
        "example (k : Market.Direct.Arm) : Market.Direct.Sell.supported k = "
        "(!Market.Direct.Buy.supported k) := by cases k <;> rfl\n"
        f"example : Market.Replay.Next.routeRows.length = {ROUTE_METHODS} := rfl\n"
        f"example : Market.Replay.Next.liquidityRows.length = {LIQUIDITY_METHODS} := rfl\n"
        f"example : Market.Replay.Next.quoteGas = {QUOTE_FRAME_GAS} := rfl\n"
        f"example : Market.Replay.Next.quoteRows.length = {QUOTE_METHODS} := rfl\n"
        "example : Market.Replay.Next.methods.length = 34 := rfl\n"
        "example : (Market.Replay.Next.selectors.map Prod.fst).Nodup := Market.Replay.Next.partition.2\n"
        "example : (Market.Replay.Next.methods.map Market.Operation.endpoint).Perm "
        "DSL.Exchange.Full.program.endpoints := Market.Replay.Next.surface\n")


def static_proof(model, *, kernel=False):
    proof = "Market.kernelTail" if kernel else "Market.StaticTail.checkedBodies (by native_decide)"
    return f"""  have tails : {TAIL} := by
    rw [service{".certified" if model else ""}.image.2]
    exact {proof}
"""


def request(files, *, model=False):
    claim = "Market.ModelDelivery" if model else "Market.Delivery"
    imports = f"import {MODEL}\nimport {STATIC}\n" if model else f"import {KERNEL_TAIL}\n"
    expected = f"""{imports}import {NETWORKS}
import Hence.DSL.Service.Json
namespace Hence.Request
set_option maxRecDepth 160000
set_option maxHeartbeats 80000000
{network_literals(files)}
def Required : Prop :=
  {claim} shares base actions boot body ∧ Market.NetworkHistories body ∧ {TAIL}

def exportABI : IO Unit := IO.println ("ABI " ++ DSL.Exchange.Full.program.abiJson.compress)
#eval exportABI
end Hence.Request
"""
    binding = f"""import Expected
namespace Hence.Request
set_option maxRecDepth 160000
set_option maxHeartbeats 80000000
theorem delivered : Required := by
  have service : {claim} shares base actions boot body := {MODEL_PROOF if model else "Market.delivery"}
{static_proof(model, kernel=not model)}  exact ⟨service, service{".certified" if model else ""}.networks, tails⟩
#print axioms delivered
end Hence.Request
"""
    return expected, binding


def participant_report():
    local = ["directEntry", "decodedLocalPoolOrLocalImage", "coveredCells"]

    def forecast(name, rule, count, selector, parent, *, receive=False):
        return dict(
            theorem="Market.Replay.Next.AfterPrefixes", prefix="ServiceRoots.inspect",
            prefixRequires=["Book.ready", "Book.covers"], rule=f"Market.Replay.Next.{rule}",
            forecast=f"Market.Replay.Next.{name}", methods=count, receive=receive,
            requires=["directPoolEntry", "Request.payable", "Replay.inBook", selector],
            parent=parent, children="World.Execution.run",
            outcomes=["declined", "unsupported", "exactReceiptAndSettlement"])

    def covered(name, rule, count, selector, check, children, *, receive=False, probe=False, **extra):
        analysis = (
            dict(coverage="World.Execution.Coverage.Suffix.checks", checkRunsFrames=True,
                 replay="concretePrefixIncludingCompletedChildren", mayRunEntireFrame=True,
                 prefixFuelPerPath=1024, suffixInstructionsPerPath=96, suffixConditionalsPerPath=5,
                 staticCoverage=["supportedCallFreeSubtrees", "bothBranchesOfLocalContinuations"])
            if probe else
            dict(coverage="Market.Exact.leaf", ethCoverage="Market.Exact.receiver", checkRunsFrames=False))
        return dict(
            theorem="Market.Replay.Next.AfterPrefixes", prefix="ServiceRoots.inspect",
            prefixRequires=["Book.ready", "Book.covers"], rule=f"Market.Replay.Next.{rule}",
            check=f"Market.Replay.Next.check{name.capitalize()}", forecast=f"Market.Replay.Next.{name}",
            requires=["directPoolEntry", "Request.payable", "Replay.inBook", selector, check],
            children=children, methods=count, receive=receive, sufficientOnly=True, **analysis,
            outcomes=["return", "emptyRevert", "exceptionWithZeroGas"],
            guarantees=["exactReceiptAndSettlement", "rollbackOnFailure"], **extra)

    def priced(name, count, post, fields, selector, requires, children, guarantees, receive=False,
               prediction="Fill", forecast_name=None, **extra):
        stem = "Market.Replay.Next."
        title = name[0].upper() + name[1:]
        return dict(
            theorem=stem + "AfterPrefixes", prefix="ServiceRoots.inspect",
            prefixRequires=["Book.ready", "Book.covers"], rule=stem + title + "s",
            check=stem + "check" + title, forecast=stem + (forecast_name or name) + prediction, fields=fields,
            postcondition=stem + post,
            requires=["directPoolEntry", "Request.payable", "Request.keep", "Replay.inBook",
                      selector, "tokenInCertifiedList", "Token.code", "unlocked", "sufficientFrameGas", *requires],
            methods=count, receive=receive, sufficientOnly=True, minimumClaimed=False,
            frameGas="meteredPerRequest", checkRunsFrames=True, replayParent=False, replayChild=True,
            children=children, outcomes=["exactReturnBytes", "emptyRevert"],
            guarantees=guarantees, **extra)

    def series(mixed):
        return dict(
            theorem="Market.Replay.Next." + ("Mixed" if mixed else "Sequences"),
            forecast="Market.Replay.Next." + ("mixed" if mixed else "series"),
            prefixRequires=["Book.ready", "driveJournal", "ServiceRoots.inPlan", "Book.covers"],
            requires=["directEntry", "ServiceRoots.inPlan " + ("plan" if mixed else "roots"),
                      "Book.covers each record"],
            methods=12 + SWAP_METHODS + ROUTE_METHODS + LIQUIDITY_METHODS + QUOTE_METHODS,
            locals="Market.Replay.Next.locals", receive=True, replayParent=False,
            peers="World.Execution.run" if mixed else None, children="World.Execution.run",
            outcomes=["declined", "unsupported", "exactJournalAndSettlement"])

    return dict(
        theorem="Market.Replay.Book.Participants", ready="Market.Replay.Book.ready",
        preflight=dict(check="Market.Replay.Book.preflight", inputs="requestsOnly",
                       requires=["Request.free", *local]),
        budgeted=dict(check="Market.Replay.Book.budgeted", inputs="initialCodeBalancesAndRequests",
                      requires=["Budget.check", *local], reserve="senderValueAndFullGasLimit"),
        observed=dict(check="Market.Replay.Book.covers", requires=["driveJournal", "ServiceRoots.inPlan"]),
        nextLocal=dict(
            theorem="Market.Replay.Next.AfterPrefixes", prefix="ServiceRoots.inspect",
            prefixRequires=["Book.ready", "Book.covers"], check="Market.Replay.Next.check",
            requires=["directPoolEntry", "freshOpening", "Request.payable", "decodedLocalMethod",
                      "zeroValue", "coveredAllowancePairs", "sufficientFrameGas"],
            methods=12, sufficientFrameGas=LOCAL_FRAME_GAS, minimumClaimed=False,
            excludes=["intrinsicGas", "accessListGas"], forecast="Market.Replay.Next.forecast",
            outcomes=["exactReturnBytes", "emptyRevert", "staticViolationBurnsFrameGas"],
            children=False),
        nextSwap=forecast("swap", "Swaps", SWAP_METHODS, "swapSelectorOrEmptyData", "Market.Direct.execute",
                          receive=True),
        coveredSwap=covered("swap", "Transfers", SWAP_METHODS, "swapSelectorOrEmptyData",
                            "earlyExitOrCoveredChildren", ["token", "possibleEthPayoutOrRefund"], receive=True),
        pricedPurchase=priced(
            "purchase", PURCHASE_METHODS, "Purchased", ["soldETH", "boughtTokens", "resultWord"],
            "ethToTokenSelectorOrEmptyData",
            ["enteredTokenCallsPass", "distinctPoolAndSenderOnSuccess", "codeFreeNonPrecompileSenderOnPositiveRefund"],
            ["balanceOf", "possibleEthRefund", "transfer"],
            ["tokenBalanceDeltasAfterSettlement", "ethRefundSeparateFromGasSettlement", "unchangedStorageOnRevert"],
            receive=True, amount="Market.Replay.Next.purchaseAmount", recipient="Market.Replay.Next.purchaseRecipient"),
        pricedSale=priced(
            "sale", SALE_METHODS, "Sold", ["soldTokens", "boughtETH", "resultWord"], "tokenToEthSelector",
            ["enteredReserveReadMatchesStorage", "codeFreeNonPrecompileOrCoveredRevertingRecipientOnPayout",
             "enteredTransferFromMatchesBalanceAndAllowance", "distinctPoolFromSenderAndRecipientOnSuccess"],
            ["balanceOf", "ethPayout", "transferFrom"],
            ["tokenBalanceDeltasAfterSettlement", "finiteOrUnlimitedAllowance", "ethPayoutSeparateFromGasSettlement",
             "unchangedStorageOnRevert", "noEthPayoutOnRevert"],
            recipient="Market.Replay.Next.saleRecipient", ethCoverage="Market.Exact.receiver",
            lateRevertRequires="childRevertWithEnoughGasForRollback"),
        nextRoute=forecast("route", "Routes", ROUTE_METHODS, "routeSelector", "Market.Route.Costed.execute"),
        coveredRoute=covered("route", "Routed", ROUTE_METHODS, "routeSelector", "boundedProbe",
                             ["enteredDynamicTargets"], probe=True),
        pricedRoute=priced(
            "routeOrder", ROUTE_METHODS, "RoutedOrder", ["sold", "bought", "result", "ether"], "routeSelector",
            ["confirmedRegistryLookupOnTokenRoute", "linkedUnlockedPeerOrRejectedAddress", "distinctAssetsAtLinkedPeer",
             "meteredCallsAndSettlementMatchPlan"],
            ["optionalRegistry", "peerQuoteOnExactOutput", "balanceOf", "transferFrom", "peerPurchase", "transfer"],
            ["bothTokenBalanceDeltas", "finiteOrUnlimitedAllowance", "intermediateETHSeparateFromGasSettlement",
             "orderedLogsOnSuccess", "childFramesExceptGasAndExactExits", "unchangedStorageOnRevert"],
            prediction="Prediction", forecast_name="route", effect="Market.Route.Trade.Delivered",
            registry="Registry.Config", registryCheck="Market.Replay.Next.registryMatches",
            registryAlternatives=["immutableRuntime", "tokenKeyAndCurrentWord"],
            checkFailure="unconfirmed", checkedMissingFill="emptyRevert"),
        nextLiquidity=forecast("liquidity", "LiquidityCalls", LIQUIDITY_METHODS, "liquiditySelector",
                               "Market.Liquidity.routeResult"),
        coveredLiquidity=covered("liquidity", "Positions", LIQUIDITY_METHODS, "liquiditySelector",
                                 "coveredChildren", ["token", "registryIfInitialDeposit", "senderIfWithdrawal"],
                                 registryCoverage="Market.Exact.factoryRead", purePathReplay=True,
                                 storageRead="IR.Auto.ReadWord.analyze", maxStepsToLoad=64),
        pricedChange=priced(
            "change", LIQUIDITY_METHODS, "Expectation.holds", ["shares", "eth", "tokens"], "liquiditySelector",
            ["coveredChildren", "distinctPoolAndSender", "confirmedRegistryLookupForZeroSupplyDeposit",
             "codeFreeNonPrecompileSenderOnWithdrawal", "meteredCallsAndSettlementMatchPlan"],
            ["getExchangeOrBalanceOf", "transferFromOnDeposit", "ethAndTokenPayoutOnWithdrawal"],
            ["supplyAndSenderUnitDeltas", "tokenBalanceDeltasAfterSettlement", "finiteOrUnlimitedAllowance",
             "ethDeltasSeparateFromGasSettlement", "childRequestsAndReplyKinds", "unchangedStorageOnRevert"],
            prediction="Plan", effect="Market.Replay.Next.Shares.effect", parent="Market.Replay.Next.liquidity",
            initialShares="fullCreditedEthBalance", initialTokens="maximum", initialMinimumLP=False,
            registry="Registry.Config", registryCheck="Market.Replay.Next.registryMatches",
            registryAlternatives=["immutableRuntime", "tokenKeyAndCurrentWord"],
            checkFailure="unconfirmed", checkedMissingFill="emptyRevert"),
        nextQuote=forecast("quote", "Quotes", QUOTE_METHODS, "quoteSelector", "Exchange.Answer.answer"),
        pricedQuote=dict(
            theorem="Market.Replay.Next.AfterPrefixes", prefix="ServiceRoots.inspect",
            prefixRequires=["Book.ready", "Book.covers"], rule="Market.Replay.Next.Priced",
            check="Market.Replay.Next.checkQuote", forecast="Market.Replay.Next.quotePrice",
            requires=["directPoolEntry", "freshOpening", "Request.payable", "decodedQuote",
                      "zeroValue", "creditedBalanceFits", "poolInBook", "tokenInCertifiedList",
                      "sufficientFrameGas"],
            methods=QUOTE_METHODS, sufficientFrameGas=QUOTE_FRAME_GAS, minimumClaimed=False,
            excludes=["intrinsicGas", "accessListGas"], replayParent=False, replayChild=False,
            outcomes=["exactReturnBytes", "emptyRevert"]),
        nextDefinite=dict(
            theorem="Market.Replay.Next.AfterPrefixes", prefix="ServiceRoots.inspect",
            prefixRequires=["Book.ready", "Book.covers"], rule="Market.Replay.Next.Definite",
            check="Market.Replay.Next.checkNext", forecast="Market.Replay.Next.interaction",
            requires=["directPoolEntry", "Request.payable", "Replay.inBook", "selectedGroupCoverage"],
            partition="Market.Replay.Next.partition", classify="Market.Replay.Next.classify",
            methods=12 + SWAP_METHODS + ROUTE_METHODS + LIQUIDITY_METHODS + QUOTE_METHODS,
            receive=True, dispatchOrder=["locked", "receive", "selector", "miss"],
            coverage=dict(localCall="checkedSegments", swap="coveredSwapOrSelectedSuffix", receive="coveredSwap",
                          quote="Market.Exact.leaf", liquidity="coveredLiquidity", route="coveredRoute",
                          locked="gateRefusal", miss="dispatchRefusal"),
            checkRunsFrames=True, replayGroups=["route", "swap"], mayRunEntireFrame=True, sufficientOnly=True,
            guarantees=["exactReceiptAndSettlement"]),
        nextSchedule=dict(
            theorem="Market.Replay.Next.AfterPrefixesAt.schedule",
            deployed="Market.NetworkHistories.Deployed.schedule", rule="Market.Replay.Next.Schedule",
            check="Market.Replay.Next.checkSchedule", forecast="Market.Replay.Next.withPeers",
            requires=["Book.ready", "ServiceRoots.inPlan plan", "Request.payable", "stepCoverage",
                      "Book.covers each nonfinal record"],
            poolCheck="Market.Replay.Next.checkNextWith", poolFallback="Market.Replay.Next.checkNext",
            staticRoute=dict(
                check="Market.Replay.Next.checkRouteInput", methods=ROUTE_METHODS,
                theorem="Market.Replay.Next.AfterPrefixesAt.checkNextWith",
                registryHint="Market.Replay.Next.registryHint", registryCheck="Market.Replay.Next.registryMatches",
                checkRunsFrames=False, sufficientOnly=True),
            peerCheck="World.Execution.Coverage.Suffix.checks",
            peerPrefixFuelPerPath=1024, checkRunsFrames=True, mayRunEntireFrame=True,
            finalForecastRequired=False, sufficientOnly=True,
            guarantees=["definiteStepReceipts", "completeJournal"]),
        nextCovered=dict(
            theorem="Market.Replay.Next.Schedule.covered",
            deployed="Market.NetworkHistories.Deployed.covered", rule="Market.Replay.Next.Covered",
            check="Market.Replay.Next.checkCovered", requires=["nextSchedule", "finalFrameCoverage"],
            finalCheck="Market.Replay.Book.checkFrames", prefixFuelPerPath=1024,
            mayRunEntireFrame=True, finalForecastRequired=False, sufficientOnly=True,
            guarantees=["definiteStepReceipts", "completeJournal", "Market.Replay.Book.Audited"]),
        nextSeries=series(False), nextMixed=series(True))


def history_report():
    """Hypotheses about arbitrary networks, distinct from one checked CREATE plan."""
    return dict(theorem="Market.NetworkHistories", roots="freshInstalledCopies",
                requires=["Bundle.Installed", "ServiceNetwork", "TokenPeers.Origin"],
                universal="Market.Replay.Universal",
                conditions=["Request.payable", "directEntry", "Coverage.Ordinary", "DSL.Ambient.Valid"],
                admission=dict(theorem="ServiceRoots.Decides", check="ServiceRoots.admission"),
                conflicts=["Market.Replay.PoolConflict", "Market.Replay.TokenConflict"],
                funded=dict(theorem="Market.Replay.Funded", conditions=["Funds.total < EVM.modulus", "Funds.noDelegate"],
                            checkedInputs="Market.Replay.CheckedInputs", prefixes="ServiceRoots.Prefixes",
                            inputs="allFiniteLists", stop="ServiceRoots.Blocked", participants=participant_report()))


def check(files, *, model=False):
    # No module, compiler, Lake project or search path from the shipment is loaded.
    package = {"Certificate.lean": "import Expected\n"}
    if "abi.json" in files:
        package["abi.json"] = files["abi.json"].decode("utf-8")
    expected, proof = request(files, model=model)
    checked, audit = auto_trust.instrument(proof, "native" if model else None, ("Request",))
    verify.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=verify.WORK) as tmp:
        abi = verify.replay(package, Path(tmp), expected, checked, trust_audit=audit,
                            inventory="market-model" if model else "market")
    if audit:
        auto_trust.bind_proof(expected + proof.removeprefix("import Expected\n"), audit.report)
    return abi.encode("utf-8"), audit.report if audit else {"policy": "kernel"}


def certify(files):
    return check(files)[0]


def load(source, package):
    if set(p.name for p in package.iterdir()) != FILES:
        raise ValueError("Unexpected package contents")
    files = read(package, FILES)
    if any(files[name] != data for name, data in read(source, SOURCES).items()):
        raise ValueError("Requested source differs from shipment")
    return files


def compile_images(files, *, export, equivalent=False):
    """Untrusted compiler. The independent request checks both byte arrays."""
    import market_replay as replay
    sources = [files[name].decode("utf-8") for name in SOURCES]
    plan, = replay.market.trade_plans([sources], equivalent=equivalent)
    if isinstance(plan, str):
        raise ValueError(plan)
    code, labels, _ = replay.market.link_runtime(plan, fixed_seed=equivalent)
    init = replay.market.lp.creation({"slots": [], "initial": []}, {}, code)
    if export:
        for name, image in zip(IMAGES, (init, code), strict=True):
            files[name] = ("0x" + image.hex() + "\n").encode("ascii")
    if tuple(images(files)) != (init, code):
        raise ValueError("Market images differ from recompilation")
    return sources, plan, code, labels, init


def emit(source):
    files = read(source, SOURCES)
    compile_images(files, export=True, equivalent=True)
    return files


def model_delivery(source, folder, create):
    files = emit(source) if create else load(source, folder)
    lake_build.build(MODEL, STATIC, NETWORKS, "Hence.DSL.Service.Json")
    abi, trust = check(files, model=True)
    if create:
        files["abi.json"] = abi
        write(files, folder)
    return files, trust


def write(files, output):
    output.mkdir(parents=True)
    for key, data in files.items():
        (output / key).write_bytes(data)


def export(source, output):
    files = emit(source)
    files["abi.json"] = certify(files)
    write(files, output)
    return files


def run(source, folder, *, create=False):
    if folder.is_symlink() or (create and folder.exists()):
        raise ValueError(f"Expected {'a new' if create else 'a regular'} package directory")
    lake_build.build(NETWORKS, KERNEL_TAIL, "Hence.DSL.Service.Json")
    if create:
        files = export(source, folder)
    else:
        files = load(source, folder)
        certify(files)
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="independent source directory")
    parser.add_argument("package", type=Path)
    parser.add_argument("--export", action="store_true", help="create a fresh checked package")
    args = parser.parse_args()
    files = run(args.source, args.package, create=args.export)
    abi = json.loads(files["abi.json"])
    methods = sum(row["type"] == "function" for row in abi)
    print(f"Replayed Market.Delivery for {methods} selectors and "
          f"{sum(row['type'] == 'receive' for row in abi)} receive entry")
    checks = {k: hashlib.sha256(v).hexdigest() for k, v in files.items()}
    print("Replayed Market. SHA256 " + json.dumps(checks, sort_keys=True))
    for name, image in zip(IMAGES, images(files)):
        print(name, len(image), hashlib.sha256(image).hexdigest())


if __name__ == "__main__":
    main()

